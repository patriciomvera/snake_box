import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2457781 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080021509) (lf 155653) (lf 155653)) (lf 99517413499043) (lf 97926681079912863791333380) (lf 8121000009)) (node (node (lf 647199) (lf 11274616849) (lf 647199) (lf 647199)) (lf 4094009387) (lf 1053962173398212802) (lf 3227907)) (node (node (lf 47832447049751) (lf 119858847760436) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524820) (lf 1531274456545771540) (lf 3424565)) (node (node (lf 6241394717) (lf 14630764634) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 121510733455517) (lf 3391845))) (node (node (node (lf 1597603) (lf 15301640197) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 56629748359235) (lf 1941613)) (node (node (lf 401425) (lf 786449) (lf 401425) (lf 401425)) (lf 4228243499) (lf 14027432133) (lf 3260685)) (node (node (lf 7896026205551422750854) (lf 128655075131446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 1540282755446358086) (lf 3211583)) (node (node (lf 2214846491) (lf 15704457322) (lf 2214846491) (lf 2214846491)) (lf 34638576148511) (lf 69825364418591) (lf 3178861))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 3825541157) (lf 8486430125394151096454) (lf 69826438324303)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 1450159) (lf 14027448519) (lf 3277079)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 66524279021593) (lf 119311374647448) (lf 3195211)) (node (lf 12819095703) (lf 1564857) (lf 1876163) (lf 3424633))) (node (node (node (lf 368669) (lf 786439) (lf 368669) (lf 368669)) (lf 58827831861283) (lf 972891882211803272) (lf 679987)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 31339638579221) (lf 14027432137) (lf 3506467)) (node (node (lf 120407060603027) (lf 14228095060) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 53332555817045) (lf 3359063)) (node (lf 11208532131) (lf 5570650179) (lf 130307497435301) (lf 3408255)))) (node (node (node (node (lf 548871) (lf 12482723845) (lf 548871) (lf 548871)) (lf 125906229469349) (lf 125907571876035) (lf 1621361843396968520)) (node (node (lf 1433745) (lf 12214255633) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 6241755211) (lf 3416479)) (node (node (lf 87421443301523) (lf 128654940913716) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 121510599237829) (lf 3408183)) (node (node (lf 10805813403) (lf 983136) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 121510263619740) (lf 3359079))) (node (node (node (lf 172037) (lf 15704342533) (lf 172037) (lf 172037)) (lf 100616656707747) (lf 56630687948871) (lf 68726792429645)) (node (node (lf 1450129) (lf 15435874321) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 15906611405) (lf 3211535)) (node (node (lf 31338296188951) (lf 109963645616186) (lf 31338296188951) (lf 31338296188951)) (lf 855785096552431766) (lf 122610110881991) (lf 3547567)) (node (node (lf 2080595991) (lf 1032312) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 122610177982622) (lf 3285391))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 5436416071) (lf 13503516619794991923246)) (node (node (lf 29138736029715) (lf 117657945423896) (lf 29138736029715) (lf 29138736029715)) (lf 1450153) (lf 16040714443) (lf 3490073)) (node (node (lf 119307817394313) (lf 126457259802696) (lf 119307817394313) (lf 119307817394313)) (lf 101717107974313) (lf 51133398278171) (lf 3178833)) (node (lf 1318945) (lf 12685025441) (lf 1892515) (lf 3539321))) (node (node (node (lf 1417361) (lf 15435874311) (lf 1417361) (lf 1417361)) (lf 102816082665643) (lf 58829979607107) (lf 208915598770268)) (node (node (lf 117110136316053) (lf 11275075624) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286629) (lf 5704933443) (lf 3227941)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 68725718605909) (lf 3359067)) (node (lf 1368227) (lf 13624729795) (lf 7449927719) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 14227767301) (lf 1204357) (lf 1204357)) (lf 8412526040113556504708) (lf 125907840344261) (lf 1925227)) (node (node (lf 1695879) (lf 13422362641) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 6241755205) (lf 3547567)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (lf 34638307680295) (lf 990910679573102740) (lf 3277113)) (node (node (lf 10805813397) (lf 128658162139236) (lf 10805813397) (lf 10805813397)) (lf 12685107373) (lf 53332690001999) (lf 3178857))) (node (node (node (lf 1220741) (lf 1015813) (lf 1220741) (lf 1220741)) (lf 127005875314855) (lf 127007083520195) (lf 15906726093)) (node (node (lf 1812111379) (lf 983057) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 6376005711) (lf 3326223)) (node (node (lf 10330428896601853558792) (lf 12483035194) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813337) (lf 118761685827734) (lf 3342661)) (node (lf 6375596055) (lf 12819325111) (lf 53332689952801) (lf 3359091))) (node (node (node (lf 79791760605864921497911300) (lf 13422362631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792726454291169416) (lf 114912455614601) (lf 16040911055)) (node (node (lf 46731190542357) (lf 126454038577176) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 8781650092566125297862) (lf 3277083)) (node (node (lf 7969822186296669536392) (lf 13422805064) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 12765570287405265141786) (lf 3162451)) (node (lf 10625756950164884652048) (lf 1450145) (lf 7315693637) (lf 3391869))) (node (node (node (lf 1679517) (lf 983047) (lf 1679517) (lf 1679517)) (lf 129205167055019) (lf 129206509478091) (lf 69826438225983)) (node (node (lf 7822230220957683957892) (lf 11275272232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 5839151123) (lf 3424553)) (node (node (lf 981886983952629915) (lf 14362312790) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637226) (lf 68725987057749) (lf 3277149)) (node (lf 55528088969251) (lf 55530236715075) (lf 131407143297191) (lf 139269)))) (node (node (node (node (lf 1335431) (lf 14630469637) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 8412670172895966150788) (lf 1630363545496281130)) (node (node (lf 927837191354318982) (lf 14362001425) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 14027432139) (lf 3326217)) (node (node (lf 118209782145171) (lf 119858981978166) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835947542) (lf 990910679573102740) (lf 3440955)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 12685058221) (lf 69825498701855) (lf 3359083))) (node (node (node (lf 73735) (lf 1187847) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 118211393151171) (lf 1067481769849749676)) (node (node (lf 3422740499) (lf 1032209) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 6375989319) (lf 3277077)) (node (node (lf 84122774184073) (lf 12483231802) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 119311441764505) (lf 3342663)) (node (lf 12819112095) (lf 12819292319) (lf 1585320401457250336) (lf 3539315))) (node (node (node (lf 237585) (lf 14362001415) (lf 237585) (lf 237585)) (lf 1400875) (lf 7969930299079227113608) (lf 1958097)) (node (node (lf 83418980732527781374738436) (lf 10201579544) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 12396576851988690042896) (lf 3277089)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 122060556427418) (lf 3375445)) (node (lf 1335331) (lf 5033730115) (lf 1603340847750348836) (lf 3506557))) (node (node (node (lf 385041) (lf 1032199) (lf 385041) (lf 385041)) (lf 1053944578930204834) (lf 129206509461699) (lf 3162371)) (node (node (lf 30238650343447) (lf 102266661453876) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 1744981) (lf 3309867)) (node (node (lf 4093878299) (lf 126458467762266) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 68725718556749) (lf 3440993)) (node (lf 55528894341157) (lf 55530505183301) (lf 6913040425) (lf 10200743941))))) (node (node (node (node (node (lf 286725) (lf 12080685108) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 97926681115943859833552900) (lf 8120999977)) (node (node (lf 647215) (lf 11275477032) (lf 647215) (lf 647215)) (lf 7315234859) (lf 1679437) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 12080382004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167217803412) (lf 1531270608053633044) (lf 3506485)) (node (node (lf 4093878293) (lf 15301640288) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 121510666338508) (lf 3424613))) (node (node (node (lf 873787397950718084) (lf 15301910628) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 47834058006599) (lf 68726792478821)) (node (node (lf 663569) (lf 1187936) (lf 663569) (lf 663569)) (lf 7449468971) (lf 14832771277) (lf 3293453)) (node (node (lf 1253401) (lf 12214796342) (lf 1253401) (lf 1253401)) (lf 104465954168998) (lf 1540282755446358038) (lf 3277119)) (node (node (lf 2214846487) (lf 15704490090) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 122610245099727) (lf 3309933))) (node (node (node (lf 1237127) (lf 11274616839) (lf 1237127) (lf 1237127)) (lf 89462576903014139050622984) (lf 8486466157489704943750) (lf 69826438324271)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 14966989007) (lf 3293463)) (node (node (lf 88520954912905) (lf 119860189937736) (lf 88520954912905) (lf 88520954912905)) (lf 11511308765289750265880) (lf 119311374549144) (lf 3244363)) (node (lf 14966579351) (lf 1564849) (lf 1876131) (lf 3449251))) (node (node (node (lf 630813) (lf 1106016) (lf 630813) (lf 630813)) (lf 10994520702001000833058) (lf 1663051) (lf 24830951474)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834789) (lf 941365585509941392) (lf 3522851)) (node (node (lf 120409073885339) (lf 14228111444) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115755) (lf 53332555817037) (lf 3408215)) (node (lf 11476967587) (lf 13356277955) (lf 129757741613220) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 12483338298) (lf 286739) (lf 286739)) (lf 125906229502117) (lf 117111747289283) (lf 1621351947657871400)) (node (node (lf 1695889) (lf 12215001142) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 7315497035) (lf 3449251)) (node (node (lf 100615582834835) (lf 12080578612) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930791) (lf 119311307415701) (lf 3424567)) (node (node (lf 10537361557) (lf 1015904) (lf 10537361557) (lf 10537361557)) (lf 11658617006051033448476) (lf 1826911) (lf 3408231))) (node (node (node (lf 303109) (lf 15704563818) (lf 303109) (lf 303109)) (lf 127004935774371) (lf 98530627489893313900199942) (lf 68726792429613)) (node (node (lf 1712273) (lf 15436226662) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 8707854109071898132676) (lf 3244303)) (node (node (lf 31338296188949) (lf 116560715481146) (lf 31338296188949) (lf 31338296188949)) (lf 104465886920854) (lf 122609976533143) (lf 3178821)) (node (node (lf 4228112411) (lf 1032316) (lf 4228112411) (lf 4228112411)) (lf 69823216672799) (lf 122610177917086) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 12214255623) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 5436416069) (lf 16040943847)) (node (node (lf 46730922074131) (lf 119856968712216) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 14966972615) (lf 3162395)) (node (node (lf 6789122479188201341064) (lf 128656283091016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 12765570287955625001034) (lf 3211601)) (node (lf 53328528793625) (lf 1548465) (lf 1925315) (lf 3187075))) (node (node (node (lf 1679505) (lf 15436144742) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 12175256455500821782594) (lf 208915598770236)) (node (node (lf 117110136348821) (lf 125355600674856) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286613) (lf 5704933395) (lf 3309861)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 68725718605901) (lf 3391835)) (node (lf 1400995) (lf 1630403) (lf 1612349146650951718) (lf 57349)))) (node (node (node (node (lf 1335429) (lf 14228168788) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 125908377215173) (lf 61030211084363)) (node (node (lf 1433759) (lf 13422960712) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 7315497029) (lf 3383707)) (node (node (lf 118209782161559) (lf 109963377180726) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680279) (lf 120960776315028) (lf 3309881)) (node (node (lf 12684894365) (lf 15301804132) (lf 12684894365) (lf 12684894365)) (lf 12685107357) (lf 69825498701911) (lf 3211625))) (node (node (node (lf 1351813) (lf 1089660) (lf 1351813) (lf 1351813)) (lf 100617059360931) (lf 118211393167559) (lf 15906726061)) (node (node (lf 3422724115) (lf 1187960) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 7449747535) (lf 3178773)) (node (node (lf 10330428900450345598984) (lf 125356808634426) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136309) (lf 999917878962077846) (lf 3162439)) (node (lf 6375858207) (lf 12819325103) (lf 1585320401457348688) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 13422878792) (lf 110512261243017) (lf 110512261243017)) (lf 828755251310133384) (lf 119311039013061) (lf 16040911023)) (node (node (lf 46732801155093) (lf 128653061865496) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 1712209) (lf 3178785)) (node (node (lf 7969822190145161576584) (lf 117661971955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622761) (lf 122610379350171) (lf 3227987)) (node (lf 10805829785) (lf 855787295642878112) (lf 7315693605) (lf 3416479))) (node (node (node (lf 1679533) (lf 1106040) (lf 1679533) (lf 1679533)) (lf 129205167022243) (lf 120410282221763) (lf 210015244632158)) (node (node (lf 1237015) (lf 11275305000) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6107586627) (lf 3457321)) (node (node (lf 1286173) (lf 14362329174) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 53332555767837) (lf 3318163)) (node (lf 55528894275619) (lf 46734412128323) (lf 130857387475110) (lf 1187845)))) (node (node (node (node (lf 1597575) (lf 14630821978) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 1630279) (lf 1630362445917274154)) (node (node (lf 1187857) (lf 14362484822) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 13758980293) (lf 3178765)) (node (node (lf 118209782210711) (lf 12214599734) (lf 118209782210711) (lf 118209782210711)) (lf 11437233557518980268054) (lf 1761367) (lf 3522875)) (node (node (lf 14832607389) (lf 15436021862) (lf 14832607389) (lf 14832607389)) (lf 12685058205) (lf 69825364451415) (lf 3391851))) (node (node (node (lf 188423) (lf 1105937) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 127008023044291) (lf 1957999)) (node (node (lf 5570224147) (lf 1187966) (lf 5570224147) (lf 5570224147)) (lf 1369121227842879504) (lf 7449731143) (lf 3162391)) (node (node (lf 119307280507029) (lf 12483264570) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 119311441666201) (lf 3424585)) (node (lf 10671579287) (lf 105015911309487) (lf 1585320401323032608) (lf 3252619))) (node (node (node (lf 368657) (lf 14362402902) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 936859236700815496) (lf 1941713)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 114912858317001) (lf 3293473)) (node (node (lf 10404224882845128286226) (lf 126458065109076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 120960977551514) (lf 3391829)) (node (lf 2885984291) (lf 5570601027) (lf 15906676933) (lf 3539325))) (node (node (node (lf 647185) (lf 1106046) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 129207314800843) (lf 3187075)) (node (node (lf 47830836387863) (lf 109963242962996) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 51132995624981) (lf 3309873)) (node (node (lf 6241361947) (lf 128657491050586) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 68725718556701) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 8121016393) (lf 10201636888))))) (node (node (node (node (node (lf 155655) (lf 12214255621) (lf 155655) (lf 155655)) (lf 99517413531813) (lf 112713432342723) (lf 6778593321)) (node (node (lf 9961593105864873607174) (lf 12080021521) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 5436448843) (lf 3326211)) (node (node (lf 84023517438318590189256710) (lf 125356405981236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 12544200348022960848916) (lf 3522869)) (node (node (lf 6241361941) (lf 15435874400) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 121510666338460) (lf 3457381))) (node (node (node (lf 1089541) (lf 15435874309) (lf 1089541) (lf 1089541)) (lf 88859811120685952419553286) (lf 56630687899719) (lf 68726792478797)) (node (node (lf 1187977) (lf 15301640209) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 14832738501) (lf 3326221)) (node (node (lf 18143619768341) (lf 12214829110) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168982) (lf 1540278906820018198) (lf 3309887)) (node (node (lf 4228128799) (lf 15704506474) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 122610245099679) (lf 3342701))) (node (node (node (lf 1368199) (lf 11275395112) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 1646665) (lf 69826438291535)) (node (node (lf 84672462880915) (lf 109961363914776) (lf 84672462880915) (lf 84672462880915)) (lf 11879686313) (lf 13893198023) (lf 3408153)) (node (node (lf 119307817394325) (lf 13422559304) (lf 119307817394325) (lf 119307817394325)) (lf 11511308765289616048152) (lf 119311240331416) (lf 3342667)) (node (lf 14966841503) (lf 1564833) (lf 1925351) (lf 3473785))) (node (node (node (lf 9887797121271134814212) (lf 15301640199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736874783114616866) (lf 58829040083011) (lf 25233924152)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 5839167571) (lf 3178789)) (node (node (lf 102815008776339) (lf 119861129461846) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 68725987057755) (lf 3424599)) (node (lf 1351843) (lf 13624713411) (lf 1892455) (lf 3473791)))) (node (node (node (node (lf 548899) (lf 13422362629) (lf 548899) (lf 548899)) (lf 6641602578041397330052) (lf 125908377182403) (lf 1621361843396739112)) (node (node (lf 1302663) (lf 12482723857) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 5436448837) (lf 3482023)) (node (node (lf 118207768879251) (lf 12080611380) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930775) (lf 121510330671253) (lf 3178809)) (node (node (lf 12684861595) (lf 1032288) (lf 12684861595) (lf 12684861595)) (lf 11658900734477227884572) (lf 53332690034775) (lf 3424615))) (node (node (node (lf 565253) (lf 983045) (lf 565253) (lf 565253)) (lf 100617059377319) (lf 113812943986883) (lf 13429720636300764741676)) (node (node (lf 1204243) (lf 15704342545) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 1695823) (lf 3260687)) (node (node (lf 10330320810210796666888) (lf 117660227125306) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1515577) (lf 122060287959238) (lf 3195205)) (node (lf 6375596059) (lf 11732412989545260630046) (lf 122609909481630) (lf 3342703))) (node (node (node (lf 79790579942186610048679940) (lf 12214919222) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 12101424440460528091144) (lf 16040943823)) (node (node (lf 46732801122323) (lf 10201333784) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 16040714439) (lf 3195163)) (node (node (lf 7969714099905612644488) (lf 13422755912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639145) (lf 12765570287955625000986) (lf 3244369)) (node (lf 53328528777241) (lf 1548449) (lf 1925283) (lf 3219847))) (node (node (node (lf 1417349) (lf 15704342535) (lf 1417349) (lf 1417349)) (lf 129205167038635) (lf 12175328513094859710530) (lf 208915598639164)) (node (node (lf 6641530511650192507012) (lf 126455112319016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638464533) (lf 6107619411) (lf 3211559)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 68725718605853) (lf 3440987)) (node (lf 1351717) (lf 1663171) (lf 16040911047) (lf 1105925)))) (node (node (node (node (lf 1597573) (lf 14362001413) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 125908377247941) (lf 61030211084331)) (node (node (lf 1695903) (lf 14227767313) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 7315628109) (lf 3178761)) (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 118761551593620) (lf 3359035)) (node (node (lf 14832378013) (lf 15301836900) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 53332690001951) (lf 3228009))) (node (node (node (lf 1613957) (lf 1032197) (lf 1613957) (lf 1613957)) (lf 127005875298467) (lf 127007486189767) (lf 15906676941)) (node (node (lf 5570207763) (lf 1015825) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 5302214727) (lf 3195157)) (node (node (lf 10330428900450345582600) (lf 126456320278586) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772715033) (lf 122060220711062) (lf 3211591)) (node (lf 10805829787) (lf 12819325087) (lf 1585320401457348640) (lf 3424627))) (node (node (node (lf 6198790635083801870468) (lf 14227767303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 828759099802173576) (lf 114912455598217) (lf 1076488969238724782)) (node (node (lf 46732801187861) (lf 10201530392) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 53331750412361) (lf 3211553)) (node (node (lf 7969822190145161560200) (lf 119860995244116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622745) (lf 122060556427466) (lf 3277139)) (node (lf 10805813401) (lf 1597507) (lf 6778560549) (lf 3441021))) (node (node (node (lf 918828892453732484) (lf 1015815) (lf 918828892453732484) (lf 918828892453732484)) (lf 837765199746654370) (lf 129207314784459) (lf 210015244632126)) (node (node (lf 30238247673875) (lf 11275321384) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 6107586579) (lf 3162411)) (node (node (lf 2214830107) (lf 14630518874) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 68725987057741) (lf 3375457)) (node (lf 29140078370853) (lf 55531042021443) (lf 8121016421) (lf 1089553)))) (node (node (node (node (lf 1335443) (lf 786437) (lf 1335443) (lf 1335443)) (lf 30239724199971) (lf 43435608825923) (lf 1630363545428901930)) (node (node (lf 139273) (lf 14630469649) (lf 139273) (lf 139273)) (lf 7449485359) (lf 14832738507) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 125356540198966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579116744491030) (lf 52232641470535) (lf 3277117)) (node (node (lf 8117414157133615939732) (lf 15436054630) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 851282596235411612) (lf 69825364451407) (lf 3441003))) (node (node (node (lf 319495) (lf 1187975) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 127008023109831) (lf 69826438324327)) (node (node (lf 5570256915) (lf 92369177608216) (lf 5570256915) (lf 5570256915)) (lf 11879702697) (lf 7449862223) (lf 3211543)) (node (node (lf 88520954929289) (lf 12483280954) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119913) (lf 119311307448473) (lf 3457353)) (node (lf 12819095707) (lf 860289795624386718) (lf 1892581) (lf 3375481))) (node (node (node (lf 630801) (lf 14630469639) (lf 630801) (lf 630801)) (lf 58827026554915) (lf 972888033719779464) (lf 1941681)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 14027448525) (lf 3391779)) (node (node (lf 10404368998033204142098) (lf 128657088397396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399027) (lf 122060489179290) (lf 3424597)) (node (lf 2886000675) (lf 5033746499) (lf 15906676901) (lf 3359103))) (node (node (node (lf 253959) (lf 10200743953) (lf 253959) (lf 253959)) (lf 1417261) (lf 129207314768067) (lf 3195139)) (node (node (lf 47832447000599) (lf 116560312827956) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 46734814781461) (lf 3375413)) (node (node (lf 2214830101) (lf 14630715482) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 99517145063587) (lf 55531042086981) (lf 8121016361) (lf 11274616837))))) (node (node (node (node (node (lf 286727) (lf 12214902838) (lf 286727) (lf 286727)) (lf 125905692598437) (lf 117111478853827) (lf 8120770601)) (node (node (lf 1302673) (lf 12080783412) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 5167996997) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 126455917625396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 1531274456545656852) (lf 3359031)) (node (node (lf 6241624093) (lf 15704342624) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 121510666272924) (lf 3506533))) (node (node (node (lf 73733) (lf 15436128358) (lf 73733) (lf 73733)) (lf 96218610196643) (lf 56630687883331) (lf 68726792478765)) (node (node (lf 1319057) (lf 15302008932) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 15906480325) (lf 3162383)) (node (node (lf 31337759301653) (lf 12214845494) (lf 31337759301653) (lf 31337759301653)) (lf 101167352037526) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 6375612447) (lf 1015928) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 122610177982670) (lf 3211631))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (lf 101716168335525) (lf 4899528773) (lf 69826438291503)) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (lf 1450157) (lf 14966972619) (lf 3424537)) (node (node (lf 119307280490633) (lf 125357748158536) (lf 119307280490633) (lf 119307280490633)) (lf 12416639157) (lf 1794139) (lf 3490125)) (node (lf 8191210140627843104918) (lf 1548473) (lf 1892547) (lf 3506553))) (node (node (node (lf 1286289) (lf 15301927012) (lf 1286289) (lf 1286289)) (lf 10994736881380318609451) (lf 58829979623499) (lf 68726792364093)) (node (node (lf 117108525703317) (lf 119858042454056) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 6107603027) (lf 3195173)) (node (node (lf 120407194820755) (lf 14362083414) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 53332555816989) (lf 3473751)) (node (lf 11476983971) (lf 1614019) (lf 7449927751) (lf 3506559)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422862408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 117111747322053) (lf 1621361843262521384)) (node (node (lf 1433735) (lf 12483436602) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 7315529805) (lf 3514795)) (node (node (lf 100615985504407) (lf 12080627764) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 120960776315076) (lf 3211577)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 12685107381) (lf 69825498701915) (lf 3457383))) (node (node (node (lf 1122437) (lf 1089656) (lf 1122437) (lf 1122437)) (lf 127005338443943) (lf 118210990497987) (lf 15906726117)) (node (node (lf 1543675923) (lf 15704662122) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 5436465223) (lf 3293455)) (node (node (lf 10330428900450345598996) (lf 119859250413626) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772813353) (lf 122060287959190) (lf 3227973)) (node (lf 4228112407) (lf 11732696719070832476190) (lf 53332690051105) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 12483354682) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 828759099802173604) (lf 119311039013063) (lf 16040943791)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 16040845519) (lf 3244315)) (node (node (lf 7969822190145161576596) (lf 13422788680) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639129) (lf 12765570287955624935450) (lf 3342673)) (node (lf 10625473221738958618640) (lf 1515697) (lf 1876069) (lf 3375485))) (node (node (node (lf 1417373) (lf 15704580202) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 120410416455883) (lf 1711436585126035516)) (node (node (lf 7822122132367603810436) (lf 128654135607336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 5839151171) (lf 3227943)) (node (node (lf 981871590655615122) (lf 14362280022) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 53332555767885) (lf 3490139)) (node (lf 29139809902627) (lf 1613893) (lf 16040911015) (lf 1089543)))) (node (node (node (node (lf 1204359) (lf 14362386518) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 8412634141899923931268) (lf 1630363545496281162)) (node (node (lf 1695919) (lf 14228267092) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 100344827939109294114947140) (lf 3227913)) (node (node (lf 118208171532435) (lf 117659958689846) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835947558) (lf 120960574849172) (lf 3391803)) (node (node (lf 12684861589) (lf 15301853284) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 69825498701903) (lf 3309929))) (node (node (node (lf 1105927) (lf 1089662) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 127008023060679) (lf 15906676909)) (node (node (lf 1812127763) (lf 1187964) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 7449731147) (lf 3227925)) (node (node (lf 88520954929301) (lf 128655343566906) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136297) (lf 119311441764553) (lf 3227975)) (node (lf 10805829783) (lf 12819292335) (lf 12986944728738600452128) (lf 3506547))) (node (node (node (lf 7379382255801213173892) (lf 14228185172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828759099802157192) (lf 972891882211819716) (lf 1958125)) (node (node (lf 83417800140907063963435012) (lf 10201563160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 53331750395977) (lf 3244321)) (node (node (lf 1269787) (lf 14227865684) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 999920078253801626) (lf 3342675)) (node (lf 725166411895472272) (lf 4765294659) (lf 59930162274341) (lf 3473789))) (node (node (node (lf 253969) (lf 1106044) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 120410416439491) (lf 210015244501054)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 102157552558725185994768402) (lf 3195179)) (node (node (lf 1946378261) (lf 125358956118106) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 68725987057693) (lf 3408225)) (node (lf 55528894308389) (lf 46734412161093) (lf 6913040457) (lf 1187973)))) (node (node (node (node (lf 1597587) (lf 1089632) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 47833655337027) (lf 1071986469458493610)) (node (node (lf 270353) (lf 14630920282) (lf 270353) (lf 270353)) (lf 3154468903) (lf 15906480331) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 47834326425623) (lf 3162431)) (node (node (lf 1302559) (lf 15436071014) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 69825364418639) (lf 3457387))) (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 1384489) (lf 7896134315035445444742) (lf 61030076833839)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 14027448523) (lf 3227927)) (node (node (lf 119307817394327) (lf 116561655005256) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119897) (lf 119311374647496) (lf 3162443)) (node (lf 14966579355) (lf 1564861) (lf 1925349) (lf 3408249))) (node (node (node (lf 237573) (lf 14630838362) (lf 237573) (lf 237573)) (lf 58827831894059) (lf 972891882211819656) (lf 130857723101360)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286643) (lf 14027448521) (lf 3424547)) (node (node (lf 102814874558611) (lf 14228062292) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399019) (lf 1810525) (lf 3490133)) (node (lf 10699336765825203077155) (lf 5570617411) (lf 15369543845) (lf 3383707))) (node (node (node (lf 385055) (lf 10201735192) (lf 385055) (lf 385055)) (lf 3020251173) (lf 1053955576194228418) (lf 3219847)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524836) (lf 1531274456545771588) (lf 3391797)) (node (node (lf 4093911069) (lf 14630748250) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 121510733455565) (lf 3375461)) (node (lf 125905424130211) (lf 97926090784102505085681668) (lf 6912811049) (lf 11275378728))))))
set_option maxRecDepth 524288 in
private def p2457781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c1d8888f0702221c18080e313b6271c32a439d861220e405580a9014e026c41e806b00d2019c3fb87cf0fa21a4c34487dd0eee19cc33b85b30b6a18ec154839f0966069432f83d3010a1ab43418723075a0d6c1ce8a29064604640f489c70046170431c4ad18de619b2566cacd0cca22ca567c6f30ce52b3645b88bb0b16157c05480a70116021c3de87bf0d261a243ee87d10cee19b41cf837b0b560f4c2a98347110e0e04565c373111d2abe05580a50c022aba564c5b50cda2b1e51b8776958b044c5064ac38412095a560c7e30ce52afe06982f4957b1f8c385c7c30e151e363e1878c9577044c1a78152957301ac0338588956f1d8c3e987b2956b139421283fb0a42273427f4ab387d60f9c22d49db907a1fdc2e389da9563022c04385ac853b0a745514aaf88c2224a556c05f0f792aae07e8522955318ec32f4aa789ca13fa552c39f0ced2a8e27285009543072c2dc4a9f88fe157254eca1505f12a6e2c98672935f26bc3c14a9989de19e254bc5710cd12a56311866a952713a427589c48cfb1f3433e4a918156029421b845a939327240424a8f85960c62546c61d0c32122c2354a8b819e0bca34dc69b00c92a2651c8664950f26c43e04a8581a6140233dc33f0cc919e633d8678950710942904a818f8e282c28047ab810a192435787730f5529fe05e815c8e7f1f2c39f4a7d87ca126c20c4a458cda1f3c34987dd1375289e1a68a218462095250ec34d0645285e2c7897c942714bc2278534941b14e429849df8ca6277a4fdc1fd13ef089c12949ed84520c9a406c7b10eb11fc62c685b48fd70e8c53047659052188c410475b879a0c0239ec6690de7280c3e7468f93de1482346c7c30ec90a764e6852080bf1f7c3b0400181e620b400080fd100a283402f4135810a0eb435687a90e45017e00080fd100a20b407d80f3106a00a401386650f7e1f1c344868f0dfe1b2409a805f100227ec4048a63069a27b202fc6650f8a1a3437987bd0d261f7402f87f10056009c3f58a29068e0e7c19386770cea2984109859f03a21b4c33d86a7143a0214412829d04622912000c0f3105a2054000873d100a0cfc509802d005600a437f875b13f60bd4404866114c6140c1a6881113ee1ff239ec82d067e16c601580290596285a000c82d101a2014079880114520d1c1938001068228843fe4001905a203440280f3100220545148835073e017c3f88029004e00043f586650f7a1efc3e287c70d261a24346868f0fba1d6c39e86c90cee04d40d885b1020e074435d87cb0da527de2fe860713ed12ce25884b2943b28741cf83250692289a406c80d102927de4fb8824901b203441a4a3d805a00a451e4a7b871e0bfa406c801103a009c014882d067219943e3868f0d9204d40e487c50d1a1cf43df86890eb61ef434987dd01e616c433b839f074620241c789ed0d630d4c16483d28b6300b401480270b1616c42d78507102214bc29a853708362032343c0850d0e1ac253cc38106d129de276858d0a9929d61cf832494e719842814a718c8a19ca537c58b0a6929b616582f494d718d403a46f18f861bc2534ca670cd928861df823114422092533c9af0e0129964d7875c94c70ec41924a618b2619da406c44d101928361968341067e1ff44008a0d046228a441283bf1441297e3398a5d94061dd2362c02b0052009c09a82f914a61b1252dc2b501311d7e3af866d0d1e1f624e5c9cb0fb929662b285b494af165c2dc84b3896619ca52ac6c90d1e1f1c3324a538fa61bfa3c0c7d30f01294633281350f8e293e3be86c8949b18f42f5468b8d161f02365c7cb0d95292e33b84bd0ce92926042815d0d521b363e686cc948f148425d8672948b090c3fe4a41805a00a45204a43882a01d2520c4e50a0528fe205850e947b15c42834a3b869a0c9251cc7bf146f1f4c3e84a358aca1a243e8866c9467280c37e4a3184620c9a4f5c02d005227aa517c58b0ced28b62c786769457162c2974a29868e0c92513c5fd0ff927b64f687fc944b169429a4a1d8fe21fac33287bd0d261f7433b8675097a2872510c5f514022082383ca210e0d288e50a82f094431a4c50fc7bd0cc9287632380848d231a443824a1b8592095250cca130eb5285e17a8a158dfe284e3448a118f7e1992507ca050cc928361a4832694171a3c3af4a098ebe1df43814a078fa61d6a502c7bd14071f7c3ee4a0184120bfa4ffc5650cd91bbe3dd86ee93db17f44f6882493fb0d9c38ac6930e2927ee16689f9805600a417a49f7901a27d621b89e893e7104c23049f18dfa1ec634987b10cc527be3b287c30fc527b630185bd10411cde3dd873693d7139c28149e98a6e14c24ecc9d90dfd279e166838105e11e263ef87888a1710542858305073627961cc807493c70f64243846b0802278639f87cb0e55277e328809893bb188c30b47998fbe1e624edc5c9004527663e987be93af233406989028f1f1ebc3c749d5818e14024e9c16b0ab11e16346878493a303f418c49cf87f613fa4e6c76113971a4c3ac49c3801e07e44e149c98d5219fe032867f0d3919e633c800e938f172c2e68022938b003c4e1c0650cf21f2c34d49c18f7a26fe3ef8706937b0e3c1b949bb874619d24dcc4370a5926de10f8221136b003c042867d0f9a1aa24d9c6a9010926c633489af8d161f524d6c35102a5) (q (ReplayFast.packedGroup 6 0xe3c1c9839111fa01d4165841114451a9e3e4866485672c444af89630d9224544ad85f512b206d4353818910ae204c2e185bf0b820dc401182b315aa195426784cd0a691a9e4ab895f12a61a765078a9a83130b244af818916be24fa0dac32d06662cda0c4c6c9122a257c0c483c7079a2c240da44558f861c020dacb0f12bd06264b1895f08aa25844ab85e5088a1b2448a8b1110ae225c409818906b20d4c46388fd0cf61f043e187e30cea19cc1d485970c162caa0c4c37106e60f4c35381b5031208bc115865f16a62d4222ac9630d9224544af8b11112a204442a895b0bea25644b0895708aa0cb41a988fd059619943df87c10fa61f0c3e886ff0fc62d2c33a867316860ea42cb80850d521f3434e8b47169e19b41c380650c4a2cc222ac6c9122a256c2fa8959161a23f419983d31622225c40985bf12ba2ccc32f84e108aa081c03a81d516252cce44b88130c4229ac0c4837504b2199430c87bf0f371f4c3cd445584ae11542f14a238bc607b45114b118c761b2448a889710260b244af8b3306f60e3c1c983c7079a0e4447e8b0900ea0b2c5b1893f0c0225643328a6b0f7e197c3e984a10dfe2c425b1c95f0c762c3e5448b0e96c31f0c3e086649667257c5998b5f8bf618045ac895a96bb2d2c32080850d521f3434e8b470c4e18940324b33927e255c4b0895f12c60b2431d86c9122a215c44b8b3312ba18f4321864112b6182c0da865f0d4e2c941178b5106e11a9e12a8053162506d616484df0369182e11f889510222154196835311fa19943df87c10fa61f0c3e887e31686021435486a70f9a1f2c34e8791168e188c30541b587a60dcc58981b500a60264117825496672ccc2e2895a9667258c4af85f5166625625adc4110bc52c7e3328b1f0f7d2d662de895896af13b44a94b55819204ba5a9c6310c6601d2577caef01092d461478276969f15d43338065169b0a1c1784b4b8aee2d261c4866c968f19ac3348389070e15d40324b4585520a9c18b4b4387562d062cc8676967f033c1c482f296232c442f14b3d830a0bca351c0650ee61a8a59dc4ed0a412ce62b28954966f2c3447e4b358aea19a233ec67d001d2cce31e8b318b7e2572397c7bb0e5d2cbe06382f2965b1d2c396c7cd0e592cae2e2895c9653078c1084b2780a6052a592c1e706e12c8e2b2866896431bcc3354b1f8fa61f443354b1d855e0de258dc89710260dec1c9839105e2258403a81ed082219ac31085e29633163c58bc63d0ce52c56139837096270dcc56983d2962307b41784b0b8b1614b2569c1b50312075a364c95f0d92254c42b834d0646298c40982290232008c118895b0bea17044ac49c78bf624fa364c6c912c51d8627689548d930d34191823112b6298c42b881315a618f44ae8b0b11fa17ec49f89c70d9219ec46346c99026215c1a68a6306462b4c31d823112b618f44ae82c9161623f428d80f3138e231c4ab8541067e1f1c3be86c90f7a1f7c3b087c10f861de43df87d30fa2164c293841b161e072409985b90092134c22f4b0f912e204c1e9837b07260e444b0866b00ea1884270865e938f0d34531810b138d2c2e4de80c3138d2b4e1a683230462256c114822d14c6215c44b88130bea17ec4ac893f161e23f45858ad30cf6231c085805315ee008c04c842d0812137c22d4b0f869a2c361c78a009617164c4ab4b09865a0ccc47e838f07a529ae31b8a6a8e671f2c3994b0784620c8a582c2d307460da2581c665155a149a571c7d50ef215dc571866c96030eac2d0867695ff10fc26084cd0cbd2bf6159827695f716442dc84af0a412be618182ff032e03ba57bc3b9021e0c923d9c7b30cc5296e0228a5a939f139c4e74af5859a0b2c4884af390e60262578c1c10a692bbe3e586a695db0f9423f4ab78cc62adc2904ae7806200d428b4acd9156229c1ce851b00ce01ac2af8589116e22cc05480a7014a021c41e86010c06224c4418acd0cd21f5451387c311161f04332832d067221fc29e8ae695d7021408186ad0f521b02574c2cd05e12b9e0a98155017e0482572c2cb13a12b8645789f38c4619a245dc0ab014a106c21288ba8ebb1f0c3ae49b193621d723c1c7c30f051b1e3e186c6873b0e74459473b8cc21402341c7c30e750e7644d839d01520294033806b0d0616244f988ab144e220c3038893137314dc4dc4683911622dc3418ae10cca157c3df87d30fa219a42de8acd114d2b8e0bf85b48d07019c03586830b112b86455806700d627cc2c44adf81c60c024f9c5f50bf6229c449853713e52b76104824c95b7034c2834ad987f6141a56bc35907a52b56061837295a728143394acd815602a431086230cbe192c4574acb915627ce2fd8893015602944f946ab8d56021255cc4490b652ac604286ad0f521b640e74a6994ba16d23bdc77d0ef522ee22c8892907313b455547dd94d20bc2391c5530b691a4e1c0866c8d130dec336455380be1dd21cecab11166022c04385ab0aa60e7444588bb1572162c341868907820f1c33287bd0d261f7433b83a315951a2655c839d11161a0c45b88bb0b16157c33280a9014e1ef43df86930d121f743e886770cda0e7c1bd83d28d07029c052832d06660ce4443887f0a7203a40aa439d917622dc55c858b0abe02ac05480a70116022441e87f7159a0cb4451839d0cda19a41bd862107a6) (ReplayFast.packedGroup 6 0xcfc45e858b0b262394089852f0a7618044704b858a7610dc2984b83846a10f45b94b81854627225bfcaef13661a6c5b483fd0a0d2df627580cd15010fce27483f309fd29f618c8b4514fa04125bdc4b30b652de627486e296ef13942914b75859a0dfc06a82f296e7006c00b804496e30bcc0bb836896df1864245861c96db1b3437b826506d602c40ae4a4985462922540ca810cc92dae4068a8496d315cc2b7867e96cf0cf4594c2cd16512a4e0f781f515252d9627484eb0cf12d8e27a868096bf22a443489c896b3181c4a34b518a722d3e089852e968f13cc3aa42198432085c4da4b3789ae16ca599c99b11da2cc619e86649657044c1924b2986fa07d41784b1b89ca2812589c9ef0ce52c461d18318961f18f43aa87e10ce52c3626084e296130e9c1d289c895ff03cc1924af78d6e1a7a576c0a3013e16e244fc89f0036005c00c876e95ab1004007873090df21bc0ad4ad3874a2baa53ec6bf0d55288e40d8a058eaa1f824f1c1cf0d0a1b6243dc2cd0ea921de2b783fd09fd21ce36981ce90df1b344d9486b89da148a433c867066e0cf447b486791b60ccc46e486390c6219c4ba859b12cd219e2c7859312c9218e4c689730b1a260242fc2d3062d216e4c4856512f9215e26184cb08bd214e41d83eb0a61114e229865e909f03ac1cd8300909b03f42934849909223741a088c090930ce419b88bc908b0f942ad48419242188c48e483d932e180c47a483b808e010c29848338996110a415c9a50c46265a40dc3a30ced16a601980310605169e2d480950b4d205e28a81990a1d204e08c83248ff7299c335451f8a3e0c6a3efc1e30fbd1fde0fb89e68fdb0c0c1808293041d1f7e145820c8047205c01147d390261f7a3e8c8070fa51f3641987cc8f97207c3e547c3905e1f0a3ddc8370f751ee641587b88f6f203c3db47b590061ed23d9c7fb0f651ea641387a88f2b208c3ca477d8ffe1df23b9c80b0ee51dbe40d876e8ed71fdc3b547698fea1da2020c02f008100de3f780368e4f0094393409980661f4202ac02f00a9015e0178056809f0274027404d813a0132028c09d00a1013e01c804e809b00e402640518072014200dc01b0131006600c8098802f005c04c402390b6008a3efc85700451f4e42680228f9b21dc01147cb90c6008a3e1c87300451eee43d80228f7321bc01147b790a6008a3dac84900451ece42080228f5321ac011479590ce008a3bec84500451dce42780228edf217c011476b907a008a3b4c83b0045023e0478022811b02340114047808e008a022c045004501060208022806f00dc01147278fda008a048c0910045010e021802280cb1c9c032400f8e4e003a34cc7270d3102163b980848db71dcc36d46c38ee61b0a350c7a90d411a163d486848dbb1eec36e46818f761a023abc7bb0f291ba63dd86e88d7f1eec35f46b78f761ada34bc7bb0d2d1d063e687408def1f3437b46e78f9a1b9a35ac7cd0d691b863e586e08e3f1f2c38f46f58f961bd235dc7cb0d751b8e3e186e28d5b1f0c35647558fa61eca357c7d30d5d1d4e3e9876a8e2f1f4c38b47298fbe1da2352c7290d491c6e394871a892f1df424b47518efa1dba331c7b90cc51d1e3db86628dc71ed433144f78eaa13da370c75109ed1b7e3ab84f68dbb1d4c27b44978e8e125a0efc6e103bd1abe36e81de8d5b1b7c0ef46a58dc6077a042c6af01091a86356808480cb1a94032469f8d3e0192342c6a100c9003e342800e8d031a04007450b806a142a4dbc03d136d277e0238afe8b630d3c57b42bb866616c2082c03b0209028605082ba839f027c0e741d1813e074206cc02901b107ee01581fa820f00ec08341038076040a111c03d0445089601e8224885700fc2154401805a10024e3c02d13c50ffe01683fe880700b4201404f804e013a026c0270099136605184d880a3009c02840d78052035a3e8c28b16511f061a98b0c8887011c221443f808e10fa220c0470881138e05584e281db00c407640ef806203ba078c03101e10156020805480af010402b41d7814e075a08ec0430239047e021811e8473011411c41218086048211ec045047908ee022823a883300d420c4417806a105a108c0330421083e019820e841b00cc10647af814e2b4a3cfc49b15d91c0601a8a7c836b014c0a94189836a06244ac41b58b7a06d20c4c18912ae06d41e0895f078a0efc1e18189112e215c1da89df102617142e485c700461c04382c601127d1c060c4896310ae225c1d983b501320e7c26f865f16a20ddc0b580c1018625541808b270b1e23f446386770d93281433d460b862e2af433a41b583120ec448a896310ae225c1d983b501320e7c4ad895f0d9225640da89c712ae257c26f8a0f0c151b264af86a78bea256a305c67514c219dc31d863d12a6162c2c7895d0866255423d84d08313062449f860b12b62d64300895e8c1717ec4af42b38f5e1e7a0c4c60b03120acc1bd83cb12c21b2448a895f079a2c243808959071e23f416586a70e521c145448b1a8e03257c325895d15122a52305c2b30bca11140c48b110d9224544af864b12c625844ab895d0e020cb433287c10f861f8c33a86730752165c3054701912e215c159818913be0b241e981d316251bfe1d486748d53014c0aa42b38d9224544ad8189112e204c4af85f50cae25640da82b306f6))) (q (q (ReplayFast.packedGroup 6 0x1f8c3f084550e2e2cbc1b44719859a0e0432182a306ce18b438c84550fed27f616689fc966f2bdc06c4afb912a20442a3895f067a1994569c2cd07021efc3de8a3714a61c5c501869316960da433b85750b322cba36ac7d90ef616d235dc575166d040e36a8a570976073c29385210da613c435d81028dab0e941d183a70d421a1c36c874f039e16e426c84490a4e148405d8ad2815f238c46e88bd176e210c3fe8881059a0e043498b4b0cd615d45de86730fc61f9c22a868d0ef62cac47286d50d6a19fc14380ae8dab1af436a89b3039e2bea5decb4b11ba22f45db88430ffa22045ae88ef165623945d5867f0c562eee2df88ea97571af45d589b30d1a12ec5dcc5270a4202ec0814bb78b16164c5a888e4883b210c3fe8881074a0e9c1668381176e19943df87bd0f8e28dc52987171406293c3498b4b0cd62ba41798575050e032420e86850d361a8c33986d10dea1e8c5ae815d0c5a0dac0f98264976f210c3fe8881070219943df87bd0f8e28dc5298a030ef61a4c5a5866b15d215d41438796815f0bdc06c80af09e2148a3cbc67f0f2e26ca57dc5b915f612bc27881030a4d2ed631e899a97270cb419e833b12be2db434684550746248c46a8b55074a0e9c16683810d262d2c2af8575176a1dd45018b930ce52ed619d833d11aa22c4438882d12be2ccc29e894d176a1ad433f8a7f03ea0bda5dac6d51366073c5d8c4d50b712cce19e8b33018e090417b4b93870219ac34985751696257c5b6868d08aa0e8c49188d516aa22c4438882d074a0e9c1cf82cd16ba2684595896f176a07dc31582f70cfe1a144d986b909760364057852696db0e8c49188d516aa22c4438882d074a0e9c1c087d50fc62b8c5d586930cd619cc2ba8b5d0cfe2edc4d04b558b16164c5a8896e8f2f165c5bd84b30aea278c2dc46098052009c0008130883b0e941d183a7059a165c2c985af0d4226cc36286d10d8219fc141836b02ba2e4c5aa403980721f54345841d0cca22c220ec0390faa11543ec877b0f9e280c38a87d705661a2c34686830839119620985e2883b0e0416682f307461994491841d0aee2cfc0be88d50b6a0d3c5ce441d8cca257c1c08ae903de1fdc16682f3165227e42a384650abe15d420e44658746248c43883a5074e0b341c08b7b010a1aac4d987970cfe2db431284650b6619cc26b863d0c111196438858b0b2619c44b78b5111aa032434084650c2d00e63498b4b0abe15d437e803908aa1a0c346868b08392cce289895e883b1bf416689f916521a1435c838105e6031c33f87f7074a0e9c332895f10e2264c4d985970a26145c1f78413129a135453f80c900962ec420e844c94ff257c06c88d5016a02bc29c852312dd1bf616683811162225430188a50cca1efc52982f3018e145c2098607112100e616686fd007200a4013800113f21c0e3818a4f026100e637e87e30e321a4c2ba83810cd62d2c1d283a70a8e0b3453f803b000e00e443886650f7e1f1c5298a4f16522cbc09986a306d616bc37c86730c2a099253fc54713e21a443e487e30e320e0433586930aea157c5a583a5074e199453f867316ba26845998bb78c562ed62df899296671f8c1d283a70cfe26cc53885c5166529fe1d283a7059a0e042c58597136619fc141836b02ae15624f8c7e30e321a4c2ba8b4b074a0e9c166838115d22ca459781ef0cfe1a8c1b589b30df2165c1328b5d0ce51bf6349857516961bf44f888d5107e1fe41d283a714fd1bf61668593176a1bf44168a1513f12ed601f803b160621c237ec6930aea0e043358b4b0a8e1bf25d9c4130a1d2ec65748b29175b07bc4e246fd8b261c641d283a7059a2eb45d5867f16520a0c37e836b00be05745b3c4f1016e148a4f8c6930aea2d2c1d283a713e225bc40a885914ff19943df8a53165219fc4d98597175527c61d1839f16ce27c453f884a96cf201453fc34f165527c62a38a7f13e12cbe1668b2905e61a1405886d102b927c6349855f07460b341c08b2f074e0e945a586930aea0b345b38bab0cfe27c45944a7f8d2615d42af83810cd62d2c1d182cd14fe2cbe49189150cca14e43df8a53165e144a5d7c00b001a13da53fc719074a0e9c1668bad16ce2eac33f828314fe0daa5d5c7e30ef21b545d589b296cf0e941d3858b0b2e2d444d9895f0cfe28545b34bad8fc61de436886cb0d421b4c2cb8bab8966073c2dc4ba9834a16d25d3c6e30fa927f6594828313fa1bf25c3c5970b3215c434987d50d1611543ae8547059a0e041f98881108623c457789b30cca1b943668b7510ce05745c3806101aa173c17b8ba583b607ea1f9c5470ae21a4c3ea84550eba0b341c08a3d07e60cf443888b113661b345ba815d01aa0bdc2808ba383de2e525bac4eb019a14021f9c5710d261f543ae8a3d0fb21dec3e78a030d16115416683810cca2ba45ba8b2905e621c445881ef019a0fca523c59f148d2e862cf868f14e12e7e2c98b2b11c92e761cf8593165625ba5cdc5710d261f643bd87cf14061f5434584550eba0e941d382cd07022ba45ba8b2913f20bcc0f780cd0cca21c445883f387e62dee2cb8b7a87e72bbc4d9869b07e619f25ccc59316ed2e5e31e8986972b13a4275867c972702dc0834b9183ce09d2569c3a715a52e3e38487e1063219dc5c6c0f314552e2e27289729713044c5c24b8791d6) (ReplayFast.packedGroup 6 0x1943a74ac78aee29fe1c2866c8807100c397869e8ee31a343ae8b77024a2a8a24dc7710935285e313866a8937236c5e3890a87cb0f9424d841693fb2f6c28b4771801227f447a87711351285656385ba8dab1b543494771931a0cf4569877093fb00244d549f18d2e1a7a439c4e709fd107e20f81a88f47104c38cc5370a1d1bf65dd88ee883b299c34943f394ce0bca0f7c4130a2906a6277852082fb2d4444c41038d262b1c2d940af89ca1482030c7290ee9012e262847e80732f842aa400997ca012c4788009065a0cec19789230072257c5b089890ae21a4c3ec877b0f9e280c38a87d508aa1d741c082cd00c219dc33a836906ce292c2cc82a307e5018646a88b110e220b44c482cd074e0e945ce817d16f60bdc2808ba3179500e602588f117ca0024197833b13120e040d0803910b61a4c3ea87cf0fb2115438a8a0300c100e602588f117ca002419789890676068427c832d07020b3401c87e30fc211543468a370e2e1a4c5a58575015e2f3438c8368815f012c5f288f1001200e43f08a37131213e45c94039809623c45f28009065e262419d81a1070200e434987d50f9e1f6422a871500c31dec33b83a5074e19cc4588871059a05f45bd85b505ee2f2c57781ef03ea07dc37b86d31326073c0ba836b04ca18f45e7403980962f944788009065e248c19d88d5065a157c37e896f131215dc2ba81a10cee0e941d3867309f222c4438882d07020b345b68bab08aa1a3435a867f03ea0bdc53f8b32801326244788381059a002401c895f142e15c434987cf0e2a280c1b483670cea040c33b4009916221c4416898911e20e04166800912fa216c2c78bbd0d260e9c1d287d50f9e1f6422a872914061dec4f382f3165207bc50a817c8097012c43988e880972f941c082cd00960cf419f8881108622f405788e30ae21a4c3ea87cf0fb2115438a8a030ef601842c788e7173e19d41b4836702070a8c5c340af80962f9427c833d0ffa2204199833f065a0e0416681030fc61f8422a8a370e2e1a4c5a5866b0aea02bc5e6836906ce1a7c35b86e915e502be27c839f074e0e940574103867a27f419f884311020ccc433832d0702040c34987d50f9e1f6422a87150ef6018633b83a5074e0b345bd85b30b6a05f45e58aef05ee1b9c3698749039e0184031817509b20dac3008ba4820719dc1d283a7073e19cc27c88bd108622042ba85771656239405787d50fb21a343bd81028097283c5f289f1009606a4473404b90861ff44408547083a19dc52585990cca012c1c087bf146e1a4c33585750f4527c65f28ad313e200e45de8afb12a92b4e2b88b8080732edc5cd803893e32f945f6858f001227c43328819113a2b4a004c4f90072012c27c803900112fb627c8677007206a44f84beb89ce1d525f4cbe911d905662b3815897d316f44754be78bfa26120acc1590a992f964d388f317ca17f44ce4be58c0616f44ca4be3837e03125f0c1bf0ab52f7e277875497bb1d543df4bdb831603040764b3d967a19925ecc5370a5d2f5e2fe88f286ff0b341bf4b3d8f8e1dec576437f86fe2cf25cfc3a3173e23725eac0bb0ea92f4e1d1892497a307bc17a4a8b859a0dfc5454bcf8b7a266a5cfc39f069e2e7a5e6c3830cd60a0c1b34bcb874e0e944d94b1185a62c425e4c677074a0e9c33686690b662dec1c1848f13912f1e30185fd120a2f162de8906893312642714bc3910e005c00d80190f692f0636c81a3039d2ce62b88b3896c30b344af897d10b6139c524cba70d2521ce4c48603130617f42de898482fb2bb45bd85b515de05f44394a15949203242c78b7b0b6626cc33f867d090a13cc2a549f192fa2a2444e885d103228545b089f0977b15942c786930de619da50bc5710d261f543e7868b1406199450b8676976f2e6c4aa895f035315945c040b7835202dc0ae4b8195121a4a5b8c1af034a04ca5aac4d5084611323b8ca890d26157c50a838112c6180c4cb82cd05e6031c28b84130c0e25422bec57d0d0a1dc2579c33f15e52cbe00c877c95e70a0c59780d905ee076c5794b2f801602c417b8af38ba607ea4fec867067e2edc45e47a3859a1efc3de8a530e2e280c57483670cea0a1c5c047198a8e248c41688711162235434f86850d6e1b4437e8bbd12dd1bf64598b51165616942d183b715e51b1600c87c28343248c5aa88d480970b341c08b708013151c16683810342012c3ea87cf08aa1a2c38a8a0313f20bcc1b48a610cee02c42cc815d0d9e1adc06c86e30dba00243d1867b1161012e2a382cd07021a4c335855f0aea27f437e804b0e3216be41682bb100906862a382cd07020c240d087d50f9e1b1c22a8715140627e4179836914c219dc058859902ba1b3c35b86bf01b2041c37186dd00121e8c04f809d026506862a382cd07021a4c335855f0aea27f437e85af009719dc3f187e10fce1b1c22a87170ef627e417983690cfe1a140588b2f0e961ae404081a9034203642dc8133009613622d7c6930702162c2c985af0e321b1440a8b510ff11c665698719177f19944384bbd96ce03640ae82f7035207bc293852307be1a025b8cb4b0faa1f3c22a871516e129265a58a67167d1e8e2cb8599059a0e0438c87d50f9e115438a8a0305e60da41b386750192292238cc5970b320b341c086930cd615d44fe867f0d4626cc3d187190cea)) (q (ReplayFast.packedGroup 6 0x11042b285350cda02fc061837b0a2e0ddc2ef888f060a1a4c5e14c47916602a40528ac3865a0cfc1a088871586220a61ec4e70ad222cc2de88ab0cca2a043df80c701a628dc443880706f60c1410485fd11051ed629d810d0f6930d631486689523229c45980ab0152029403485f50c0622ac44185c9188a197c2f7825504a20d4c10845db9166021c045806b186a176c4538c3d0c02224c2d6853718762a4261ec8b30bb6229c2fa88aa8bb722cc05580a90112022c2de85bf115619542fd88930bb6197a61ac8b3187a224c2fd8c34987b311c05580a90112022c62488a70b7a176c61e4c49988e01a403585cf0c7217b645980ab015202942fa865f08be17b44554c478b8a22ac2df88a7106717d445945db815602942e085db08b611842948832988b01a403585c50b7a18e2579caf309b1310e3a584d8988304ac2da4c3f8ad219a261ec6550cbd30ee1f384189873155444f4c3787ce105a619c51b18660cb405380a50112021c04584e50ae22a04063814d01e6048429181b10186162c2ac889e9867029c052808718652a965528a2897a30b3c5e84c35915616f430088a6986705540a980bf024130c6310865e985f179405580a5011617ec1f18892985b03a428943e388be0f8c23048bb87de22ea615c3b11852062c4de4c29868e0c0228fc6610a3d309e33687d50eba1a2c371850105c2199241bc327106e0c92612c2ff180b0e541cb807496c71d443f3486f8952066c03a455189e62d8a0bdc5510a9606ac0bd886e97ff0e041c383ad0e3e1a6a26ac6bb0b6616d426a817f13912e964458019002e006c3e84b838b7a247a3d2c0650f4a18b24f2cbff0ab11ece43f80190036005c3d941a987ae06a2008c01113c92dce0088ba4948700445214b5380222e0a57cc01116e5023e008808e811b004404640438022010a048c0110121011600880449077004441d40478022011a429c01110a529ae0088a6a95bb00445a949c380222be203ac01100e920be2cd867290470a2c13a4195832a075a3ffc35315b916a62c985b2883b0ff41fa89c280db0d341d88b06805f07cc16782f4804b0d341944015883a279a009c1bb023d00460368823005e009400a8013002216a23e1c42509da163429047b5888214d22d4c7c3069a180c3be42f98712033c17c459f8b3e29c2017cc05002a004c008877d004a00540098011005e1dcc1d887ff0f8500be41787b500da208c01786650f7e294c3fb85a8983713b460d4c1d8c7a19d260dc59b0a4530360e48b26904f166c33b47ff80da208c01285f50c06209c58387fe836313b42c68522806715c4553402f905e0cb40368823004a00bc01985f5104e06c43ff823104a52eb62728524834f06940d3867695ef0d3c556c11314c501b6036882e906f0ad411d406d802a004c008883700da1df241bc025069a301240fc2d709d61d52258c5bb09621362407c0fd16ed201e2b4866c90072bdc06b47f589ce15a428043198ae21a4a14fca4b14f907d60fa8bac806316345554025905e0a7c0188033004a200c1c78304804b00540098011004a0c623f7c64115dd0c663be81b18c06208c036c5fd183900d61d58319036219da012c8070f6a009414f8035101e0b240368601104501b619986650f7a26fc165806d005e004c0198c1b0c5e09443108213163e0c5c1bd839f06e20abc13b40f9875603e418c45118cca2ab429240358abe0ccc1658035006200bc00a8013002200cc1648c0504a20d6410987b30cca1ef44df831b01fa008c40f85710fa614dc28840258f6a20dc403881f06660b2c3fa87ef004a19943df87bd0f8e28dc50189bf0ef619b43348b4b16862dec1c386211836208c3148c0c983700d401985e295cf163c33b854d073e055c1b9480b886a116a14fc29f0f6b005400980110f990a7e4058807002a004c008881f053e1ed44178c1b15cd0a7e41b880b100e0e8c16987f50fde00c400a8013004a00440198303060a1f0c196837b0cca1efc3de8a370e2e280c4df866d158e2f341b38b4314960c5c2ba869b053e2bba611c33315a530861ec846a95cf2a245734ba98b2a2ea260fc1010a452b9e40f80150026004456986930fa6157c573438b8d0a1c741c54c1d8b7a209a60dc32d066616a62d4880298330e3c1b84b41874e2d0260bc18703062a8a60ac22f057a0ae2609c381163d304611683b706512a1e5438664981f07e41784c0d8cfe26cc605c3a9168a19d2604c2f50bae141a603c4d9039a16ea602c02f00660b2412b47fb8ff60bca381c70305e9300e1fe83f5138927362728aab139a2a12600c1c90b692ffe263855a97fb03a41804bfb80e201bc31c4bf9884e10a44da43e387c6110a2c8c59110990a361b9828d06f12fde14f81dd04c52fd624383fe8f97228c00c80170f95270e0f989c297e70e1c5f8c62b0cd52f8601f867f17c12fbe1aa8a7a97db06ec08e4be58b8e17243dc4be1897206cc4d94bc786320a9418d4bbb81920b441794a438a2614540cd8a4293cb213c4f24bb780a611725d5c40f0e312e9600c801b008516762ce8a709747180c4ac4b9f89ce15325cec0bf01d92766069867b13b20bca5cdc1db04fe09925c9caad0cc92e1e069813097031f8c3468b7696db16fc4d04b618f9e1ca42a5471b8e361f6a599c55f0a252ca627288e295f700fc01d852495e7) (ReplayFast.packedGroup 6 0xad411c4cb58702225c38d836899671b2c0ad4cb18ac22a1262cc53718b132be0878328995b0d345184cab87620dca654c9f5194f046464a47bb802e006c3dd4ca5823214d2651c3b914b60d1c1db8b73064d3286328865316e5311e6238370993f0d245834c9d887610f400b80468047006c00b80190045326e1a48a30993308dc5a985348d2b1a540284c9786922ffa64ac5c90b8e010a4e1c9c301de01bc1074c93946e2c8a648c4c1087d323e101830294bf297c2db427589ca2ada0f5c61f03d609d23f7c6430fdd32361a78a62991703941804c8987360e6403a4a8189ce15845404c878ab215540b1847500e932160fe82fe99070e4c1c8807499030ec419147ab8cea292c3d54c7f98fa23ac2fe898e98fb17d430188ec98f72654437c60311e5019e033886e984b019c6124a4380ce290a5a9c06716a500660338018802f019c00b401b80ce006a535c06714d52b760338adc8a17019c285405580ce015202bc06700ad01d6033807498f30a241c54c7789ca2f743324c7589d213ac4db4c738ca210d42f94c7180ce2a4400b801b0032011c2f94c6f80ce16042bf807498db14e428a401186960042635c29304211b16033801b0d8930160338c048023019c0088bfc98d315c44f94c678b8e17243be4b2f80ce006c5974c658a5e318e05f811c8833007c00e841918c301cc1084c5f80ce006400b801b0ee52f8e0e18be2982306ec6084a2f873e28ba62ec39f14c1316e2fa890698b310cc2964c578c7a2422579c33911ed045e08b808c956b15c42c98ab509ca1f8c3f087e70eba1a3451b877b154e2a8c29086690cda16a41fe8183085218ac5794499897e126262ac7e11375314e1d182d306393146084808c959f2b3c3344c4f893623e2626c1c50649312e1168a1c98931dc42da4c4784b21862622c22b04a530f656789f298770a4c1b84c3994061ca433b86730a960aa425b87aa893b23e416988f688ff127423f4c3389ca30be5d38668984f01bc2c44c11818605b25b9c067002e2dca59ccb3912ae15a44ba4bff845a0c8a5fcc0670032006c00b87cc97eb110c5f8c45d08be128420c4bed80a6095a5f2c05304a92e4e15b8a9180ce2a42572c2dd1725276619f89d880130b74004458586622b922c1c58300e216125d8c38917fd2e4e11f849a883b00ac20e4b91807e2fe2549c02b1525086601e82189563027c5584b5f904a2d7a57cc34d18212b861ec8bf4959b0abc5c8482383c6208a565c0c317d92b0e2e28be4955f117426084608f53019c00c801700361ea2009c0c30025296e0338a5a9523006457c4a7392c226ac5cc897094cb0fbc2f14a478826145a50cca1909fd27be169875493b70e8c42f48bb818e0c0245bc01d0406270a459cac7161122be2c785650b6522ae2c9852713de2982076c01d01d9229e00f816c914715c454347fb87021fea44fc0d306620bca44dc59714e1225e1c0866a9127147c555488f83c6083a445c2290645221e00e80f091070d5c29e80e90d5121fe21485909067008420c480385960c6a3ffc38317e11fce00f80ec8f6b2b4433a476b892a123c2dd45ed8b2e2ec22edc25704aa078410845118cee06bc291439d8af619b20a6c57907ee13fa055c0fb0b42148a054c05f1406291a053c203060902963238674813729943fa408b88fa1552033c067116d022619f89d901a629ca043c1cb0b6901ae1f5844080d30fac221406780d201ac0338089010e1622044c5e50b7a2b32043c8b31156311c034839d0a36022c4558833114e170422180ab014a104c22d406980d222cc0358087112e143c04488a7186e17d44558c450bd9022645985bd1595021e04380690bb622cc04485bd0b82170c455876b017e14bc617408980d213e4459806b0111021e03488b300d6144c04d887f010e0cb419f8341110e220c18182090113229c61d8aae810f026c43f85db00d2228c28988970ae222cc0448087011601ac053889b09ca19943df8a0709fe02a40a685bf187a11fc61c414d80d20fbc4598aaf114d02a61f780ab014a17041f588a708b20fec44940a7916628442ed80690a5a0fac297809b10fe228c28988970ae20224043808b140e28dc288876b0186156444f84e7187a19a427f85d1114d026e2ed80a700d2228c28988970ae222cc0528155029a0cb4079809b13b622ac33287bf146e02a444d852d07d61dac288c5c30b9a2b8445340a9916619943df8a0709ca144445d8aa6813701a445188b3021a042c44d8b93186501a62ed8089010e022c0358a910b7e17042e1847f0ed6155444f87b5113601a443f809b112e037c6248516813721fc27685c10b861dac05685bf115e22cc2de809b0fe615a444780a90cca2a043df8a07146e1d5455388070cd2124c60b82e50c4e200a054c0a9014e0294044832d0296042c445823d066e0ccc44187ff110d223e2b488b30112021c04580c701ba1fd45408bc30eb2309c16f87b080d32a4445980a9014a2b0c04380890116176c0358a910b7e170423f8555113e1ed444d84ed1166170c3b5806904ee199461e87bf112e1d5462485170182038c5e182cb059a222c44783b106f1312645985bd1156104c623c5fb11251ed604380890116176c0358a910b7e170423f8555113e22cc2de85c30ed601a413b87b510fe311c3328c3d0f7e225c51b85371146)))) (q (q (q (ReplayFast.packedGroup 6 0xcc455f4def857e08b412a42b185620dda6f6c623121137ae08d8b729bd319b43358a9f0c4633226f3c2bf04a92ffe1088dc8935f26bc2ec447f8aba11fc2ac43e788ba0f9c5f843bb87762ffa6f2c5b914ba2c5a4f6c11313d90fce1f9866c9bc712e452649cb8ae2164c33b89cb15452e065c08b169bc32b842ec4ddf85ae1a0214ec4e505393016602807502c635525adc63516b530966028c250602082c0728074851b0a3413b469980a21a642004ddd929617fc4774ddb8ae637660e685b49baf258c4c68b8b1356249c4158571059630ba6eac5e70a41288e1698a228d13281c51b86890ea91ede00b801b00321eda55bc4ef084e2ada6e9c2c3040e2fb2615c0d50ae614025aec64316b90e5e1cb8c2a97932bb45e44aa195da2a8226acaed09a92e862148ba084670d1c1194d4b80e6352a294c50d0a511fee16687fa9a1f0b346874cb189ce32c25e8c33d17a12d4e11b8b52887f132c21f4c21890e3082033c29700cd2926166857114912fb61ac8bec9ba3164c58b4dcf8162349a6a8c1191aa1373655e8b109b97170c1048dc984ae094c15e823c9b8f098454646898d12275254cc4f11531062e2138a4c81df106c2698456818303040c580ee9b8b23d458888dc93ab19844ea83009b87126c49a4dc1901a13fa6dfcb9911c936f61cf8584856b0ad411e4795802e1e526ddc2d3122536e60f0804496532ca44724233994608ca685cd0b125536de4b9863d12d936d666989969b67257431e8962865f0cbc4854db181fa0cd418d4c338ae230ca680c2091a0106360c680749b5f24d40dcc5fb1251054e0dc81c102a533f61a98cfc9b5b0b0c1e94d4f9256353c42f891498bf2f0c1c08c5e9b570cf43fb47958032006c3ca4a9f9a1a268a0b6c16d00362a7a6c6c5b31b1936a608680428d331a643984da78ade141a6d2c8f9067e230a6d1c2af03ce08f26d0c53d0a1d33066368c2d19823352547c0990499064e1998a8e832306440c983009b3f0d341d883289b3b02d406c4c2d8a7a30b265fcb65197e19e26cdc4c309550ac615883729b330b343d847cb80361f2a6cbc01d01dd222e1a688139116204c6974d959282164c4a24d938146027c2dd4d91884a21326c5cc831af90b9e173850291671ffc45946338c66362a6c7c3951a21363649886931205362e1ca82c504da362610282989b0f06942db4d85834e16da550c0650cfe1d3c4d984d91541321e6378c86965f005c5974d838b7236063a484d894ff15ec53f4d7d86e60dc40b18d7c980f1d246034d7f81e604ba6bec26d00e935ee2498668873b0e241ce4c358aea30d2447c28b111d2dbe2bd8c170cd914765b783dd085611ac3a08734897312e428e83df085535e65fb861c9abb0ec46ae4d7781e604ca6bacca3064935ce49a863d126d35c607185169adf0acc3f24d6d8216010a6b5c9350bfa237a6b4c8fb0666244a6b3c8fd066624526b2c381059a0d9a6b1c33d068222fa6b0cc8319550a3e1c8828f06e124fe49f857112891cf639e86749abf15642aa816308e601d26aec25906e11b1600b86c4987730ec1064a17870e285a6adc3870cd9355e287851701d2150a652cca51aad356623b801a984f01cc6134d579aa214d26aac37306ee0ac413b4d5381522d7a6a8c5c10b86010a6a7c8e3043624526a6c047008614ca6a5c2c719060a626a4c91b0ae22452686cd0d130d351e164834d07a5351607e88029a8713945414d4191da18f44774d3f89ca2c3a69ec043008a0cb419983290fa134ee1c78cd49a73105467d4d0d8ae225723cfc237064514a66868cc30f3e02542944d379a36256a69acd2112e1346e68d899c9a6703f458840c38186010a698c93b126215c44954ccd999a26a25c5cb8b12c534be0218045004934b64988593125934ae1a482fe9a5306ac0ae4d2786d60da4150826493f327e44004d2592b6254c541893e9a472bb44504d2192ce15c44a94d1f85a6248a676cced1221347605f80429a3715c44c24d1986660cfc4604d178fc2206a68ac9351036247a689c1670119344610282fe9a1f0e041b5483b8a6202fc41d4d0d8aaa34242ad449d95ea1272119c3250646010c1198b729a170e8c48a4d09837e14a25e9cbd312750ae613c82b882db005c0b64d07923a0ccc4824d0592721a4c4854d0392c213944b8419b8332066c18243bd812a0ef2680c349060533fe1a5830299fb322418043bd812e0ef267dcc05060933e648e8339119d33de4a885fb133d32d61668cb499eb32241824cf39272242c166836899e30a6403a4cef8c121fe2676ccd7125a2aac4614a05940a3072675c49b1279315e62b890699d3249c199890e99cf0d1c3f64ce596e6046421c804699c7268c31e899c99bf0d5c18045298182337a21fc529087d338600488df0c0624ca66fc18b02d929e61668a7899bb13944b3896f122e308c47f4cdb991233661a382fe99af24b4272892a999333244ac4cd586aa2ff25dacbb51341334e4c8863d131d33464d589710b26262a665cccb12d1333e4c2859312d533364b785931311332e2c98982999315c44c14cc785122722662c1bb01860482035c5bd0a6214bc265806a8f7700643dd48938ec61c244494cc393ca1e7c2ad4c4583fa3112660c4a5191132fe16d87b0997b14e46164cbb840a0c1a636c0e918d932e60868534996f) (ReplayFast.packedGroup 6 0x116c26985c51bae059c43186770fc61f843f386e3146e1dec08489611672363209fc053008a0b241ac8a1b17da08ac2de821080d301c403984e1042210445358e0508b501161ac805300d2214c09d8de7188a04fc03a82c914362fb414e8a9103a6052c06e8045086236e214ec4e11cc61944253865e82770d6409d80c7053a0c021e8c96112e225fc2b087f0857b101400d842d1cc10a7609d80c700d20d641e68b26827704ec29d853d06b2014c15e841b07a227ec14e896f07c725ac2fa8968853b0f8c4af89a7131233342b8829c87c738a471b84e507c61d8c50385011a6e15c470a43e39bf602bc2fa8593133d0f4609d82bd06b2014c06e814507a20f9c0fe82fd008e10b400d8a1b048a0f8c11e43e785922fb215ec2bd01ba214c1ac8053059209545f681e100890af642983e7057a025c0348359164e0b2416283c51451214e034835901ca075459343e780d2014c1ac81d30296024c1648bed058a0bf41f1c3b915ad0b161ac80531c76095215ec35900a60b1406e801719760af412a8b9309c2197c253845a87a301a4029835902960af472d82fd17d90b16029835907ce01161ac8053058a01d41ac8053059213845f2845b080a011209dc06906b2014c0a8813b036a03740e983d110a60f9c4418bf507c62fd44298069036a074c029835902a203a42de8de700362fc21f1c3e308ba1284162807497eb01a40da805306b2054406e813b07a2214c0e983e71106011c218801b15f20f8c6e4820513ef138403a48838a6610bc6a6485380d2014c1ac815101ba0d6402982c909be09545f6845f03c210b402243d180a6215c029835900d206d40e983e707a216b21f3c1fd13ee00621e8c05306b201a40a880dd10a504fe10282c317d904ee1ac80e502430754354410989ce13944b24069821204ec1ac805302420254088810f03a6372c441806900422fd2034c13b06b204840e986a901ca04440848053012a04fc034845c8243042409d835900a604843548e5907ce2dcc219842d1cae0074085823d07a209521f3c13b1cb204241ac8053057a2fb412a81fd045a3954086842f0a5637d2090c10902760d6402980e901ba039409b83e71a3a04fc22e842d085e2dcc6f7812087cf00840fe85c313ee006472b843317e104fe68e8405191201d41618e5c821304ec1ac8053188a379c0848b73086a396422e80e91a3a10241f3410986b2014c622813b021207040e9808d0d5210c4072845f08ba12846448dad00e904ee09f8e5f00a60d6409f8de702762dcc67e813f00a6394c7314de7845e379a731c4351cc3136c22d4e53827604fc1ac8053188a101425380431ca60b2465084529cbf042464a49fb9a02372a09fc13f06b2014c1648be517da078472e8c8903fa397c021840500a613844fd845a9cbf0d64029810b09c227ec0fe845b094e0b2432f8255056e08f272ece5b04aa0f4c190823c9cb7025c04982bd04aa296c1e94e5986b2014c354845f08ba07542508cbb991232ec03a49fb86b2014c72c810d086610bc088804313f62dca72cc35900a60b2412a8bed03c239542d8810b045a2dcc2168e569cab08f404b80931ca9395e021812103fa08a41294e558886007c0904e538212074c59349c58166060c4e2403189da00c23fdc9390ff6242a728c2130be5393e2de899e8b2b2e2c2ca89729c9b0ce433244039c3e100a725c3130f6138be717895e9c9305746934e478c4a189c34f47b98036005c00c87b89c8b09841b34e4383fe093a720c42b0e6a1d045464e0187de141a566c0171c01208e4118acd049d38fe0ae81db06d538f60f382389c772fb40f0823c9c73245c19988fe9c630ccc7184e37930a17d44c14e358b921fb2719c28b04ed0d5e104835705fd2eb601f803b175a2162718c2cb18ed38be4a683fb1325307e4948601126516562ca8c1e9c5707941084aeb80762baa57dc57109ca1efc3de87c70d16281c02f877b15c62a8c0578b7715f616cc2da84af1c552f762728bdc9c5b068c5754e2b834604945584e2992b617d44ac4e27930a17ec4a24e1d9c2e38725accb5911d5350e4c28957128a350c4b34e25826621f20b6c4df0cbd059e0b3816c9c4717d433d88ce976f14f45db4e2186a2014c6f74d4592e2235c4868925067e3512579cd1915e622fa6d0c207049d06d61ac81b493fb36844fe47b78f6e24d24f0cae113c2308270fc491091a16ca70ec9491c3718044c749fd93fa1562694cd2906d50b16162820504ad2aa62698aa89c3317ec47d4e178bea17ec4a34e158bea2652709c2c504ae0a5432f47b7920e0e044ce447f8f5217ec3db416782ce11fa14cc6011a0d091e16183d3048e0a62708c5c70b92023256bc1d315ad383e4d089930c46269a706c6010c062382705c60311d1382611785f2872b33ec1ca828b06ed224e3ea8a370d1a224c42649c393861fb26b7cd6f0c39381e049828c95a32b44339428d851a0de22c2c973121e249c2c288d89c0b17c432f4dd79bae243a701c6171ade19d2700c01b003237d26ffc5c70b9237d26acc097012a35642aa4dfd920a0b2c48e4dfb92b225a44cb8ccb015d2c8659086769bf30a541084db38026156244fc2cb113d272606982f6915b36cc4ad4829905221b445689c89bef208443288a5139137d602380430a6937ce48689250596243449288d71be3)) (q (ReplayFast.packedGroup 6 0x1bf650b8bf30df91b6e2c98a9b14c209340d383ad0e4a1b0c36d8085039e12ec571868d17712f5647285931102210c4718b290ae219b43ea87cf17aa1f62033c8e911ea219c46d849b11be0ec4196833f117a2cac472859306662204421855f11e6019c1bd8c830cda15fc3ea87cf0fb2238c5948bd58eba1a3450180a90ef62dd45bb824d1c5a16d2033c49b11be219c1d8806706e21f7c5ea84a50bc62fa66338c7e97ab219c46d849b11be0ec4655816311e6157c47488f5065a0cfc45e8b2b11ca164c03a8d8b058e23bc1e981c90b6a1ddc3ba8a37140627cc6e88be880cf12a40338bd4962b2c542e58d3c95ff2bfc0d84c719c02116a62fc8ff0b26243a5b1cb630a990386070808c988b133c2d64c3f8b1e3792616c5c717fe0d34108c231160e28c40e08ca1192a17242f98119021630b464880571c2608441294c2d846217cc6398019057e37bc12784511bf2197a5ffc2310692326c64f81c1194232542f9810b14361f2c21a805696c30d4465749eb98d62b5a327c64d0c9e0062218cb610cd10fee1a68a62829b139c3bc87770eba28dc3a983fb139e27ac0a68669100e1534452843097f3163c5674bd586e60a3c0c780749787320c1b949d3859637c2045c08b13a6023204dc09b187d2e960c881d6971b09cc1bb4b738c8e0e9433a4b378aca2d845914b31880e115a597c66913552bc64a2858f12a12b9e4cb89830b1e25da566c3b506e12b0e1da80189523236419c8926951714d429784370a891f4e0e28af08fa333e433243c989da0f22253c091094e12a46b8808f8b92023a3e6c2c9049d1f2e6518c9e811f171c046c08d011d106636981d081230d4c4278c890831023e048808f00311eee4cb87b98c0225423d9c6530ca200623d4cce119d51e564d38ad113511dce70480188edf283c40d4769925a0b4c48b472786962caa0bdc2d505ae1a04234817a8d8b2e34588468f83c208e223fc4e7185d0f262cd868f104d0db66378c2c853f07cc005802f05e2060c59b426d8cfa2e541eb850284cb00ec01e88031095093633982a90ced08ce493882f122d052e501872915cd00663628017165e180c3ca80191661011e2bc80418c4a19a201bce1f09fd008e1d8832a803728a424d4019802e2cbc2fe86c4802f005c00d801900460d4c56140238d8a006c00c80171786008c11983330f7a1f44501829e80472f0c3e586c50f76006c00c80170ed21c9c01b86650f7e1ef451b8a53140626fc23f876f053e2e94165814b01f209343b980230722320c1bd8bf909060bc444f866b16961f4c31082870d3601043dc8b5d0cea19cc1d4859715dd01066378475190e156c2c5836f0ce618ec30f40239786052c02087cb0f761b1433287bd140619cc2c58593159a008a020c7bb0032006c00b8047152218ec02087b90c7a09b2020c7cb0d8a1eec33287bd137e280c14f8ba505962d1400d8017003211fc12687730f7e28dc3b780f914a61da40208727006e2a44132839f059217143d48bf90c8a09445a58aef03da0bc41c3869b090635f2136c5f30f51099636286650f7a26fc4e88023140619dc2c58acc849b1b1433287bd137e0b2c07c8a030f7e1c5c529801b0032005c3b4803713762c441d18a8b10be18ec5a28a4b136631c436686f70f5202dc60e821f06da2c14140826482972f0c36286650f7a280c14f8ba50596005c00c801b0f7e294c0208b7315221ecc136835906f60bc417981ed018e09341e4814a853f1f2c3dd801b0032005c14f8d2e84db006400d801704da1f32561c0411522286a161cbd514f909b63e586c50f7619943de8a0304da0a7e1cf8c4484db1eec3e586c50cca1ef44df8a030f7e1c5c5298bc30036006400b8769006e34bc5d282cb006a09b43b98c5f158626ec1d187eb05e602c414f426d8f660d6400d8019002e0104548837104da09dc161828b04992b0e00d8019002e1dcc62f8b0484db184400c801b002e34bc3d9835900820dc413685bf15862ffa23fc7cb0d8a1eec33287bd137e280c00d8019002e00dc2a3858f145a16ac339839f055234bc5d282cb006a11fc3e6858f0f8e1dec3de8a030f7e28dc2b28b4b1a6f2dec658cab10b6911fe36286650f7a280c2c786730c76017c3df8a070032006c00b804716e632c401887d3004614cc638853708fd2cc62de87a89627306c2cd8b128efb162c40d4233865a006c00c801700822a443be801b0032005c5988337178608cc3e84cb98c7617ca622c01b0032005c33b8a610b1637d4011477d94361df2620c9630ae226aa1fdc3fb10e625fa5fac10d0b92010a5f8ccb91bfd2e4e330833f05e527ee27385610cca310428049c386a6363a441c4c31ab102ce51b8a0709ce201c33484ff0512060c24986850d7202cc06b82e50ea902ce059875490a7164c49347ed80de161a05fc7ed017e270a420cd49124920ae4b384e512ad113e227810912a51fc642089248ec320ac4d5456792ee25fc311897a893b1fd428183fb929e0fec4ca444f82121d82218c17918f11066688807487cf082c03a42478ace37620b3c3d70855054e59c897f131615844b0413f84aa094c161821080d3014c1ac8de7008a0b2450d8a2717da08ac54881d300d204fc037829505160a4c103824702a607041da853d0a76052c078841902ce17c42278e1282cf007c24e81c5073e) (ReplayFast.packedGroup 6 0x100a086c10d0a61059668886ef08762294410832d08061fc47078d0701ba074c062814f1a26059429c856702a624cc4ae80b30ec22b9c68b42b9865a1ecc00c85c9045e0afc1278e0f1a0e03741028301071e0efc15c46ef88762fd230acd110c2a04443d985c70be608ac6d446159c1e1d843f88d0714de0b2468886210c2a19dc339881b073e18ec4998bf10be6197c1c784c3045e2b5c00c46159a2228346648d8d12ba229441086210fc21f9c059877b0ace16cc51284d3089b1ecc32f4403822628c20d2c4451c2e263c30388eb1322189431388a5104221946c685b103be01342bb86770ce61a6c1cf87ef16022c1c3f8404d9b1a1f8c34586011042077c2bb85b10fce1dec69189911c8e1a5c313868d083e15c420184451c2e263c43287e10f361a0c3858565092a362c0b6823f065a1884164861502460134377819f0f66197c26985b9089a06940d1841b0a4617cc330821304620c743f846ef8c4e1a1436c80650e8a1a6c20f87ef039e16e42f684491abe148454c86bb84ba2a3230ac05714421f420efcd8b0b6236340ef87e30fc21f9c3468a370ef618043368d230d7616cc2da844910420a240bf85270d0a04a45e041df9b1605b42d88d8d0c4219cc31d81df0b66134c112c2c90cbd077e6c685b10ce6363c33b839f049a362c0b6832d088a1de43bb877b0eba1a343458a370c0219b470b899110ca2084452898f0c2a077c5638b4b182e24cc6a68189160e34ec3e841df8c4a0a240b6823f1abe391c34d8b0907160eac28886ef15320ba416f822503bd362e2d88d8d0cca1ef43e3868b14061dec57186bb1b362dec6c54d8d9b1a260a6cdc5b10cca12543de8a030ce615dc6c58d8f8c8218044c84d8b8cca1ef4501824d0cee1f1c3bd805f1abe069c0d785b90892149a6afcd59132218ac4144d598c4e188c6fb45b18a36164c2d8416d865a34bc6ac86fd1abe383c19b87f11b1605b45148323194708d42e38d6c8b633634665416d9ab21bf470783370fe2357c6c58ca31a5e16c43d98621078605b437e86071ae1363631189869b1731fc7074d7d881e1452288c5a10a2135ee4b6862312d1357e6ac86fd1abe35324aec95d0c4625626b8c94b0c46251a6afc33d1c1d356663d8e0e9a7b0edc1dc80188e4f328c3934d2f9a7a344469786fc9a9b37b44824d3d91e6235c697c3411c1d34464698623119d0b1e16380748377163c3b7401d9a2206ec00e4d11818606ec0b74417894a105a5a6c387169a19aa685ca37073933fe19982cb006933ce16484990cbd33ae20a8c8899c317242e3808c9963070408f4caf9a0232862e187c38b820232391c5650b1a1c8c3e14c9f94062c02596c401165a136264ac0c70189321e33287bf146e15e46bd8a1898cf069c0e74bf98b32069c2da40878b32021a059ca0701661fd25f4c5c70b9234724e2c1ad036633ca38dc8970e3635920b5c0291389038e0b28e06811b038c046415f82be02320b2c1650119046608c808c81b7036c04640df81be023206ec0dd011903c60b5808c815b02b4046401f803e03c20b7c01f02dd007600e816e823b007408e411f803a047a21fc353087d26b602989ac97c731044c64bd58ae22a120b0c16101192e5e2e180e106012c9646d85fd120d2c560b585cb01192c4e27280a89433139450c4aff86a634420f4c32703d220da57dc7bd15f6280c126417f82fe061c2da4adf81d233fa441c56517f1214e03f80810c911b6e2c9857100661d64503875d14061ddc3ea8677049a1aec3368ba91761169e2c98759140e1d7450180a90eee2b8c580824d196111e65c2810d821a325221fc39b07a510b64c28b971319023e56f808e827f172409f436f8b8e155401c843f06531ecc2f9428f9236214c48b427387462ef211dcd0b12c5079e04a80930ca90316062808c822b2f8c708410b88363942021c1150085019e033849b11bd019e03388e711d2236c19f88bd10ce0cb41d88b2b11ca1634276810b11e615940f3876315fd079e51b87530cda15341bd815706e9042e43383b1065a236c19f88bd0216079c19182350b8e34f20f3c32d10ce236c19f88bd0762042c59588e500ce239c4768329047609cc0f3828e8477219c1d8806711b60cfc45e832d047634f2194c2af04e20a3e19488ef01e623d431e8b12847723b44738b2b11ca08ec19480f3021e23d42d385fb0032238426f842d162618ec31e84d108f223ba033c8db067e22f4433832d0936237c1d880670217042c192406790ce236c24d88df07620cb4033836f19560dc40b181690fbe0a3c58a8b250f3e1b6c163826b00321ecc69e88830cbd2c964768c7f0bf6178c470840906462c94046428f87620a3c56e8a6b11d61b6c2fa88ec8db71e7c191823504ed0dbe03388e911ea219c46d849b11be0ec4196833f117a2cac472859306660dec1c98c8311e62f5436d836f0cd61f3c3ec8a030ef62a6c2dc863b09a60f2c5358be887970f2c32f436f86de11d423988ef011a188c2e188ea86df18842aa855b007216b426184cf06de12ac30f84150dfb23bc31188ea8db7236c19f833311d223d4433849b11be0ec419688bd165623941bd88f317aa320c241839100ce164c3fe888110861b6c3f187e10d1a28dc3358b4b0c421bf434d86850db2073c0cf81a30a462a640ec8d3d08e6357c2058d9b0b59))) (q (q (ReplayFast.packedGroup 6 0x13642568d3c804300e463f804d0bea1d846c68db50d3a16c44c88b170fc61a2c0b687e1146e0b2428d86210cda157c2b285670042197c0f38c45033219542648554833338846d98af880431d9402685f51322189c37e88a51b1a1d842d88b170fc228dc33685770cfe1a6c2b28567007231fc6da869d0fc61a2c0b687e70ef61c5c346886509a6137c27085b9039219640108d3d1a8e03cc64185230a4e1c9c3308a9908522f2c722416d8fa204ec68341658b1a15943df87bd0f8e28dc02f877b0cda0a243a984ed0a4605fc2da8d930eaa15340d180b90d360d84659414d8ada2d22026cbc10073383c6c680390ec218ec0a68095046e1fc40b28665009a05b419c8d7100d234420b2c19f0dfa1efc3de8199146e280c2b389bb0ce619d43938597073e0ea42288d5f16963532026c0390ec2053411b87f10c02199468381a5065a05b419c8d7b0c2a05942f88402807336343b0814d046e18840ef8567044a157c2b8895d04721c9c0268d7b0b4a26e46b8831f19e600e211cc093076a05a422885591a9a308c1328d7a844b077c2b3814d044a19943df87bd146e280c33682ad06f60ed40b48372844b053404a82370fe218840b683390592344432f80690932138c251803883bf053404a82370fe218842b281990cca05b419c8333059234446a6865f00d2134c2718d71115e12840ef86010eee35ec41088a518da02cc4ae41998b1e15943de87c70d16280c3bd8ae316f60c820a6c2370c421ecc6c682250ace15943b082b90e4e053400c82391af609940ef8d4d1ae2137c639865f03320f3c3478a7a8473053400c87b31b1a1d841128567046e1fc421e85f30b9208e40cc84d3098622bc5f887791a221a2c726414d8f6618846c6876105721c9c11285670b1e159411b87f10582197c26988af0ef21a2c332832d02da0ce4199822f1a2235345f28d3b1ae205344ae42b9846e1fc46c682250ace1ecc2c7881b0fce1dec3b78d8d0c4205b4164865f09a622ba112c6210f6608dc3f882250e4e01346bd85c7078635c418f82c919e6197c1b787e30d16180433287d106720ae421e861486df1d846b8831f046e1fc439383a30cee162c15683391a222fc421e86ef0032138c297822f09460dba156c2370fe21c9c16983a31b1a179433287bf0f7a28dc4df8c0b05590f0e11b8621044a1c9c0268d7b0fe21d841d18d8d0f66179421b85f30b92084c1e1816d0472217c14d87090e1628dc3f182ac87871ecc1648e090577197c26f8018809b1d846c687f10b621fac132804d0ede35346b8816d0672011468842258c421ecc11b87f105760ecc00c84ad044a35ec4ef83c31ae108963d987d3184610f42ae85f30b9212fc1128238857718843d987d306e6320c1e584e10932128c2ad42658fe20ccc3b08d8d0dfa16c434e82bb0cca1efc3de87c70d1628dc50189bf00be327c3bd8ae3049a09945768d5f16ba12ec4c8884d0c561e5a4efc7610b6236340ef804d0aee0c823e9c5c70b9203c2228c16913790c8637e8b4308a10ab652586770dfa16646af8059158e0c841564727926e0c863118932855b21b43d542378c4208dc22282ad06421ea40b687610e4e383a3d4c2c90b3e171c4ef47279b1635ea37ec6290c4a2642262c4cb098a15522cfc2310be50c862e48a25064111461268d5e864308dc65686fd0c0e383a156c2371c1e1ecc1568d7b023632b418fc6070df90ab63b0851b0f6618ec11b8e0f0c02167a11bc6211ae20ab42288d7b046e0c7c32884df0cbe383c0b68d8d0cca1ef4501876114c20e7c1e78324863f35c418f834f046e34f4192431f9ae211446bd82ad02da1bf46888d8d1c1e19943de87c70d16280c3bd87610b62180c5374237846e106c22882ad02da383c0798d7b0ec216c458142378b9208dc2e38042846f172415687b30be6171c5f48237063e0c840618e35051a35343d48e0e88a31724512862108a20ab421b8b8900aa34440b689f50a6a25742c58d8d1c1e15c433287bf0f8e281c3bd8a290b66353426980d318e1114621b87d30f6617cc52d83c389be0f0c32f42ad8c420d340e0c23118e62c1c51881c100321ecc1568def1c12114432f459f888a167c332816d04621c9c4f5c3b916c11c9e0b6832d00ae286a2cfc7bd1406332c33941a58cca0cb40d24199859230c20c8c09119fa06642c4402195f20d3416486211c1e197c39381911846284c29a80570982110412b84e31aea008463041919b1a3444269876115f20d346bd8d170b6235c427084df1a7a00640cf859f0cf6353464486b115fe064403a459f8ec21ef43e3868b14061dec571824d0b6629bc24a86231abe167c4cc47278c420b2457c865f1c1e0d343938d171ae22fb45f284df045234f400c804513d5345e6bd8d8d0ec2013454d860119a51c9e5318727184716942d180188e4f36343108b4f16a214d429d865f1c1e25742608c1f0e4e35347078381059a18842b88c2313b229243498c7f0fe2344427284e70fb235ec2b3877b0592044c57c8bf50cbe134c2d9858b142635c470b8e1a97eb195426685a30a692f064c7862313312af66998abd0fd52b9e2b480b28c27184c2a54a6f9322189431388a510422b8c032869b0e9e29bc26c84b30ec129be4528865132216e40e587610fde2a6a512c5c70231283616a8754880707f43e642bf86a2) (ReplayFast.packedGroup 6 0x21840fd89ff152a392200bca370702005c04480b713fe218411240b7946e0e04336815309f2002411f8897092a0614143802b0a521c5c52982cd119625d419f8b3f177619ec342869f016e1ef436886e9152a175a044c01700120b2451b83810cda157c44b8621030a07b450385470472173c2f183ef01120d842df8465081a10542de80570b86094412b868f19860f1c11e8161055e33c21b0c009047e28dc44b83810cda12540c28287005614a438b8a53059a255c463836116960cfc5dd867b1c8e1a143de86e90da2175e50181fb168238fa11cc547002e28dc1c0866d112e061450380390c2208e466485d706c202262b8808911990d865298381118e0cfc5dd80b6847328dc44b80390c22151c00b83810cda12540c28287005614a438b8a53059a13e41b08d1905e60dfc34286a30d721be43aa8239016a02da1b0c4f9146e225c1c0866d0abe00e42e58611002e00242a382c9092a0614143802b03da14a4166834d049e08a405680b7107e23344678b4b03e61a7c340875509de232408c8360816f28dc44b83810cda12540c28287005614a438b8a53059a0cfc59f86850d4615f43d286d10df219ec0f98d270f7a05745018b40802f28dc44b83810cda12540c282870c4200ac0f685290e2e0b3446a885b1312151c18c8b4b12be1a8c37c8ae511e20b243aa80b712460d3412b824f00ae08a423289931c1e07cc54a85cb1a4e02b400b40b7830a00ac51b8897070219b424a82870a521a14368871705ba0d6c58280bd02ba02dc4e2861487870d341e14225830a28dc44b8287070219b424a802b0a52195411241dd8666246a0c2c2cd030a1d52021c043003106160ee8a53059a0e0417b8a370cda061444b8ae90a521c5c27d80b50dfa189c1418bcd06d606ac2a4815d0d9e1adc06c833f16d91bf605a84fb030a157c24a80c700520cb434286b901b2048c19f83310676257c49188f10592145c289840d082a104c02b8257040e07fc03a885b0a86058408c80c483bb294c166838105ee28dc3368185112e12540148ae90a521c5c01c861110f613ec05a86fd01b20cfc198833b10e226a44c9892311e22fcc2e286a313361be400b83691a1e349c584800d03ba1c9c2a3885a8e4f191434d857d0dc2226c21487e30f1a17aa00bc6850da2157c0ab854902ba25f40cf85cb0ab227942e685ad002e046457c46fd946e0e043368897092a14a438b82cd0d661ae4365868517e60a0c5e6899706d60e9c2a4815c8cab28dc1c086550cd91b1e5cd8d648cab1c5c16686550ea91a66438882d13691a3e164834d04ad19562a4855103b6343a31bc5bf12f518561988dcd103514a629488b08b631804448452980ba016403c807b00b601dc2948df7146e225c01c807b00f201dc02e805900b617142b6c5f516bd14a62b6889500f601e403b805d00b2016c5298a3707020b341ad85b1113a225c33686210abe14a428b84130c2a2242294c0c705ee07b42f185bf0a5118562de85f18bf62d7a2d8ca37070227fc450456d946e1a4c2b888a08acf22942de88a88a3b16f443443db87b61d52059c963135615a445c8835016514362e5808c8a1317f472744cf81e20dda262c50d0a12099225fc2e50e75070e10a831a823b26e44fa81c302390c7e29b8c6d0e32145440b8055011a01d4217831e88b3323c6d444518b8203721e7c2d90f610f0e118824e86df037c28a4361869a2be41928c231a7a131429a432188221182077caa707de16cc07780ae863f128c22c40fb81f603dc4da4311811a0c0215cc5c90b8e023471a42ad8bea17144cf42658606082c5218300847303640058dce846f15946ad415f8bc6170c2e08a6b0c6e0e4c0af8d5481db1fcc076883a844b15b434f41e79196034c4aa41df8c0223ea0ebc7d50fc62d0c5ae41a58aca13b4617416d9af2293209dc42f166103462528c36809b0d2c5fe40399c1e00860268e171b1a013401c84450ec200842fa899110ca22946da80d10f7e1f143de87c70f361e3c501877b11362c5c60e858f0b3204ec688816d054a0a84526851d0c3905b637e8d5f15de15dc603413b9b1a1d8402685f5132203443de8a03162e166444d89bf0f7e28dc01c8c7f004235ec37e813b033235346838dfd0fe22d2c6058d5881a300e402685f518fe03440b686648347037c0a8412d885e101c5db40d1807231fc0108d7b009a0d3433281991c4635340688d3d1aea325c6f540d19a9a344402685f51322189c452803918fe0b242fe80211af61d842228d8d0eca1bf43108095012e12b426f865f099e132462c895d1992068c0d281cd01a2075c3ae86c70fea1cec283856716f21a645fa80f30259075e02687d50fc637a460e837b073e1ac20d2c04d0bea33244ae89910c4e22944328761088a36343b286fd1c8e1a6c39781d70256072c57781df0faa1f8c0d241df8eba1cec2838b790801075e22286fd0eca01342fa89910c4e229433f874b09b21a6c66480391b6a21943b08d8d14be16ec2cc87770eea2bbc51b8a03034b37a45b98c78834707243d7819503ae155c0b985670cfe310c61f41998a76014c7108abb03a62d3c42b801882ff0c443aa40218ec216c46c68445009a00e43b286fd18fe17d41648991114a36d43138b170d3a1f8c3f3832d0d161dec0b6802106f6199c0bf85a90b6a19fc0e4874b07a6)) (q (ReplayFast.packedGroup 6 0x27c09f85c711d904fe2fa88ea813f00f41aa804d85fe0c041018450807f115c0a3845a807b011446e803b071e237c169803d19120114479838f11be0e6c1bd88dd007e1f3c5018a6b09c20f2c47a863b137500fe471866d0ae223a201ec04511e632241bd8355007a23bc63f864b09c218c41e5403d91d62a543ea8c7f0dc62ca45c28be91c6900ee29e80e919aa35f4644402190e2122c010813f0076212c19b83391086011441f403b813e04fc010832d091621c401e8869007620fc1a08843094e070201dc13f013e122c43a803b007e330456f804d10b20dec149836d10ba13b42928861146a1d8a09fc021065a122c438803d10d2211c19e8333067e210c425883f00a616f4118813e80430d2411e887510e200f443485c500410d2604f803d10d2122c1a488591372162c11e8865086e21c443a8861177e1ef450187bf146e2c8c42e8c2310f219cc31d8e090a110d264308bbf06921ef21b7c5bd07850d2602f836e850f0d346538a30813f21c404f883f050e210c01e8869047a21941a4867b0cca1804423833910a2212c1e3c23118e61f2a1a4c03d10d208f4430886510aa1efc51b85c510da31a443a409f813e215401e88690f7a017c5d68479078d027e438809f10a218041a4409f807a21a4143884310e2014c33280450592211c513809e850f00f443488710c060a1a284c6031085122e01e8869078f21c44288601050d0dbe01d803f0a4e164c43c4349847a2192143c5bd10c908f601e851c83bb0d444f6417d86a62804051c35304120b2412b85c3191218d42f185c10606104406e8056807b00f442388710bf617f42fa885110862194104835314022d6c644403d807a21e204fc333109500f643880a310b200f419f8333067a20fc42588430bf60664428403d90e200f401f85f510ca2efc04f87c4826700142b28b230cda152c2a68289091605e43d240a390e2218443c803f0076164c29385f510ca00f43b3809f8f1e29342df886c813b170c2e0836e80f70b546ef407980be2ddc5018e4b0ced01de1a48c9b17d20c0202ecc5f1205016e4dd828f0ce5016634983810faa11544e44027800a009c4f88050800b22c4450805b00ba01dc03c807b00b2028c6fb85f5115218044488005013a027c0be8899086e19941e387c70b16293c29685350a7608f2051c8a100f601e403b805d013e0164051805b117222d4143817d112a226409988910a6e16fc20985bd1766145441485c30b822d7c2af8d1d0c7a28ac52f413383ba084c0998889000a01ec03c807700ba027c02c80a300b619941e387bd0f8e162c2c789bf0ef622742dd855f13b622342ac87d30be112c629b8413102d0a1e0028571050e19921b0c5c906dd07760ee889106c207742d842259942145a0eec8b5000a19941128881092a21f4002809d013e1f1c527877b1aee0894440849510fa027c05188a10b7216ec0ee858b0ae222645ec8894892b0b241ac8be483bb04cc4448005013a027c0ee413382662264450817d82fa0f1e0028b3c82670894440834d02662214002809d013e22d41e38665111a1f1c5318aad149e08f21e3c0050a5228421e1c34d06ff171c108436b899634f2099c22511020dac099417d8b2622e2099c87d044a2204002809d013e04cc4528d01018e2942099c87d000a027404f817d01e62954099417d844a220403d807900ee017402c805b193615b2002c8b506fe22141998889067e21f4450832d117200142c9817d113222545568571111a0e041e1400591420dfc44288b9013e028c2dc833311120cfc43e832d044a220403d807900ee017402c805b0ef21ddc3ba868d000a280c44686770ce601b455683ad16be226439286c30bce2ee20bec58b0b2605f21e1c09f01462854336437f844a2204164832d06fe21f419c8889078622a411887cb144231cc02b43c3844a22041bf887d0672222445a88a100f601e403b805d00b2016c1e18571112a32bc2fa8df68787228419682251102364c3bb8a370bea19b4452837b14010dfe112888106d70114448860106c317ec2b342ad8ca21f2a112c07700f2016c03d805900ba08945af85fd11610a1e3e3877b1b2508f60798e248473101c28742259162016c02e807700f201ec02c85bd0c0637da0eec0fd026506162fa899e82bb267c2fa8996816f17f44cf4089896216d203fc2ad135101f61a98a7a800f294c00b89a9000e23d46d58509132d001e03f823f002e061401585290e2e28dc1c082cd131a27fc44b866d050e125434286d10eaa01f4003800b03b634a203fc017146e2b1c4c6407d946e0e0433681850e2e359453c81db0a92001a00bc005030a1c5c51b83810cda01f400b8d6503b62b9451b8897070219b424a8185050e00ac294869f10e20b3432a80070ea9005e0c2802b146e225c1c0866d092a0a1c2948017000a01f434287110d72048c52982cd07462b941a182f30eaa13ec6ce407d8aee2622002c017030a07b45298a3707020b7433680050aee0dfc5728067059207745f683c31c4d001651b8897070219b424a8185050e00ac2948717059a1a1434f86a30da21ba437c8009047e1d540028225000e002c0ed836706d60e9c0ae4007830a28dc44b8287070219b424a852900561a8c37c869f0dd21a143688717059a07ec54a8d27017a057403f81ab0d8d0016002807d000e) (ReplayFast.packedGroup 6 0xe660c383988d3f17d43e8469b95121a4a34cc9a112120ccc4904693807219a2343c9a7152a264a342c5c30b7e038a267c5c10b86133a340c6270c4a0712197c86711e20cbc491420384062fba33fc77b01dd088619882cb0fc61f843f3870b146e1dec07c82370cda12f41d48b450442182a11ec779047919f617f82aa8cf30b1c0e24005800a1a6232ac0050f49185600289e281f7001457340218042001407d41d7804200140eb41358042001409a45a78042169a2f8c0050db509b6010826c82f70014010817a853f001414f41f5800a00840fa416b804200140b545d78042001460145b1800a391a2cac00515d515f60108a988adb008456a4567804232fa2a9c005004222ca1c5c005071515460108aa08a93001401087aa8a67008400287ee8a57001455a4529800a31e2292c00518e91476010800518711426010855089ab00145d844bd8042135220ec021000a1072245c005172112060028be088bb00845ca445980422d92228c00516d11046002802116fd1026010800517950fb6010800515250f46002802116110e66002857c86db0084002879686d30084558434980422f2219bc021000a29f2007c021001d0c1e010867c85ff008434042c7804219e2161c021000a26ca155c021000a1aaa149c00500422bba145c021000a1a1a138c021000a1a82042c021000a0212137c0050d0909a600286a280cb00140324219800a1a7a100c0050cfd0716002869a8387001410c4177800a00845ae4147800a26da0a1c68d1b2217dc467413d8a22154c5d441399c1a2d6209bc32719620c8a072cd1f1271035e68a899e813f26a449c8a23124500f649a85f5126500ee2e385c9022d007600e8c89008a00ec660809f073600f420885830a76138453585bf08ae12ac2e08433090100f623c8c7e803b0d5417f801d00e601141aa81e5041e170401e406f83a604440a7401d813e00ec29d80e5026e00740e985ab01ae215a00ec0e5007614ec298813701ca00ec04f8cc10b0614ec0228355022216ac42b84c30272115c183801d00ea050c0ce85c30812030a00ec355060e027c0378291051600741e98377077904de072803b0a7614b2072c03b013e14ec0228355086e10bc21980e5027a075403a852f026e36a41008306827b0d5409e40e586aa16ac29581d3038a053c1e980e5058d050e419820e813f0d5404f8143191200ec29d81c304d209bc0bb82710032051c6608293191601d2149c06f184e229c1f6855a84e314ec2d1852c84df01142e185c918fd09a608885a50a65070e01d853b008a0d5421b842f027b04f40bb4143813e050a0bbc0dd1b52053a0a1c03b08f2138401d853b008a0d540a1814f02ee115c217845918fd05de022841118fd050e63f807300e229ac208807b0bc502ce002802105a626ec40d83a3162200d425e82c2813f00ec022809f086e10bc05980dd027b170c63f40b386aa1d6a04fc09f0a7602cc270845f01af04f429840b383aa14ec66083551912162403a80b3060e0804298813d182236a4422845c816714ec09b8530813f074c05980d71846006426f809e81af0e3c1aa83b305620dc4134827104de301418080f109c2050c55940b3871e10bc219801907660ac41b8826f01e1027e29d8533027a117a045cbe711d101ee0f280dd0b82083a01ec0dd060100ee01d803d06da0e6466a403d800a008401d809f007a01141aa8123088a02cc33287bf0f7a1f1c5038a03137e1dec04581771a6a2a7c580807b181631dc4ab89610b261a742bb85750c821fbc5588d8280f72a7c69a805f1406198405480d712ae01ec4c540d78cc2164c53083130a4501ee002802105ae0b543308b0102460b7452085710af601ec1d4831315de26cc29286b301ae09b203dc00500420b5c330812305ba19d432187ef085a1acc2de80d700f6140a0bbc6650f8e1dec3de87bf146e1a2c0bb81c305a60a4c1bd838f0cda24ea045c6650f8e1dec3df8a370d161ef4045837b19120e3c23a82ab02ee19b40e182d312750aae33287bf0e2e157c69882d307461dbc1b4858b02ae155a045c6650f8e1dec3de8a030d16022c4a9895702ee164c3f586771a620e7c2e68b1506e5022e1558293117634d433287bd1626280c58087bf140e2904272805f0a0631dc1698d31011616fc03d408b849a162c2e6808a80f7001401082d705aa1aac4d9807b04da0fd46fd42ab8cca1f1c3bd868b0f7a157c0bb82938cca1efc50389d50387008400286650f7a26fc50187bf146e281c01a8c0b0386259c4c5881d1626321c336866916de331a0e1c005004219943de8a03137e302c01a87c70ef61efc5bd86ab13661afc63b881511ca1d542758b95020a070a0bbca0312a6255c4b08c9f0b2608f2059c123088a00144b98963131a20d45f189ab0cca28643df87bd0f8e281c51b805f0ef619b45978b6f0b2a0a24249867f13c61d2c044403b813e00f4091803b02ee26040598a1082ef048c010844f10c6054c33287bf0f7a1f1c345875314061dec33b824d07560a4c4bf897112c2262c5cf80a915020f440bb8ab08527001411e895712ea2074573423d804209345718d36827f0014520813e828f0ecc1b882ab07a504fe60b8c78813f011404f88dc807b00f419b809f8c0617f45c1891c807b00f404f85c9008a31f4475403d807a0d5418080dd008a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c0f54865946e1a4a431c4a108a6138a08fc34f023d218606d80c48f5b0a2c3d646378bea17ec482863711f521762e380dc90b71f8c0eb8a9a83c7078c7194145828a2e921a8c35104c520e641c896686eb324c3f042af855e32dc1ba485593c21762429c5c5007120fe06c82f688cf11a42338678906f0ad41b848198402310a3f6c76b16691c9e65085df1a711a5629b81ee8c6f14f40f74225882a089221ac5c30b7a1a8c6b6834b0869054e00786de828f387c1ff410985a20bfa051c98112fe054c480897d014604244bc86650f7e001c49787bd137e280c0a38847123201b43f6414792ea25fc4be80a3021225e433287bf146e054c4808147169620644bd8041142e01943a78201000e24bc3e3877b0f7a280c1e380810b322d0c0d389190b7201b442a84d8878f0bbc2cb82c2862b1664429867285df1efc3de8a37140605dc33941958c2a16e20a3c2ef021325fc0a98901021224bc00387bf106d04264be83c7021225540a388370f7a280c4be8195107d06de1528134832b260420985bf0e3225ec4318b16828f20dc4c089750abe051c2cb859912fa054c48088190f7e1ef451b8a03169619a42fa8977032a246442882930d0218da0cac10912aa25f42af81470f7e28dc336837b10c6162c1d88b510bfa239c6a383fb036e06520a3c98106b6054c4808975028e20dc3de8a030cee079e12687f2828f26044ba814716861f8c3458836828f028c4ba897d103219943df87bd0f8e1a2c51b8a030ef62b8c334866d113609342d98387062a0b0a097c1470afa1a545b8410992fa25d40a98901014619943df8571146e1794334866d070e04bc0f381091231079e4be80a30cca17940a98901025e079a0a9c1530e4d21461d480a4841f0e3c182830106a6083a0a9c15310a121663138383163d054e4be87270fda1844393897f12fa028c33287bf146e0d4c2de89770d262a540a9885786f6023a42ac60711cd1fb647386030fd91c9e4be89790bea17f43938976908b0d1c19142a985522112428c5c512f5212e08d8534847308e436348478596302a422c2a10c31210e5e88458906f028c41b43b387662b0a406c62904011f4e0608caa8e4f05f447343c78bea25da090ca3f0d8d028e4be80a311ce048430189768243028c473872712f9028e090832d12fa0f1c4bb82090146246419c87d31195028e09083c712ee08240518d2a878f04844be86010bea250c4bc880d078e2462406c97d06720114465444f8e9e02220d1c7af1a8d04864be8901067a0ccc19f88e71196113c48c880d021f14f409081a303a6043a406c97d1286210c4068978908725f441fc5fb1285203630087ed8b7a25da227c97d067e232c1998919067a239c227897d057e25e42fd81991285113e227895502a625943f687d50cda0bac16f880d15451fb63ae86e305c22a8a393c5fd0e4d15ae0c1838a8833001c5084315891e0802177c5c512f1042627c82e305de2ce43df8007125e28dc1ce8a53140e13e440c8669021214042838c0909d2124c57b821911961cbc3f6840083cf24643df8007125e294c50384f9062a199c0848af703ce1cec17a41098f7e281c3de896502122a8c17287b0862b1efc51b84f9167219b2097c9790f7e294c51b82cb169a15ac10f8213103225f44c085fd11ce1ef450189bf19fe0b2c3df8a37073a1f1c52784f90bf617a44a186750f62125418a852508b2079c465812f113610622b5c81912fa26043de8a03137e0b2c6058cff0f7e28dc1ce8a07100615ac44d89748ad713e414982c304e207142b586c1190e19a45be849315b6041241bc66512f920ce21b85349053162c4318c6f13f91fce3e3877b0f562dec09a423d8d161eac11e41658f7e28dc0b28b228e0717d448e40f785a203dc06487028fe3247c0be869e86931de43ea87e315c616cc334866d0692123c29447ef934e249472688d6852314f4148456b8fde15ac2b4881104011fbe40c89550af208023f6c79b14a625544be80d30c0225dc19f866109d213ac5c98b3f05ea0e1c3f78a070fd91fbe0f6881907de0fdc2f1821900ca188431782ff0e8a25ec0ed86190c3612dc61047ed92aa034c0a985068fa71a8c18146cf85962f1a267c5c30fbe083426786ce8f571f1c3bd87bd14062fe232ec65d07a51db63b687530eba1a2c3bb89fa8f4b226c32089988f2f081c23240418aea01023b3c24d02691b362e485c701ba38d200fc01f1b511416366815a805300b401485048ecb16fc62b47618b1e280c3948677049a226c2a681ab02691d6e2e286928e970e141e8467f8b1e29a440d44618fc619fc3f3445f89660a4c6c044359a0220da157c2af1c790d4637b82c282a3037c6d481508243039c09042918826027212ac4e108c104861ac812084a710d426f845e8347014c1a881a3003208b41298075081e1184251850e821f043c4d641a380a60d443a58075155e101c12982291ada068a129c253052209523a5c40f09b6118233fc75d0d1a19fa393c5bd12f11c963ef8c3a8e2f025c04985ac82b31d4c3b1406182b2018412347118b16155c43146fd89963192374c119106d1b6e2bb85b48d6f1adc23646d183561532367c0730fd91b1e04685128d8733ac28b46b78e820b0a350c4150d410f9e1f38cda8d57039c0ce46a38b82170c06e46a18c6a178a0fec1fd00f9) (q (ReplayFast.packedGroup 6 0x4444e899301c205640bcc93901ca0b341a7890b17fa03a43614159935200440708123131234ec48582cb059e0b4449181a115ee0ec443687e30fc21a3451b89a712de22744c98989134220b45a582910d02253420f82c68023038444e899302b215fc0088d3b12161d9c1658922802324e40728011059a242a0acc0e1113a264c0ac816b927203941668435121505662af80e10cc222744c989a1105a34ec48582cb059e0b444918af712de33344d38627029b0a440a6894d0d02119c163854b02b2107a070c89d13261884070892301ca0b2c485838f02d605e42af81cd0c26188444e899301c2039449182cb121605ac0bc81cd0336151c310889d1326038407289230596242c0b58179039a157c1c780730b86110c6aa41cd8afe160403a820b1a9609ac3e18cfa82f322744c980e101ca248c165890b071e0b5c16a88d51312268441689a702f226a422d81cd0aee1a0416383d5125e0dcc0518559098e0eca22dc58b07af15642e0892e839b2684312889d05960b4c4c98989105a16f44cd8bb5162e2b443f385290ef6073436d4179934222744c980e112460b2c4d389890aca1894169882d1352163c2de83d7176a2b440bc852882d7257c4c480e112460b2c48580e508b6269c2b8889d13261f04478838f02d6156c18286139172110e0ab83d7931216f44d48bb511cd05ae4af89890596242c4d3857113421894313889d05ae0b5416988d5132620b44d485bd13362ed410d844302d6162c2cc8597183a15641d483d68ab7257c4c489a70ae2198441680c70a021d744d484c58b1e0d2222dc0e1124622744c980e50596242c3e088f1071e269c2af895f113a0b2c48582d705aa0b4c46a89931312268441686270c4a156c4d485bd13362ed410d84430b32165c0b58c1d073e0ea41b983d7800a03041ea80a701e105ae33087e30fc21d743c68a370a0213fc526866d07ae05aa221c625162e2b443f385290ef6376a070c661113a264c4d08621134e184c1a380e10abe0e5c4af88b70b7a26a44cd817d0d1225543f08ccd162d0e5e1a38caf109e13141f384a30b7a170c4aa8265995e01541a385c1194230a413283cb0a86116c266844281c3269c4808347105a16f44cd817d11e20154112895f116e255448c83e7191205cc1cb8c2913aa1a0449c80e10eb20b641ea856692ab16f4374c5c10dd124662a085ff129a0c862708320844b0d1c1124901868e26242b8895f044b213c11283e68c27269c44e89931312268448582cd12720ec44d489010c2615942b8895f1286028c1bc85590b7a118c12c858b13362ed46b78b168c27240448582cd127226a41d889a706122354330889d132626244d0861312322a144af8943195615641bd85bd0b162ed4568494397b6145c206892f8b8603c248cc2cd127226244168759140e1d7450187990eee1f54043866d02ee0dec33983710b16096430e84630aa9240648582cd127226a41d889a711aa198444e89931312268441686210abe24044af8bd50eb2281c3ae8a030eee1f545bd80870cda0e741bd868119560dc4149818f053616240f184a50bc524062af890b059a24e418488d51312184c3b3c3b10afe16046418d6100ea24041b8461393520b4416782cd134e189c330882d0b1e0534233854b0ea61ddc3f0808716f61d9c33b414d934e19840a683890f9e1e543948612920309ac46548e78cc2163c5b186729197170407848bb8b162a2a45cc3770562078a45aca4b0585024e04981e3159922ce4c4858f09ce2c3a458c5330ce9087612e81f3043a1ab2454c5a50b460062452c261043e1a92450c0f302262e644b7489d8b9e383a44cc5551a12028a44ac5f7133521b64c489a112de37444cd85c90b8e03c438bc28d0e2e1562065c0cb00590d2e2e485c7069635b451886cc82cb1efc0b28625192521a616e833f10f6001c46b440589ce2e9c403403f880a138401f46cd8b7a1b322d5c22f065105ee169817a80070b3c00145878b262bea24ec4e709390d862e38360886b170421a45478a8e161a2c1c5470b5505be2a3816e8ab7151c2c141718a8e05c2051c55b014515562aa80a28ab3156405148479a26028a078c0f1014505860b080a288ef11dc051457f8afe028a2c0c5810145058e0b180a282d305a4051447388e6028a2d2c5a5014511ee23d80a28b47168c051446f88de028a23ec47d014511d623a80a282f719840bd429f8aea21a2001c003053d1f46199884682bf16fc0af4553986a154a3a5c3830e95016616680588baf1f444c9448d9a8a269a0fac86d105900862468b2c80030004010402b805607d2016c02d0bad22462de8e34872b01cc1ca456d805a15b21dbc3b7189504ee29b813a911b0d1c6ba42b98b7a0ae2444c353197522162b089ce9103389c4c4487d9c7225ba43dcda5127121e66b4894c90eb341c4c948719ace257a41ecce91351167e63d89a68abb20f44d4406780ce23c2108c7b30421155e2ab80a287d7157405142118b3e16f41f58210888314d42608a1308810b06160865e90c324946a486688fe336a4430469f8d3e19943f8833911a1005e40d80170fc10946128835900ad006e57c83b7003521b641085f5104921ae4868565120521a63148c93166e1ddc24285b28ea321ac27680b916ce1d1c3a8854c882f023436384170a29219e300891283d7) (ReplayFast.packedGroup 6 0xa4447b832d0206188443087d50d1a29ac0ea892510e2065c1c986a9164e244429d80f319ba21f4147852282070a446e98283092a014c164825703c2246c32f84d309be1384492884100d201d415a81d507a6065c1c986a9122214ec147810284a30cbc4918af305060cb402982c910ea09442ed4283892a0b2415b82c50ca201a2128c0531c26137c034891f0bea248a121c2c9012e137c22682c4816f02dc47a424185ba0cf4033421786f61f72101c3b306e507a617f874c83c71e7c6f5832483b703c42ac40a1879e159a027c29b04c5012e1d4829280570cc446a401187d2012a006c9a9113a066c006400f859209443e6400d913a264c008800d001e00ac4d0895f133600fc02787c1121608fc5da8989134e028449181cd8762085a050c82d01421f8460e889b16860ea4145829305861d14340839d071203543ea87d708aa2de437182b305ee11740ed8a8c814315c43128627105a281c51b8755073a1a042d8820108b21d5c0508c1d11362d0c1d482c28143087c41687e30fce1e343bd8a4d0c1e112422385070b6616ec06985990c29013e49c889d13260044006800f005626845da895f1312269c2b8817d1216341452483810fae13ac2748ad10f6a0acc2cc8597009b0e9414580050e8a371a015c9a1133622cc4af400f839a24e447889a113362ed4006895f002222744c9898900560c241d8803f0a362bdc46a804d09ce13a40078b170fc61f843c6879b03c629342ff80a10106013c72041e39326084c6a8832a814326844cd8b170fce1dec3f0879b0fc61e345da882d149a028425785b30ae2269a050c42b0e6a1ce43a0828b151a021c1418450801f257c27484eb061224e44c4882d0b32165c0e1800f026a0aac60e87370fc61e3452685ff0971003e4af84eb105a26242cb84e90b32070c01f83b1001e013e12c82a106e2269c1bd85710f69003e2c584e709d213ac416804f149a1e2c3cd861d151a118c3a283eb001e0764465404f8b16106c652404d961e1b8c2c5858f0b32165c3ce87e3183a04d415085ff0c3a118c4e385550abe370201fc96f199a34fa015c89d1326073449c899b11e217fc4a6804d1246004401f83a907560e7c10d800d12be26844c4882d03c6242c4d385710056013c06a838907e5013e31286270d0216c413482930d2e1bec2cb889b009e028458787e307da1bc4121402b81a618942b883f316d60e2427584e90d0200ac1498abf1466226a0f1c939134200344af8011113a264c416862105ba0e3c0f48203014e0c141058c1906e6078c57e89a705821894270807502e6058c294840484070d5406089bc83d324e41c7800d113a264c53d83010d460532026c92311e20cb419a832f11aa0e3c026403f91e2266c491821b176a268460e860b0fc60cb419a832f0f1a23541c78a4d0406309418085ff0836037401f894c839b23c44d0899b176a00344af8011131220b40e689230746086c4d38571140a1ed44dd860b070a1fa41208681114a11620e6c99b001a257c44e89931342126c1a385c303d22554079896f199a2e02006c011113a264c4d08621001a24e42de8bb51336269c0e6817d1216001c3f08b17183a26ec666839f1246085e6a88a3a839b23c424d81cd12460e8c10d860b0bfe0cd44a6829111a9073621a8397044901ae4cd8dd10fc217fc00388f102fa242a006c89d132616f44d3889d132600444c489a10c42266c5da806b001a25bc6668dd10fc61c2c10b8d3b0f82073446a88f104ba0894491425d843636c210bcdd10fc228dc3f1878d0d1a18943138993105a242c5a58bdf161e1a042d8857d0eae085c478860f084a29342938213043e03cc6cf8922842f13c46e887e70ef61f8c3c687e1105a17fc0158217129a1abc526829104ba10a42a888d4801b266c4d386210a36003447885ff129a0a4420984650a6e1a5402a8aaf0b8632840b6c3b30e4900364cd835b09f220b40be890b0b8200342e180ad01e209ac3f187e102da1b8a135c673183a162c1cf855906e615fc641416d8c4a189c51b879b16961a0413786f509ee0f841ef816c801b242c312862709f220b4310878b146e1d545a5826b0d02002c00686e084d71e3c3f286730b32226c60e878b0f360d6c13580e107c21872135c35b105a1e2c3c78a370f361f943398c1d1136162c2cc80e10c3a2a3423187450aaa01940e68b4b12150386150835080d7266c4d38993131218842b28b190fc228dc3368755168e0dec27684f512de01ac47880e1044317fc4a640e18826119429b80e1099e143a035c99b16321f8451b8993105a05f44858b4b0d0216c4163875703b21704110826b088a01aa135c23f0c1d08862b2858f133620b408c8d1d1b52248c34a88d504422532035c94d0aca163c4cd882d00d60fec29c8923044223520cdc5bd132505e610487270bc505ae49c80e5059a32bc485415981e203120a6c0c11171038629b84130e32170c40b831f00e6151a03dc0f106f1004644e899301c205ac00889230596242c44e899301c22fbc1058355071e0c043e0807a802300444af80e1113a264c4c489a11352269c2b88af712de0d3c0a68dd1179d053633087e30fc21d7451b86890a0219b4172890a80230384330889d132626244d0882d002205640bc8d3b12160b2c16782d112462bdc4b78ccd134e189c2b2814c82b3))) (q (q (ReplayFast.packedGroup 6 0x5242de80730bb5090e197802b017a013c073800d107a007c081893907462624164890b134e0a541c08cb504e62c8431d81570b16197c6798bf10aae128c586404f907a039c081890b176a013c49c829501ce269a027c0e7134e20f40738bb51336003434c801f129a242c0158123020626242fb899306b6146c165882d110609443f187e10dc628dc3cd8a17169601043348a970c3209bc1348243175e1be402788a884a3220c5a1889b0cea2c5c18583a90b160b0c14987410da6090c33487d70566185c51b889b0eee1e2c5268449084216ec633806308d5090e2af83d6803f0cbc16480e7121602f40158103065a01a4141849504a226241628bed0cbe368c11382b50486138441e89a7003e31ac12d8bb5052a0a5e1b88938852b001c62a425b8c3e0dc449c827308fa001c6d487e10efa110200fcdd3052201d40ea801e84a3074c14b423d9b462a3a10ec47b0765075e2b9856f071a09bc38e41cf8a121b8a0dac5c5133505d60b481c681ff130c5f840e7865e03fc05e802b00d2039c43c406980d2025412140ff82060ccc48380ff06f602f4015832f065a0b242fd85f510f221d402982831ba60b1472d865f03aa27da07fc0ff02060ccc01581750b82170c06f8637178905d6081833300560cbc43a86010bea21e448380530a7a094c03440ff90e20cbc0818333121e02f40158123065a0b2407f8903121a15c433687cf0fb2280c3bd8b7b01b6162c02e817511f206d41e98ad7039216ec269865f05061ecc15b41b5865e040c199890f059202f4015839f07660ed43da82430c7621e432f85fb09822fc448341758cda1f3c5018b430fb21dec38a83a305a6291458283670c760a8c32f829309a61b4c2dd8175039d03fe0818333121a21c4081833312060cbc48782c9017a00ac19685710cda1f3c3ec8a030ef6036c02e80e710f211e41628097079a007a073c103066618042fd8bc510e9036e3398aa90b6502f606d832f005602f443a832d05920554300887881b7262407f89a7017a242c43a862101b606b443840db865e00ac41e81b51312269c485832d017a0b240aa86210206075c3188add03aa039c14c821d164219dc1bd83810fc224e4649858101b508762c5858f0b0215541f2851883af0cbc015883d036a262407f89a7065a02f41648155129a242c41688750c42048c0818699009208743bf87870f0a1e0c501877b0fae075c5f98c35169619d41d483ab06d908762ec85f703da266c127810d045608bc21d8c9d01be01ba024c989129a0b2c416832d12de333402441b5931203fc197802b134e0cb405e82c902aa2534081890b059620b443a8621107a06b44af853912de33340da86990093216c37187830d0613bc27885d903da0ba40f9825716420c1c02483a907562d5416141b592de1884196863115ba075414c825106ea29820d6c571152e1f543c1875d0a0e0bb42ec40ff865a0cbc01580bd05920554717894d10ea03fc29c83ef0bee0d844cd4197821a1bbc29740ff907a0cb4197802b017a040c48582c902aa26244a6887507f2269c416896f199a03fc3bc87770eea1a3451b8a03193e2fcc5a58a61049a080418682c30846149a07fcccd065a0cbc01580bd059205544c4894d01fe072422585b881ff00ac05e8875065e242c19682c902aa25344d3898902060b2c41e8ccd032e111c4b783f107f220b431081230cba0e7c5908a61079222ac1c383890fc6094408080ff0432071456e861505fe1a642f6821d0525065e666896f107a0cb4197802b017a040c1648155129a269c310837b0cd62c843ea830d0d1a0636223852682ab014c2ed829504ad00ae0818af30056242a0a0cc330f0228dc3aa8bf30cd630d45a584ef00ca0ba439883ff0bb1036e0b18b8d033a036c23e80a2817b18bc05e81030666050448785bd18ad050605e8af302aa21c40a0829110f105060aa8871020602f41998af3065e0cb4481890f121a29ac07382c90c420a6c44185810a2e144c2f0840d0f9a095c115814102c203120aac155017a040c199890f065a2bcc1cf83a311f205ce53581d5072619720aac103017a0ccc0b9401f8a76014c0da829702aa006400f81971cb505ce4878621121a1cf42b88902817b08f42e78103065e0cb448582cb0662235441e82c914d618d431789a703aa0a6434c817311aa20b4310823f031a0ecc49c80070702225c65a871b0fc22c843ea81ad04b6098412f8a4b08aa0a4c16186b30dca1b8c0fd845d017a20fa0c6c1d5059218841e9837b0726195c3358b2112721f3c2c58ccd0e36280c0c682590cea006460a8bb4852f04440dac53b036906360e98ad702220a5c0c681c68583171c0ed423d8c4229ac31a862f047a26240818333120508f641e8699065e0b2404b8103047a2bcc19985bd058a0ade43c829b8bf6241a11ec32d1216269c19888d503aa08f414c82510b4616f44cd8bb5183a1cf43f08e030abe001c231855702c624e214cc39f07460f4c641893884a333344b7867716421f841bd82eb070228dc4e589390cd2257c0b1855f0d5508f644185bd1769040e491823d020621e42fd8b82847b040c43c8299124507863de8a030b1e159411e401f910e007a081c92315e60cbc02988f7065a0b2424a825703c209440818a6b0bc2075414d865d056a196c40580688537248c579832f04a2) (ReplayFast.packedGroup 6 0x2564120837f0d4d01760eb801f065a01744ca8983120a0eac120833f06fe233c4c78199132e25a46658b1b0ce6179c13a405d83ae0cb400f805d04820dfc15b818503ae0cb400f805d04820dfc19f819b03320f162fa88d08337075c02e801f04820cfc196837f03360eac2fa8571059223444b58ccf02aa13943aa87770fc2036a1d5c57105c20b7c3af873a80bb0a6c487805d003e2e24143832e80bb240c48685711002007c02e88ff06921a343018b9911b603cc65641d783ae25644b088fd0cca1efc003892b0312180c47141d7878a075c41089951992260c569866512661efc3de87c7140e28dc6858a030ef619b4349866906f60e1c3088655091e265c249876b115e1eac5bd8507005617140698cab131e0da4428891c83af0f1422281d70cca1efc3de87c7140e28dc5298a030ef60adc5f9839d075627e42fa89851a36267c4518c350f562dec604881901a618542dd43ab8cca1efc51b839d17e6281c33082cf05a200b42fa8d1b09fd0ade2fa899c83af0f1433287bf146e294c15b89f90792075c06a8bf30eaa0f942e282870d26352454f84fb07550f9651b8c771a6a1d6a0ebc2b7079219943df8a5313f21f1c3bd87bd137e280c1e289ab13160f7c23c828711ae24946f9875513b21f4407c81f303f2117405982c303ae2dea1efc6650f7e340c3aa42b78cca1efc51b83c50cc20b3416582cf05a20f241e78bf3073a00b442982b6879f24ec0368924879317142cf86030072228c47440af962602ba1e2c90d1206228c48680390b8a0a6a179c2f314ce19ba1e0c3b112710556164835902a903561c4857b01aa0fca1dac37b005632aa1d5c2cb146e294c40f8755008e00bc2748678872f18044a743938592289a0ddc1bb132d02c62c786650f7a280c3398641049a28b43df87530ac2139c54087f3173e152c3d58a0d016211a433e438d92421dbc49b436186c224721b3c2cb01a6281c529889f05ea00bc14285d508b2369c0e2413186ce242207ac0d305961d1c3318b6b1416293c348856f0ae6140c4e981f9083a009c07a81308377260c48e81bb12650afe1a682bf00ae28821c2c12b13b5018e5bd85b30b6a117c0318368830306041b44379867e2e1a0f1cd3d03c50dae1e08da086cf0cfc4694365918e0cfc47e436199961dba1a8c4e70ac2052a1a7c91b1072233219ec931126624ac4428928866734b467640b38a361dbc2c580b28663106c65c432f9ac6019a195c8fd09ca23fa192c4e716ad0c8e5f48512863f0c1c35e82c3020a1b3a188c21f04ce1aba187cacb1a3a0e546aa430d92b617f4471430b8ac20bb62c784e70f7e1ef43e387ab140e1d4c501851d0ef600dc27f854b049a16741ec86b685d30dec15840378ade00da12fc42709160bfc12f863f0e862a32136c987162e2612057ca03049a017c50384e50a222e64057875510ee0b0c09a82db05b218042ca826d08be04942dc417f8a4a05fa059c7bf0f7a280c4df8b11016603cc0918a8a85cf16bc40042e59482205215bc781140e1d5417385d88537316c48241b789ca19d42888e31036d01e6272807885331eb43244109859e0422141c9830c02251212dc4750056028a12ac51707ca028a128cae10c35092e5078243905e19cc2c78966846b16cc0e3c58d0b1e25ca0e1c927006225ca0daca2d104e259a0cdc5f5130904de1148136832f11cc046419582e203120c6c867123905d604a86fc829314dc5d984130d2a16fc25885c30abe00344d38a6b0b8211943cb8d1d00ea14bc27082550b16092c32f863b159e26a208fc82d0556070c39b85eb0bfe10aa088c66106ca1532081cb5116560dac5624101876208d4191811f0655039e2b489b1093902f630d86190c8211aa04ccc850119013e2e685cb062101262b4847e8057172c2e680f0803f039c00f8ccd131220f419782c9121602f40158103065a01240298069050612541628bed0cbe368c11382b509a613844d3804f176a16fc7158c6b1b5a0dc40e489390b72001c3bb404f8ce60a543f389390ef6320c2dc81c91cb50126073801f199a20f44b78103129a012431d80990c96013c4cd4099809218ec073801f199a20f419782c9121600ac081800d0132266c3d986730fc228dc4d382950cd624e41bd8110813320f407380490c76253400f8ccd12de013c081404981ce253400f8ccd107a25bc05e802b0246040c19780990d3201244cd8bb5009f1094560868d0f1a013c2934049801a0b24485865f134e134c0cd896f131220b442d8ccd129a1a3402483f9031a0c340808a6116421f9c1c383890ef6065204cc0e7036a02f4197832d0bca0262071c5a70065013e18785ea803f039c196832f005602f400f804f0b8a20f4164890b0206038c04cc2c90132197a088c3b515ad038e4c489a70c76193c326829503a6044449c83b307a60dec07181c702d215942c7879481c726244d3858b0b4a15943ca40998592126432c861f1b46093c2df8098809f20f400f80e7017a00ac197832d001a013c4c48243134e0524071863b0f66194c4418111076a22a40ba40e3865a0cbc01580bd003e013c12181490592197c2e380ff0766065c2e480e281ff10f407f4197859216f41d985c900320f4c635822f0f99052616481d30f66197c2e383cd078a052426185c90b0603c41b941498f66197c5f88197161a)) (q (ReplayFast.packedGroup 6 0x26541e1891d1306214c58f8665070e0e243df87bd146e280c4df866916861f442ba85c504020f1c4c8410b815200c4043810b002a061c0ef82830cca00540ef83c30f7e1ef451b8a53140626fc5f98c351696219c1658b430fa227e410083c70c0217144a541878786199417387bf0f7a1f1c51b8a03137e017c3bd8bf310a619ac1c48187186a071410081e70422219a0f3c6650f7e28dc429866b07120f0c1738201038a1f1c3bd8a4f0f7a017c4df8a03047e1114034802703ce08465a187d106da0a4c1e385970ce612ec2c885c512d9079e14788c10cee09345b884d4830f19943df8a37000e214c335866917e61ef44df8a030f361e041e182e7002a13e448d8967073233fc244849105060f0c48d82cb00d223344e881870b8a261a085c03101520054085839703bf26e421b89f5007616ac454410b8786334433287bd140626fc02f86730c76042c0348396821725c449288d7091a042c426418793ba176430d864101f307cc07040a9802a021c27c80f9132a23ac42981390c0e02a40eb84790faa32a434585d68153260c4ca882112d2332c34e8665163e1efc3de87c7070e0e2451b8a531406017c3bd8669049a15d405481c504de15f427886b917a203642a88a570976049429340a980be280c28880a91bed03e607c859f002a19943df8a3703ae04e207cc031010e005427c859f10a6180433287bf146e19ac334818717e61f1c3bd87bd00be1e0430187fd11ca23a407c8c35038a17640aac1f305c615f43aa40f9830e12441cc82190b261cbc0d48146806303e40188997132a0b244c1858f015a199207dc53702a900c601889ab0b8a00e44d580fb131900c6018866482ab17144dc89f500762fa428985150f66160c25284df0a8e2fec32f4031806203e43df8a37002a18040aa81d70506214c59141d78b8a14dc4fa869317d22cca0aac2c907861ef402f8a03048606d433880ad069e01a44a240ad8f8e1dec3de8a030f7e28dc59185650c42036a018c66501f20f0c4928087002a1efc3de87c70ea6280c4df805f0ef633fc3e88601129e01a446b898b0b1e00c43b7824702aa25c422f84b3090a171c08e85630586153c056850482ab262c1e18925002a01a446b80310b6625c42af813d93ea14dc19140f981f204f44ca80fb130504f6429899481f303e42cf860311d203ee5448b2281f3214c2cf40d583ce28b2043c087121e23dc482890d0c020354543890d120615d42bb8665163e1efc3de87810f36280c5a185c5120a200400a84f9121203e4299872b038a0a1414082510bb103e64dd861905020e2a06ac8531219021e48283c30c06236a02ec0d301f5005602e899301f2266c00a802d8bee253200ac0f900ba266c4d48015003e0c244c4895f1216264c09e802d03320352016c51b088a264c4cd89a9003e0c2419689a70ae2242c46a833b11e20b240168b6b02aa077c27484eb11aa269c2b8882d000e01643bb878b0fc207b40f9808716f6093c22e800504261cd432381ad885617aa0aac9931352269c2b8800d13421a4c5da81ad0fae30f439e82b30b32165c30c85d50542016409a413d934e26242b8882d199a25bc272852b1742292433b824d027a04d207cc015003e01744d4832d134e257c4c4857112160f0c478833b11aa1714004869312721f54531868d1141005602e8015129a264c44a805d135226244af80151c5e269c2b8890b132603e449182cb02aa146c6e084eb09d2075c09185c51326269c416800d0d261f543e787d90f061c2c501877b0bb22d0c5bd81f3063d075e4a689a712be26242b8899311aa034c56c875d0faa1d6a0aac9a7131215c44b7815501c7139407140f9929a03d41a6821081eb1814478401580ba00544af40d595ee002449c401583ae266c22289a7131215c448589930bf223c4164837f1246035446a8053092a0d641628bed047a089c15a81ed18d6005414b40d5934e0b2c06a89a9132626242b8882d01a603d41f984eb09d20e1c1b387090eee1f8407c8b7b0a4a0c5c1d4800508222824017437f934e264c485898903ae266c4d485f911e215c4016837f11aa06644b784e5186617446e0437f934e26242b8812301a60fcc1bd838112720ec40d1c1a3195500b61a682c9134e15c448589930cc20b3416782d112720dfc5ea84ff18562354016805304fa176a1bfc3090eb21d743b087d50d260ed433641df92720ec42e5881283af179422289a7131215c44858993105a075c47883c312460b2c03488d501a617140068693185e1f5430684eb09d211543c8802f058d05564d389890ae233344e6896e80d30f0c0aa806883af264c0fb89a9088a269c4c48571132620b42e2800d0d261f543e787d90f061d7422a8a030ef617641fa83fd0ae2075c17a84fd185d075e3308109150a30ac36b874d18ce022202ec1d712b2017438241d780ba075c196801f03be0dfc48241df83ae007c196805d03be0dfe12082111c390bb64668af7126108461c98057046227ac10841d780ba075c41089951992260c48289470cca2b4c3df87bd0f8e24cc5038a371a16280c4df877b0d2619b4334861106f60e1c32a899707ee1dac3d58b7b05da141c01580d319560da43e8891c83af017470e805d0cca1efc51b81d7050615c43ad41d780ba0e5a0cdc9ab19a201e44b8405d83ae0cb400f805d11fa) (ReplayFast.packedGroup 6 0xc630880310f9e280c33b839f02a215942768222814b214c4d340179352242c4d3801709360f0c491406f86b600c43e78a030cee0e7c0a8856509da30bc034c2cb0ec100c63348b230abe00c201ac6290c560714311835b1136093414981a702a21c8c0c9400f800626a44c4890b1326269c00a80a5133602f40548939001e23c40fb8605129a17242e38ca913ea10dc09e8923022e030c194855f0596085c157400f800600544c980a5133626244d480bd015224e42e289a11216269c41682c90786248c16580f9129a003c2b2858f1646220c6178c930faa190c32084f509e61c243bb87e108aa00d400281f305e20e1c25e400f929a0b2c4d3882d016a1f543e787d90f06115438586e3140600d4034800f01f60e1c607400f934e0e242bb8b3f05e61f7446a80c703da0d6429c800f00de0434117822b193903ee07d81c50b2e0412034c57507f2135c2ec849703da07cc1f08068820b14cc37f829281f719dc339839f0a66171c2e481c501e2120c5e140b58596146c4d3882d09f22fcc61a89f31696157c0e2823d00961f8c3f0878308aa1b8c2ec82f5016a0f6c370404b968605dc33986750b2e012a07cc0fb03bd02a6001890b1326269c00a80070e12225c3ea845513ce1fdc0f688f10786248c13989db03be02a205ec5c5001902964d489891216269c27c85e50bee17e44a688f10a6e04b4052800d13422ed40a9888306b602f43ea87d70f9e1e0c1598a030c32277444d8b17183a27842cc85d903f203e205ec35b129a146c4d3882d17e630d45a5826900ca080437c8739017a1f8c3f0878d0f3618644ee8bf7149a12d41ee842a817b226c58b8c1d0b3202f416183a91245029646a85f911e217dc4a6890b134e20b430880a502a60d6c082858f1646220c64987d50c8a191c2f487090fc2115433b839f043a248c165803505560b0c0e786f703e61ab4178828104cd087610e888b09be04ea0a9c8d50bf223c416485f7129a242c4d3882d12721fec1668007112e03243f087d511362d0422a86e313ce07b40f9825b12460d34127822d02a6163c279824d0009054e28d84f902a622a41ea822684b7001c38482950bd2276a113c88b18b234f20e5c9a7000e1f8433b8017073e222c49140a58c2217e447885f7134e20b42e980a5127204140e587d50f9e115450182f90325072e2c789a70aca20b405289390c5218ac5a5813301b2064c3f087e70ef6072c2568083043a248c16582270dc508761fd83b71bd5072e41689a7103222ba040c081039620642db41938266163c2b286290c56226c1268819043a0b0c3ba8d8481b31de43f1889b049a064a052c6290c56001c06c87e10266226c5a083d1014a0b0a034c51b09f2077c0a98069001d08f60f681f711e2077c007822f045622a416042238e521b4428e421d8b1e280c33b87290c5218ac2b2806502661d141618b430356088c3b041938cee20646c382c2820b054401583b30b460412099c62b101903661c082cd0aee033c1f940318056054410e80a28007000c4c18995132e00c44c789051042005406c8ccb12d2199434e87bf0f7a334c31e8a370ea6001c50189330cee0e7c0a884ed02650546108802b178503660018983132a265c0188c7f0592199406c80ad8b1e02b206cc003132e00c44c7898318fe385c33289050f7e17f428d80d9132e26544c787bd1406226c3df8a3716961e6c6da8991007219cc33a8041142e16641548df6825b14dc164805306b21254087812d02a103660018983132a00c44c78905002a13e451b8a53000e24cc108802b048e320c5c6891d1bfa1d540c985d7169a03620c9c2c900a60d6424a823d106d03664ca8b4b0f7a1f1c50189bf0ef6226c4288035058609c46fb86b50dce2ebc2ba81fb0cd229b405a80d90ed604940c98372848f08440158d60844f0b2c10c82690a121be40f98310800717d4001422389e61594236854e842315fc12d41e78aca1d82085c02b06e60ac41d988a9020b11ec1f54003821600c44cf8a11141e005427c8031120e079c1088e1d0a6e31fc00389350cc2000c12680bd123e1c1c60540bd869a0ec4585842f1025000e00a84f90062241c0f3851b146e2fcc4128985186a2d2c137821114a6086463f82c900062ebc0038603038a1cfc37a82010f4e1bb43cd822304c602f418a81050cc902f6311861b07c202f2082c7c70ef61ef44df8935104a080439086bd0cc20f1c2a48b5f13320e7c1d6802b063602ec0828a57024a0dcc1bd8b928007163c2848003015a19ea108c01509f200c448381e7130a08445084151858a089c0a8421198fe209451b8007186a2d2c5f9893504321d5441282cb0212247c1ea834d0762204a0f3c825130a333c4b586650f7e1ef43e3868b0f0228dc5298a030ef62b8c61a8bf3049a08640e2872f03ce1984277857d03e6000c17886010aa20ffc5bd86670bb1079e02f8a030a22354a0c9c39f0325061e2138108821700c415b40a98426003a043c9bf14060e8c3628676806302a44cb80310f7101a610980bb100500c6054898d106a265c4d58031010e0054222810b047e171461681df0cca00e44d2892712e61efc3de87c718262c7c1658a37137e293c1c3838917be1d544f984f10aea01a401381c511b2161438f82c702aa2dc41d782a505421aba085c55d0153021c054810b1042)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6c5a58041142e00d430c82010dea1e4c5fb8a4d084a183a05dc02706b6266c4c4882d134e13e428d81cd124616fc16589a1001a2ed444180d50fc61f8438586e3146e1e6c5a58041142e00d430c861700ca1bd41f08bf70dbe02ec18d40d591060b2c44d8b43183a04141d48271006a1f543eb84550dc60acc5d7861901c209fc1c382f0806b2d2c020803480971efc3de8a3714062d2c0254027933626244d38939000e1f84013896f018737445b640279272269c00387e11682266c44d838102d613e428d85bf134200345da8b171632307444b8295073e0e943ea892303420a2c22a86e311162eec1ea86de8047009c05b80230cca1ef45018001018616fc04040c3804e008c061808b000216fc33287bd01aa03b64a4860711d9035650185fd11de374447240c3804e022c59280010b7e009c24d80230cca35ac3de89bf14061efc51b80c30b5e037c12581e11a8202f406a82cb04ba36da06fc4130b8617040af80f10fbe08341c883768187104c1d8815f03ca1c92011c027164a009c05b80270936008c043cbd71339008e0008d6b010e220433280011ad6008c04e85cf0f7e1ef43e38a3714061dec2d780bd113603545a1885105261e840618b23046e22bc58c848f0c59030e3de8a030f7e28dc05e8001010e17042e180f10186377206ac5fd11b902f65a58999123e012e50b804100960712011c0010612199401187bd1406163c2b280d480472bdc1d885c30ece17046a881db1286008c58e88a8813b16fc0004087882614dc34a809d102e170c076843302da057a040c99d19a22c5c4d140278002009c4878903010223fc3b2869c8103009c48380bd1c3223dc4878001010214dc47c8087143d02f6000807b9c3200be209810f0a6e12c434a807b01da10cc69e40278002009c4d5899d005e334433287bd14062c5c2df89a2805f009c4ce89ab000200bc05e8bd3010202d205ec0bd0b7e02744d188d70d923072017c99d005e02f620980b58bf6253a017c99d0b7e02744d188d70cf61ef45018c1d073e17ec03d8537129d009e0008027005e02f433280b5082a10342df810119ed02d607b8665004e02f4000802f059216fc67b80b501be150c28785c10afe040206fc5bf0cca00bc16480b50b86170408080df0afe145a07bc0bd0002009c2df80f719ee19942068415005e040664182c90b860404078837705620dcc6d1836b04ed03de05e8cf7017a00043328027005e0b242e085c302be07b410380f7020302b444040f781e203dc07dc5810afe01d207bc51707ae031c45482e91539030e31e826a813b14e404e40bd8002009c017823f088a0a4404085af0cca1efc3de87c7137e017c52780bd133e263446c8973124e161407e887f05960c6c3aa8bdf043e13c409740bd8002009c01780810cca1ef450184130b7e170c16480b50b82057c07882070bba20a433b8673073e18ec1b9865f09c2320a05ac665015a10b412540818b860a4429b87a309621a542e08a6b173a20ec3cb852f02ea01d41d9857f0d0a160a01aca17038900be164802f083236ba017caf50b7e00bc2d786650f7e1a2c0038931127a244449b885b125900be14885370f4612c40178a6b07021e5c498893d118601d433d80ad0afd009e1648001069a106401383b1039a16fc03480810826170c332815f0f8e081c527882919de00d44c689a512e60594054c5c1077603c4146408180d207341d880570a861a3c2ef807b8a2a205c5ce8a3a80d30ec42e185c11ada28ea01ac7bd14060c2433b824d04da1fcc056855f12861c5a013c419004d00be0f78bb3018e157c1f94027869a24d4498893d0bf624a408785bf118624dc6b9867b0d3a1ef44968a03183a354453a400f87620dc2001cbf3186a2d2c10040018006003c4b78ccd135226244858993134e20b400a84f90002179400b8939014a00c44d080270fc61f843c184550d1a28dc3cd868717e630d45a5837b00ca09bc0e287310d7205542ec802f12460b2c3aa8bdf05ea36741ff8447109900be4c9801509f20f0c1d888f106e2181412c8250804f000c00a89a7131226a40078ccd12de242c00085e5002e24e405280311342264c41684f90cee09343398641004e1f543eb87cf0f0611541598729006a248c1658b010dc6069408282ab0516021427784f10d661d1437c82ff03e600bc2ec82f118420e1c1c4861b1b3a2fdc4494035873e268449c896f1216264c4d3801509f20c241e1813511e2067c0d581f70c0a04042ec80350aca29da01ac9e10c36171c12c807a804f26a46668015134e26244b785e5002e24e40528031134219dc1cf899313e62c8c2af886c800325bc66689a91312264c4d3882d09f2266c2fb8001001a26845da8dd1187a1f8c3f085750aee1e0c51b879b0d0e2fcc4ee81c500ca05543988de08003000449c85f911e217dc4b78ccd135226244d3882d09f201bc31586290ba600d43f187e10fce11543858a370ea61dec5a5826f004e1ae4034892305961d5417a84ed1b3a36f40a84069905a07143658939129a25bc6668989134e043c12388d50aca020407b815b14ed00d633b839f006a05445a583890aee13b43e780690fb900062fc88f10bee25344b78ccd135226244d3882d059a001c12d87630fc2248c44d8677049a19cc08785530bce23543ea8527156e115400081f313cd) (ReplayFast.packedGroup 6 0x1ec626858280f72d44454806382262bdc00d8938805f000400f8309015a173c043832f00f6018c400890f121a240c48388bf10d6163c1a485fb0eba23ec01783650eda139c3fa854b09fe04ac24383d90b6a10043ba872b0142079a031c07b0002021c056833f11b2233446b88d10ff2163c2b280df06ca00d42fd87770fc216d4126806280f70004196801f015a021c19782c9020203dc483807b010a015c2a28def115214b4297811b19c90216000801f065e07340708d51010904061148e42810b0214454853480f70004197807b003d03de000801f015a021c19781cd067e236446688d101be0d94000833f11ae15c41d587f9065e0b2400f887b10d20c643f087d50fae17ec44d8b7316821d7415988c505560b0c0668b750e82162c07085351616046c07b88d30c5e193c22985e30b9607fc08c40f78c7a2de4546826105fd038621784331a7a222a06fc001067e0cbc00f802f01a717ec46240878002007c57b8087120e313c0cc8e18810f000400f8af7022602140438123015a0cb41208199017a220406980d5816a2672069c0d3126a1edc4ad82cd0809034e2b281b9000e1f842fd895116e62bc4066c0070fc21ddc36a8063834e018a05ec1dd0592044c4548535165634f426684390982197c53581610fe102ee08d8582815b0a6c00a808700020cfc04ec3c5119d021e000801f065a040a042c01f15f2006c12088f880bb15944ab404b809623f2026c233105e26ec4964035940e01743fa40278af2189433740238bfa17ec470400b8aca1f1c3bd8a4f0f7a280c345858f03c219cc12687ab16f6182414c82ef0691000600085bd0002008c005849b004e242c4d4895f1312269c2b888f1133616fc4d0800d176a2a5c39e87d50fae1f3c3ae878d0566280c5ba86191136374458b82a10b3204d408f82cb16f1009e00580b70016022c00580870046002c24d830d0cca0004451804d164a1efc51b85710cda0dec1448587140e28f43e3877b0f7a280c52985cf1696009c01a896b133223b405e8af70d022344069884317a900d63df8a07146e15c433684bf0b9e02145f58034810b1efc51b85710cda0dec503800f0fbe027427f8507010a2bdc2fe8b28813b1884532408581a6020e2fe88bc809b126c46f85fd1b85002e011800b1352257c4c489a70ae2266c4858001009a0d6c2df89a1001a2ed454b873d11061f543eb87cf0566280c30c861711362c5c15084630b16166409a82c307d61554165874102c6309c5bc8075090611aa026c989134e15c44cd890b000224e468282cd0702001c3ea87d707e61f8415980cd1682226c2df89a1176a2c6460e8b790099002e01180010b9e002c4cf89631356263441a8c41121e2b4c332893d0f7e1ef43e38a07146e1e6c68589bf0ef62cbc336828906f612fc01389a50d021d5438f873f08b22fac2748b8b00a2249c10f8317100606bc1d780830c7e1aea013c6110caa123c24985b309fe162c273802680972584003892a8017008c000800b06b6062402586650f7e1f143de8a07146e1e3c501805f05ca02144c289031316259c415839d190e2c4c2df842d130e285c3aa81b70432062c08440858046012c33287bd1406002c0c4835b059200042e78085013a02042c380ad006a23fa04ec6650f7e1f1c3bd87bd00be280c51b86110c5e0c2c04e897114e62494530831317b902762b8866d01b60dec2c58026810b008c0058189009619943df8a0705ca1f1c3bd87bd140628dc00083b10b7e02042b888a30b0e19b414488ff12d625b41bd83890082351c03285fb0392113a025ca0f0016008c0c4804b013a261c216881d1316240c4c2826d0cea06cc33287bf0f8a1f1c51b878f149e0e740238a1704de071436c81d1010a246c16588510eaa120422c821f149902161ad8af707f60bb44eb8d7e8097146c00085cf0cca1efc3e287bd0f1e280c4df804b106224344ce889b0b7e268c58b8c1d0b32073449282cb181605fc3aa828b149a13a439c85fb0855012e3e3877b0f7a280c3e2878f0f7e28dc503851b06b60b240568a970ae228f431087ab0cda2dec06d837b0512162c0138051006a242447b8907183a0104428817f07160a2c52681830e7217ec0b38506806b1efc51b8a970ae219b414487bd14061f1c3bd8b7b0f56281c51e879b1a1612fc05e80850c7a30743aa804b006a04d4274873f05422a32042ca3d0ae2195449084930ed6214428380d306d101461d88af70345009e01583eb08f6080a005c023004e002c3328051010a23f4486858711fd0216166841907bd0146495893b0b0e24b2013c90313161064498400b804600042e7809d0016200447e890d120e23e448486650ae2228c3df87bd0d160d2442c8625146e280c2cb8ac707a23072005c027083226744d189610cca1efc3de87c714a6280c527889b16822dcc60e808504e20aac5e985fb0dd61b0434b800b129d009e4958d311276202449a89370cca1eac3df87c50f7a0bbc5038a370f1e280c2cb80350cda30743998293097e17ec1528de30ea9002e11f844500a20b3428d823f0612066446b89d906f22afc1be8107001607ea011c0230002242c013849b127223c44cd89891352269c2df800d176a220c06f8220804f08fc4cd8989135220b44d385cf004e0d6c05d896f0b7e26840068bb51ba21f8c3f0878d146e)) (q (ReplayFast.packedGroup 6 0x14e000896b18fe3874164809109c2120c3328985199e1efc3de868b0d3a2b8c51b8a030c761ffc001824d0cbe2d7c31887a4809717d449a4021804200d2020c01f100e15ac3fa40218082008433287bd140626fc025898f132e260c4998821123a25645a1889b05a6276c29287b08097061401085f5104a012a020c03518fe00041db8e1d05920384022815d0cca1f1c5278cef0f7e28dc3458e1d0042012c4c18959199200cc45186931152188429a811b0081012e33287c70ef61ef450187bf146e281c3e485f5126a26144ad87ff114615c45638b4116f630d410081c50ba2174c161855309fe19d4330845905460a9c35240418c9e0aea013c47b09a1008601a8c7f0042010470e812d037600042fa899f004e1a7a020c0011c3a024401fc57f175500de00080e9197a16042bf8888806b38544ce4021804231fa019c01f132e260c017c5650989009e2fa800b1309008670e80010a6e02440708085081e27a4296811b0b06130c22b401f85ba000200bcb230cd215a44ab4015947a2042004c9170b0e2452003c0f31175000e2d083a70ced000600185bd001226a40008003003e0dbc033890b067623544c48309065a00540d08017000e24e2004c0010006007c1b78241065e0cb424d88f9000f32046518c8c80070024000801f0042242c4d4898912de333401388d50006266c4d489a7005e28dc3cd8007127216fc4d0800d176a19ac30c837b1ab900be4b7898913521f840614003921600044cd801f002a264c2fb899309f220b44d3802f1272000c4d0800d1ba21f8451b814105be1a1a017c2cd000e0e0455b87770fc219dc53884090aa61cb43ea81470f06115437184f1060e07cc2ec82f7019e04ca013c027001200844b7899b1352000400f802f129a00cc2ff8066806726244d385bf134201ac0348938805f009c0048021199a26244cd89a91216269c000829112be15c42df89a1176a00fc16f8ad0804f00844cd8993005a264c00a8001003e043c2fc806680070c24123806f0aca13b40f386290c561f3c5a580030cda036416f86e28043009c4838e1900020cb400f8009004e241c010890f0bea241419782c9020222fc47f890318be2434400802f0b7e04c46e887e30d1a00cc1d88035036202a201ac001003e0ec40798a3a8067000419785bf026221ec01984ed006a16042bf8a6b0f2e01d201ac001065a007c1648101148e2f6c2e088990ab234742638d3d147500ce6e887e70ef61f843cd87e30d1a2e8458785230a4202ac05c82d90252296412f402f91fe240c62f890d10020cac2a083650ae20d24230868d1baa2a6a010ce19121e17d448289030522111447f8c5f121a2004000832d065623f45d08571069217f43ae868d11b600cc55185230a4206a401080c701e6179c6068a5e804f0024000833f005e009c46488cd11b22344069859300020cb400f82410592040419f87f911ae16fc0988dd10fc61f8422a868d146e21a45a58a17008209bc10c86b9006a13b401b84e506c900de33084f90826057c0f68d9d05ee17041bd80f1195500d658781870a41009e017800104820cfc004801f010e009c01a8cf704820cfc184807b0312220406a83ab006e20944b58949199e17c42238274806f00dc3f08058806f15c45038a370cda0bac55185fb128100d62df802e804f000400f8009067e09040178087004e26ac4c6896317c62e2c1d586e30f621f543ac866d05d61402013c001003e002401785bf048212541098445067e021c2e7802719a225c44c5899d12c2020467189a31a061f8c3f38b0f0eba1e343bd85eb059e0b841688037084e15b428140278002090400f8e21092a08a40178dd3001216fc13b821300a6111419f808705920cb401383b1031205cc02580350eee1f84050842d0485012e1b8828d190605a415e80f0804f000419f8009004e26144b5895b199e24d468d83ab16360934066402780020cfc025878b0fc202b440e89671262261c415895717420e0460e8d990f9e0e7450b802707a102b644d80ad16e62d0415587370176164c6e88d0d019902ee4b68953149a2c5c25c8a48815b24b46e889368097012c00389311a5a24dc66b83ab161d00d650382e5006902860e3856501b5021e1848069052216fc67b807b81aa22046d780070ec61ddc3f08b4100b225ac4a48ccf13322a6c126864105561afc5dc84490b5206042dc40598bf625046e8894a805f0004120833f003e005470e810f01390026000801f005e242c03d800911aa0cec47881cd005e26a44c4899b00f6002402c858f134e1594485800110f60e043ca80638b7e2ed202cc001065a007c48588d5067623c41648989134e073443d806312be15c402c81ed049e095c1168057115203846524063934e001c3f08b4111360e0416688d50a3613e42df81491342003402b8c1d0cd61a3c1cf83a50faa07b444582ab08aa1b8c17b83d501921b72004c07b005e266c4d4890b0002007c03181231312269c1848af7127200245de8007047e0e941d387e10686226c149870c80c70cb44d48af700c624e405e800880f700bc4c4899b1352242c000801f002a264c03d88d5067623c4043858f014200b40708537027627a429684df0175028644581cb0781021e485800111aa0cec478801f005a021607085370a5a0edc454407b865a044c5a88ac50996) (ReplayFast.packedGroup 6 0xcb406685410592322406880d50f9e1f64501877b01a60044380845709a6137c69e80cf07a5034e06682c901a6157c6138589031e18e41f5858b01b5035601c8693152e1a9c66440d38002028c2aa80130b162a92068c0d108fa11ec021c001076e04dc021888c81a3000464480d1113230a2068c1910001033e0e485b90b76164c69040cd800202442bf80c90a8604dc09040c9800202442bf82c9081e145c06682fd049e08a4064808c819b0004048857f081e145c04c80c988e6226202ec001008a387200ac0010006005402e80b390920074011405d80020054001817d00ba01a2042c91b06722332034c09d06721c0c48f405d800205f400a803d803a387200ac01500d231fa010c8e90682233200ac0010042000c0be8e1d00020edc057817d05920cb40708015007a017471b808500721a4c3e78a030e52057451688830b1e044402488ac810b02a43108375010902be0008deb111902a626f864d0cbd0216000862115ba2c8c1cd87d90ef60574516858f073e16d40e4865c807b000429b809109c2103c22b401580020664070844502fa0edc1968085115214d408d8019095a137c01380a90c76132400a87cf0d26157c2aa40159c6e280c01e87d50eba057400a80010f321e24501851b168219d41cf83a50812204c42282ab0e820f541098737085617ac4cc895b151a0d8c130845d0f6102a600080270592197c2688bfb093e11dc4448d971a39016633082db05b21cec43b84ff02560fd40f48088807b00e456386930cd631042b88d0d0aea0e0c5a0881100b1009e32680268043008401e407f886e169442540038152000a004c6011329000e004807f12c226ac49d8003015e139c4c5858f0ac2199450787bf145a1d4c0888754815f25844d586650f7e1ef43e3877b015e2494059819a815f280c4c58995135620c4184801b12e233440578a60803700041a3828700362fa4448407f8012265403f839680b307141e888b08037006c454805881770b2415f80ba80ff00040048995000601fc253886e816f00041a382b880ff00244d5893b0006262c03f858f016e1dbc49240b780020d1c0e082b880ff26ac03f89250ede162c4dc8cd080ff00041a3807f0571002600185bd001101660008347064e28a429a83b916a5002605b8059001219943df8a370d26030e6648601127d02f60008c6d01a232f205bc0b7151200041a980590072000c42b866a8177000415687a8816f002409c405d8ad20172054c5bd000501fe00087cb012211bc20784db0afe12aa02cc5c500050026000800300fe02a400e86650f7a1f1c50189bf00be293c67780bd016e02e42de86650f7e02ec0048927171627ba004c0590012246a05ec07f000602a42e285bd0cca1efc51b80030d262f8c69880b31a9102a633287bf146e16f403bc0010b8a014c0548541068e172401c866b06f601dc02a8253017e223203bc077000102a600083470b92014c2e282870b7a00e400b80bf1066168c446407f8002000c2de80a9003a02b433287bf0f7a1f1c51b879b140626fc02f8a4f19de02dc05c80bb017a03f4169805913a22f1c4c6899707422b1c03f8693007226942ba866b10b20d7c10086190c3612dc16140bd8002000c2de80a9015a007433287c7149e33bc3de8a03137e017c05b80b90ef61efc51b8445124e246c48e828f0ffe016c61a8ac7049a154432085c5071902ee33287bd137e280c3df8a3712e6259c4b489170ed21ffc5a08c35158e0e8c6058201116902e646c88cd11821fac46440b7927a230c6968911125a19cc555884d0c76106c728851e815b000400e85bd0b8a14dc670813d03ae00e428a84a50faa0fbc67a87830d1607b42ec85d6815300042de80a106f6322458f84e10c4200e432583ca814300041a3808e80a70d2c000404b814201ea023c00100d60072001c003008e00044ce817d17ad011e0008047000605f405b40478006012c02380a900a502ae1728810815300040be86650f7e1ef43458a071406017c0da8243074619c405480ab0142008a055c00102fa01ec1928d431a4a28f401740a99236201401740a180020d1c42783e7082a29ac03584e104c9014e023804b0002000c0be80230cca1ef450189bf014201ec02d80530bfa17a44ed88dc814300040be806700b6014c2df85fd1a81021e00085c10b86328436385170bbe142a040c4ab032e145a03dc06b0a8201541908001068e32241f385c1172d01ae21a8000808f000402580030b9e05f40118069003a01bc33287bf0f7a1f1c5038a37140626fc527877b00d633bc53f807b0b7e022c5a088a30ae219b45bd8081008e124c3f688d3024a141a040c383038a19543a588b080f72c446e285fd123d01be0008ca10d29008e01180ec80d7256c11d8d4e805f007c0174069800205f41a385c30dd1019e0008347109e0f9c2bf82248097000c010c001126a17f40be88de800700d401080030096265c1b0893280b319944e08d3280a7333c06b40038042012c4cb89690006256433285871305000e010804b132e000c00f89690b3620844c185650cca1a2c1a4400380020d1c427804b003e208401089691266265c4c7898319961a74332863b0c8a191c66987bd0d162b745018ae30692000c2af85751bee09f403a847503d61552025c021009617d44cf896b00a6256c33285871309))) (q (q (ReplayFast.packedGroup 6 0x206cc01f027d035e0be800080fb01f400040d599b20002069cca1000102360468000811f023c00040d1894e0002067c9c3000101160228000817f02fc00040cd91220002062c3950001030e00f838a817b18cc00040bb9a76000205ccce7000102d667d80008167213c00040ab8f820002054ca7b0001028e3588000812f0d1c000409181d60002043c0e9000102164de80008103007c1a24079860a0002038c301000101ae1c7800080bb0bec000405b84160002025c2090001011e1a98000807b0d54000401d9746238a00cccc90bea346a004c0010012000c1c78357008e0062004c0090272000400e800980020114004800100060e3c69d80450312030c1418e1d007a139c2e286930f76052c3e7403d8002000c0228d3b06aa387403680550506030c0c488530cd21f543e787d90d1a1dec3dd803d0096332c4a38ab91bf5012e30089131b2a01e44a0403d8002171c02e80dd02b100860008003071e006c015819b1956249200ec01d00a631fa00dc001071e042a00cc5bd004500562de804a8023000429b8ce11afa0242001c001002a006c001884900220cb43664015802216f4001832d00aa008400d803d0012006467c80850a86016c00a85710eb6000c54887d50f9e1a3450183330c0202e419c891280b700042de85c7082d013604880008033006c01080110b7a00f400482c9009a171401c87bb003218ec3d9806b073e2b5c1bd8de90f9e280c02d8c1e80d7030c39e40198022171c0008081002216f401e804d00060cb400d80210a7e171400480390f760064254849f00aa037403580f3198a1c4405180170faa1f3c1418c1f0d1a280c0d8881b122d01ae000814f079a337a00cc0810592004432f84a300d600f46798003065a0154010804d0a7e1714039827900e216f400480390032074c2e3800101ba31440a74019803216b41178c1506520e7c64888a70e22155c33b86f3002d020600080110b7a006c01e8003065a171402a805917f62174444405980023224164865f09c6025c1de827b0d6207546c48074809b000400d8021002216f401e800900060cb402a82c9094e171402c865f0c761ecc04087bb000200e4043840b1aae157c2bf804d0d25021e00080e918a23354062837b108e19ac026c6f300990206000803903a603a4644888915ae0e7c0de819d0abe1cf43dd4059800203a402c888909c607541de843e80b3000425184a11aad00f600080110b7a008400d8003065a111400e8a91010e021401d85c50006006c0428087002a15c467c8a9100721a4c3ea87cf0fb21d743468a030ef602ac19980b90672016461989168077000402a82c90b7a129c2e2803901220004270840f0cbe18ec441857f0101008600885bd0002000c00d80211092007409c40218006006c0108087002216f467c832d00aa00f402b88531436379c04e8545002a02cc00c803b015102ce21e852d115218040248dbb125102a62a28a8b0a6222a421d8c9d01ce06fc64a409d8002129c16485bd012217bc04ac00100d6171c32f808d082e128c431851680d7194426e865e807b006c01080110b7a0b2407c8003002a10dc04385bd065a0154164803d012a00ec035409580020b2404a8c7318c60c0c67e8249053900f601e8a8a810f249419c88d6807b171421b8039007a01ac2d2809b018e0452035c7b30ee500f62e28039012a194426f85a30b8e197c04d8bfb018e0652010c001002216f400d804500421eec001832d00aa00f402ec5c71b5100f6000804500060cb402a85bd007a002202ac0010456100a01ec0010b7a0b24429803d00060cb402a87b30032171c2e2822f01ba1f341808205077e09e460a40558b8e000402280dd018a055c0de884715ae005c1bd87d50f9e1d7438a833d160a063201ec001012a194421e80ff0b92171c2e28bf10cbe36a406e80c50b462fec0b84021800201142de80bc80370044001807b0036014c01e401b802216f4008807b003631ea004c009129d006e0358011003601ec0018087004201742a080550272000403d807704a61f54446868d01e6180c6df88e2810f014c008407b97fe0002035c011016e01a600082310f9631cc034401b8022000c2de828700a601ac000800300220a1c196807b00a601742e28d2f0c06224446f88e3018e026c00d407b80020cb46548069057101ae479834111ad01a600084a7017500460008011133a000c03488d7068223cc0be8e1480d300444ce80b5000200740358001008a31fa02ec8eb0682233a01ec8f50682236200ac9150672231a008c011002a00f2021c00101d20c0c10580fb010d00f600080b300050056000801102fa00f40348002802300540088c7f0096008a008c00102fa0574000801f002a00440be805d000638dc0e38565008607d41a483e3013a1d743468c1b024e1fd4714404380020244001832d109e0054008817d038e15941f18e1d09da138402180390d2630bc4418c930f9e35cc3f08729022206d2021c0010aca0b2456e80a91a7a197c31d824315a21f9c1bd877b18021ac2008c011002a010c033807b0045010e63f8011800205f471b800102fa0574000817d1c3a000400a817d00ba000c19680cd0a8200441f180430b2603543ea87cf0fb21d743468a030ef62a6c456857101dd010e16486310152172c0214011800200540be805d0006) (ReplayFast.packedGroup 6 0x6e0018013001e266c02588f10442104c03a40138006006c4cd8019134226a45da800d002624e200dc003135200645da800f01ae23c449c899b00ce248c07283a30436182c001832d066a010c46a40198b7e003a00bc989002b000c004895f0ae22a5c00b873c80272624001800b0012257c2b88a970e7a1f5c3e782b31406186444d826106c6102422e8c2e801f00240058003001e264c4d4899b131215942c7801d00260d6c035801512be0d443ac87cf152e30d43158040802b000c4c9804f0029004e00180091326003c4c485651352163c00e8611133624e4009895f09ce027c00c8003001600244d4898912be00844a684e70b1e15944c98045005e0a7c46a875d0dc6006c03087f510e60b6c16c83f501960bfc1db862b0e8602bc59b84ad08d9008600180090016264c442875d005d004e001899b0026006600c88f08027002400580031272264c00789890aca26a42c7801d133608fc009892301ca027c1d1881b09ea13cc3f187e10e1628dc6498c35158e1ffc09981c50e1e0b1c10f885f063a0204094867e8027000c49c8013009a120c00d401d800600244d489a1176a30f200dc0030012002c4d489890b1e15944b784ed005e2e8434686e316761d4454182d9084e0b1c1838749081213645308a5d0469004e026863100e6011c16483b7015e193423888230c3d003e00580030012264c4d4899b1312004c007895f0ae200743f0852b146e25bc00d8692803b000c035801d0056006c0428c5d12dd00760018009133626840068bb50d26307400bc7d7073e0acc623400f8006264c4cd80150006004c0078923017613e4035899b132626a402380e700fa013403881ed0afe08440768099134200345da809301e60244051858b073e0ecc33b8e03095a168c3f1896f0f06050c42a400f817601ac1d88cab0206003a009c0031336264c4d489390026248c07280170042007400a4021800600b44c9401d80060024005898912be15c44c98445008a235401087e30fc21f9c3ae870b0dc628dc3bd8a7f152e30d43ff801d00ca174422c874f0a0e087c1c280888043000c00485710746264c5a0889b0cea191c2f4828b05261d3c00e87d50fb21d74385877b13b6314c09381290a0e0ff4044401d800600244c98c3500060024005899314fe1ffc0e240178006264c4cd80170029006600185f91325005e004800b0006004c0728923127226244c989a9133608fc00b896f199a1fac55b809f0fc61f84278870b146e30d43ff8ac7038a09a41638713043e276c62980fd0101005e001899b132600b401f804c8027000c4cd8993002a000c00989391326266c0168003001600244c4895f0ae2266c4c989a9008a235400b896f199a1394295801f0dc619dc3b8835d1591005e0018009088a025c4c4899b132626a428d80e1076e22a405784ad09be009c4d0800d176a1a4c61e873d0faa16641cf83a50f1a204c50e828b07aa084c39c81ac8027000c4c9899b002600562fc88f08027000c4c9802d012e0322005c003105900264d38003802616f400b800b0006004c4d5800911ae20c41ad859f079e01b400a833912c2262c3f780b10615005e00985bd0006004c00580090b3e01b400a89610fde1ef401080f68017004c2de80190016007400480170072009442488a30045009600180130012025c53185c9017d008e70589828017005c00c855d02720024009800300d6028442480ad0d36002c2af80230b92004a011c003004603a428b80c5080e03c2011c0df0025006600a8047002e0062005c0130bca199400587bd00be009200cc00300d60024054814d00e1005e2e28012802b041c009c013000600544ce85fd015623ca00ac013002a005c00180ab061a02d41ad808b0cca15c43df87c70106281c51b8a4f0c1219b433482890b820064439849300810066001806b0032029c03c80f100b6355200cc00300d600240608019117202a200cc003018e017428383ef02bd005e2df8012802b004c00480030156008c037808b002a034c42486650f8e020c527860901dd004e009801701b600d40098e2918fe002400c8693147203e200bc035002638a463f800900060d6c00c801707c6036c07c87bf140e28dc553866d0cd2124c06c4017801200d4009800318fe38a400c806b0036014427380f90f7e1a2c5038a37005221cc00b85d10065004e63f80bd0006387402380b3019e039c004804d09c203a4046813b002603e43de8a0300fa01ac6aa80930f5e05bc0518091145e057205ac009000602ac06d8848812315fc23985548097012c08086a114d6024405a40db800601ac00487d301b503be3de805f0d1600bc0e140d381de01d606980750a2d020e004808311a103de035804700aa171c05480f1117102f600180bd01ce03dc07440fb81be17242e380f101f5041e00180d580d6011c047402580120d3c4b3859b1319003e035800f111e0352009c003008e01f40358009076232ac0098025048a1ebc1e941038f5e028a027c06b008e013a03ac57f0b0202d402d807481f7031407d825480030c3c000410182f20002027c04f0001026604c800081ff1b3400040f98d3e000207bc50d000103ce0a2800081df1c9c00040ed82420002075c239000103a61078000803f007c1a440e783fa000206fcce10001037660c800081b730a400040a7814e)) (q (ReplayFast.packedGroup 5 0x12006c00b000e0024001800112be025c007809b018e01ec066400b8006029400740078006001c4a6899301ea002400180070016015c0008e2f1312264c4af800f008e0b244298257152e07b44d7400b800600244c4800112be001c71785710022248c4d481230016038c4b7400b8006048c003894d132603d400480030a362624000895f0ae2004449189a9001e08fc42985c5152e268407b87d50f9e1f6449c80e50e16280c3bd83a3137630bc5a18b7b0a6613ac3868081066d001e0018009001600044af89890ae2004449189a900262354003896f199a203c346801e800f0024001801100262354007800112be26242b88923135210dc2e289a1001a1a4c3ea87cf0e16280c00b88f10b8e0cd4003893900d600542e4863b01e20abc2f940078002003c40d80071621005e0048003002226a4000895f131215c400785c50d261f3c5018923168626843ec877b16f604143c884450bca08fc3064013801e00f402280fe8023000c4c9800f002225340098057072603d2009c053001d004600480030002257c4c48571001e01dc02987d50fb223543bd801112de33346244011812e003c2e4805300020a1c0f1807f18e6168c05f8c988003003c2de80030026235400c8923001e005c00080d511e20cd44b780fd199a26244d480110faa1f3c449868d1406084c29383311535004600180090016003c00b80010bca25bc66689891352214c01889a106b6264c61a86690d0e15dc061827d0b92037c074400180160024001801700d6006449189891352004c4c9800f0b8a268400680010b1e2c8c4418c930faa1f3c3ed86410c861f843948b430cee0aac1cf817b0dc6142400888f103e20854352825901b9004600480030016003c0098017003201ac00085c5134226a400689231312220c32086430b1e324c3f08b4305562c8c3ea86770f9e1ca40bd86e30a12076431d804d0592034400880948003171407d85c913ea171c00040178006005c4788989127226a400988d50032248c19a801b157a25ba00dc003002623544788923066a24e41d180e51326003c2e2801b000600244918537023a03ac5c7855f10c9006600b8018803718144a64019816e003a00bc0130006002400789891352011c02a803b00ae027450d4013807a021c00780cd0006002400789a90176004c4c4803d0592015401d85c501a2003400b88830c76025402c40178006002400785c5001a26a401e80bb124624e41d18037199a2c841bd808e8027021c00780690b9202e2007c0030012003c4d48019001a2ed44418988801f000c00d80131352003c00c89a1001a000c0358016801f000c00780631351) (ReplayFast.packedGroup 1 0x785bd0012000c4c4800b001a248c000895f000e15a42738993001e17144d089a918d201242c788830f9e0b5c16a84310c86190450184691686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457781 : (runProg 6 (evenMask 217) (s2457781,get4 s2457781 0) p2457781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h113 h120 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457781 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,(R u1 Z5 1),(R u1 Z5 1)⟩,Z876,Z1716,(R u52 Z2661 52)⟩,⟨⟨(R u7 Z296 7),Z3981,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1065 6),(R Z1904 u69 69),Z3321⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2140 u44 44) u58 58),Z3566⟩,⟨⟨(R u6 Z648 6),(R Z4139 u127 127),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2362,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,Z916,Z1749,Z2753⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3999 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z3376⟩,⟨⟨Z526,Z4072,Z526,Z526⟩,Z1365,(R (R Z2191 u44 44) u59 59),Z3608⟩,⟨⟨(R u7 Z688 7),(R Z4159 u124 124),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1546,Z2401,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u52 Z966 52),Z1795,Z2820⟩,⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 (R u96 Z1198 96) 120),(R u71 Z1991 71),Z3427⟩,⟨⟨Z562,Z4103,Z562,Z562⟩,Z1395,(R (R Z2272 u112 112) u124 124),Z3663⟩,⟨(R u71 Z729 71),(R u128 (R u96 Z1620 96) 128),(R u121 (R u113 Z2522 113) 121),Z3860⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3963 u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1022,(R Z1851 u116 116),(R u57 Z2928 57)⟩,⟨⟨Z453,Z4036,Z453,Z453⟩,Z1272,(R u120 Z2049 120),Z3485⟩,⟨⟨Z613,(R Z4121 u126 126),Z613,Z613⟩,Z1434,Z2330,Z3716⟩,⟨(R u65 Z821 65),(R u1 Z1658 1),Z2586,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3911,(R u1 Z11 1),(R u1 Z11 1)⟩,Z886,Z1722,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u71 Z302 71),Z3985,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),(R u6 Z1914 6),Z3331⟩,⟨⟨Z501,Z4058,Z501,Z501⟩,Z1322,Z2154,Z3574⟩,⟨⟨(R u70 Z661 70),(R (R Z4144 u112 112) u124 124),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,(R (R Z2381 u112 112) u126 126),Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3929,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z926,Z1763,Z2770⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4003,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z3384⟩,⟨⟨Z533,Z4078,Z533,Z533⟩,(R Z1373 u123 123),Z2201,Z3620⟩,⟨⟨(R u7 Z697 7),(R (R Z4166 u124 124) u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1552,(R (R Z2431 u112 112) u127 127),Z3823⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,Z980,(R u52 Z1805 52),(R Z2829 u56 56)⟩,⟨⟨Z424,Z4022,Z424,Z424⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z2000 71),Z3437⟩,⟨⟨Z571,Z4107,Z571,Z571⟩,Z1403,Z2283,Z3689⟩,⟨Z739,(R u96 Z1627 96),(R u121 (R u113 Z2529 113) 121),Z3864⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3967,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1032,Z1869,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,(R Z4040 u112 112),Z463,Z463⟩,Z1280,(R u57 Z2072 57),Z3491⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,(R Z1451 u61 61),Z2335,Z3733⟩,⟨(R u113 (R u65 Z834 65) 113),(R u65 Z1679 65),(R u52 Z2601 52),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,Z896,Z1731,Z2700⟩,⟨⟨(R u71 Z310 71),Z3991,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),(R u6 Z1923 6),Z3339⟩,⟨⟨Z507,Z4063,Z507,Z507⟩,Z1333,(R Z2165 u105 105),Z3585⟩,⟨⟨(R u70 Z670 70),Z4148,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1509 96),Z2387,Z3793⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3935 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z933,Z1775,(R u120 Z2782 120)⟩,⟨⟨(R u1 Z373 1),(R Z4009 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u7 Z1967 7),Z3390⟩,⟨⟨(R Z551 u44 44),(R Z4082 u112 112),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1378,(R (R Z2220 u105 105) u123 123),Z3641⟩,⟨(R u7 Z704 7),(R u96 Z1561 96),Z2444,Z3833⟩⟩,⟨⟨⟨Z164,Z3955,Z164,Z164⟩,(R Z1000 u116 116),Z1832,(R u120 Z2838 120)⟩,⟨⟨Z434,Z4026,Z434,Z434⟩,(R u57 Z1226 57),Z2005,Z3446⟩,⟨⟨Z577,(R Z4112 u127 127),Z577,Z577⟩,Z1409,(R Z2302 u61 61),Z3697⟩,⟨(R Z763 u32 32),(R u128 (R u96 Z1633 96) 128),(R u52 Z2553 52),Z3874⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3973 u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1045,Z1881,Z3231⟩,⟨⟨Z472,(R Z4045 u124 124),Z472,Z472⟩,(R Z1291 u58 58),(R u57 Z2080 57),Z3510⟩,⟨⟨(R Z630 u69 69),(R Z4130 u126 126),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2341,Z3746⟩,⟨Z849,Z1696,Z2639,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z905,Z1744,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3995,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,(R u70 Z1935 70),Z3359⟩,⟨⟨Z516,Z4068,Z516,Z516⟩,(R Z1345 u59 59),(R Z2169 u122 122),Z3593⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1518 96),Z2392,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3940,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,Z1783,(R Z2804 u126 126)⟩,⟨⟨(R u1 Z382 1),(R Z4013 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,(R u7 Z1976 7),Z3417⟩,⟨⟨Z555,(R Z4087 u124 124),Z555,Z555⟩,Z1385,Z2253,Z3651⟩,⟨(R u71 Z720 71),(R u96 Z1566 96),(R (R Z2460 u44 44) u64 64),Z3841⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3959,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1847,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z443,(R Z4031 u127 127),Z443,Z443⟩,(R u57 Z1234 57),(R Z2034 u56 56),Z3472⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,(R u96 Z1418 96),(R (R Z2325 u105 105) u125 125),Z3707⟩,⟨Z792,(R u1 Z1647 1),(R (R Z2566 u49 49) u58 58),Z3878⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3977 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1055 u69 69),Z1890,Z3317⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,(R Z1295 u58 58),Z2117,Z3524⟩,⟨⟨(R u6 Z641 6),Z4134,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),Z2346,Z3760⟩,⟨Z863,Z1705,(R u52 Z2651 52),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,Z880,Z1718,(R u52 Z2662 52)⟩,⟨⟨(R u7 Z297 7),Z3982,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1067 6),Z1905,Z3324⟩,⟨⟨Z495,(R Z4055 u112 112),Z495,Z495⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2141 u44 44) u58 58),Z3569⟩,⟨⟨(R u6 Z650 6),(R Z4140 u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,(R (R Z2376 u112 112) u126 126),Z3778⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,Z1751,Z2758⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4000 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),(R u70 Z1946 70),Z3378⟩,⟨⟨Z527,(R Z4074 u124 124),Z527,Z527⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),Z3610⟩,⟨⟨(R u7 Z691 7),(R Z4160 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1547,Z2419,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z972,Z1798,Z2821⟩,⟨⟨(R u65 Z405 65),Z4018,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1200 96),(R u71 Z1993 71),Z3428⟩,⟨⟨Z564,Z4104,Z564,Z564⟩,(R Z1400 u32 32),(R (R Z2274 u112 112) u124 124),Z3665⟩,⟨(R u71 Z730 71),(R u128 (R u96 Z1622 96) 128),(R u121 (R u113 Z2523 113) 121),Z3861⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3964 u112 112),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1025 u5 5),Z1852,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z457,Z4037,Z457,Z457⟩,Z1274,(R Z2059 u112 112),Z3486⟩,⟨⟨Z616,(R Z4122 u127 127),Z616,Z616⟩,Z1439,Z2331,Z3718⟩,⟨(R u65 Z824 65),(R u65 Z1670 65),(R (R Z2593 u116 116) u122 122),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3912,(R u1 Z15 1),(R u1 Z15 1)⟩,Z889,Z1724,(R (R u52 Z2670 52) u56 56)⟩,⟨⟨(R u71 Z303 71),Z3986,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z3333⟩,⟨⟨Z503,(R Z4060 u124 124),Z503,Z503⟩,Z1327,Z2158,Z3575⟩,⟨⟨(R u70 Z664 70),(R (R Z4145 u112 112) u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1502 u32 32),Z2382,Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3930,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z928,Z1768,Z2771⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4004,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),Z1952,Z3385⟩,⟨⟨Z539,Z4079,Z539,Z539⟩,(R (R Z1374 u89 89) u123 123),Z2214,Z3632⟩,⟨⟨(R u7 Z700 7),(R (R Z4167 u126 126) u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1553,(R (R Z2432 u112 112) u127 127),Z3824⟩⟩,⟨⟨⟨Z161,Z3949,Z161,Z161⟩,Z989,(R u52 Z1811 52),(R u120 Z2833 120)⟩,⟨⟨Z425,Z4023,Z425,Z425⟩,(R u57 Z1220 57),(R u71 Z2002 71),Z3441⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,Z1404,(R Z2297 u61 61),Z3690⟩,⟨Z746,(R u128 (R u96 Z1628 96) 128),(R u121 (R u113 Z2531 113) 121),Z3866⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3968,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,(R Z1874 u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z466,Z4041,Z466,Z466⟩,Z1281,(R u57 Z2074 57),Z3495⟩,⟨⟨Z625,Z4126,Z625,Z625⟩,(R Z1453 u61 61),Z2337,Z3735⟩,⟨(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z1682 65) 113),(R (R Z2620 u49 49) u59 59),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z898,Z1733,Z2703⟩,⟨⟨(R u71 Z311 71),Z3992,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z3341⟩,⟨⟨Z510,Z4065,Z510,Z510⟩,Z1334,(R (R Z2166 u105 105) u122 122),Z3586⟩,⟨⟨(R u70 Z673 70),(R Z4150 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1510 96),Z2388,Z3794⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3936 u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z935,Z1777,(R u120 Z2783 120)⟩,⟨⟨(R u1 Z376 1),(R Z4010 u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u7 Z1968 7),Z3412⟩,⟨⟨(R Z552 u44 44),Z4083,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1379,(R Z2221 u123 123),Z3642⟩,⟨(R u7 Z706 7),(R u96 Z1562 96),(R (R Z2456 u44 44) u64 64),Z3835⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,(R Z1001 u116 116),Z1836,(R u120 Z2839 120)⟩,⟨⟨Z437,Z4027,Z437,Z437⟩,(R u57 Z1229 57),Z2011,Z3469⟩,⟨⟨Z578,Z4113,Z578,Z578⟩,(R u96 Z1412 96),Z2306,Z3701⟩,⟨(R u96 Z771 96),(R u96 Z1634 96),(R u52 Z2554 52),Z3875⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3974 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1048,Z1883,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z474,(R Z4046 u126 126),Z474,Z474⟩,(R Z1292 u58 58),(R u57 Z2081 57),Z3512⟩,⟨⟨Z633,(R Z4131 u127 127),Z633,Z633⟩,(R (R Z1477 u89 89) u125 125),Z2342,Z3756⟩,⟨Z854,Z1698,(R (R Z2645 u116 116) u123 123),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,Z907,Z1746,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z315,Z3996,Z315,Z315⟩,Z1110,(R u70 Z1938 70),Z3372⟩,⟨⟨Z519,(R Z4069 u112 112),Z519,Z519⟩,(R Z1346 u59 59),Z2170,Z3596⟩,⟨⟨(R u70 Z679 70),(R Z4155 u124 124),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1519 96),Z2394,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,Z1786,Z2806⟩,⟨⟨(R u1 Z383 1),(R Z4014 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1977 7),Z3422⟩,⟨⟨Z557,(R Z4088 u126 126),Z557,Z557⟩,Z1389,Z2258,Z3654⟩,⟨(R u71 Z723 71),Z1571,(R (R Z2461 u44 44) u64 64),Z3854⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3960,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,(R Z1848 u116 116),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z448,Z4032,Z448,Z448⟩,(R u57 Z1235 57),Z2038,Z3473⟩,⟨⟨(R Z601 u5 5),Z4117,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,(R (R Z2327 u105 105) u125 125),Z3708⟩,⟨(R u1 Z798 1),(R u1 Z1649 1),(R u113 Z2573 113),Z3879⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3978 u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1056 u69 69),Z1892,Z3318⟩,⟨⟨Z481,Z4051,Z481,Z481⟩,Z1309,Z2124,Z3550⟩,⟨⟨(R u6 Z642 6),Z4135,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2348,Z3762⟩,⟨Z868,Z1707,(R u52 Z2655 52),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,Z882,Z1720,(R u52 Z2663 52)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3983,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),(R u6 Z1909 6),Z3327⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R (R Z1320 u89 89) u122 122),(R Z2142 u58 58),Z3570⟩,⟨⟨(R u6 Z651 6),(R Z4141 u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,(R (R Z2378 u112 112) u126 126),Z3780⟩⟩,⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z923,Z1754,Z2761⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4001,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z3380⟩,⟨⟨Z528,(R Z4075 u126 126),Z528,Z528⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),Z3611⟩,⟨⟨(R u7 Z694 7),(R Z4161 u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,Z2421,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z978,Z1799,Z2823⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4020,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u120 Z1202 120),(R u71 Z1997 71),Z3433⟩,⟨⟨Z566,(R Z4105 u112 112),Z566,Z566⟩,(R Z1401 u32 32),(R (R Z2275 u112 112) u124 124),Z3670⟩,⟨(R u71 Z732 71),(R u128 (R u96 Z1623 96) 128),(R u121 (R u113 Z2525 113) 121),Z3862⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3965,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1027 u5 5),Z1858,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,Z1275,(R u57 Z2067 57),Z3488⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,Z1440,Z2332,Z3719⟩,⟨(R u113 (R u65 Z828 65) 113),(R u65 Z1673 65),Z2594,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,Z892,Z1727,(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u71 Z308 71),Z3987,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z3335⟩,⟨⟨Z504,(R Z4061 u126 126),Z504,Z504⟩,Z1328,Z2161,Z3581⟩,⟨⟨(R u70 Z667 70),(R (R Z4146 u112 112) u127 127),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1505 u32 32),Z2383,Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3933 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z929,Z1773,(R Z2776 u56 56)⟩,⟨⟨Z368,Z4005,Z368,Z368⟩,(R u71 Z1144 71),Z1958,Z3386⟩,⟨⟨(R Z549 u44 44),Z4080,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1375,(R (R Z2217 u105 105) u123 123),Z3633⟩,⟨(R u7 Z701 7),(R Z1555 u32 32),(R (R Z2433 u112 112) u127 127),Z3825⟩⟩,⟨⟨⟨Z162,Z3950,Z162,Z162⟩,Z998,(R Z1821 u44 44),(R u120 Z2835 120)⟩,⟨⟨Z431,(R Z4024 u112 112),Z431,Z431⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z3443⟩,⟨⟨Z575,(R Z4110 u124 124),Z575,Z575⟩,(R u96 Z1406 96),(R Z2299 u61 61),Z3691⟩,⟨Z752,(R u128 (R u96 Z1629 96) 128),(R u121 (R u113 Z2532 113) 121),Z3868⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3969,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1039,(R Z1875 u5 5),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z468,Z4042,Z468,Z468⟩,Z1283,(R u57 Z2076 57),Z3500⟩,⟨⟨(R Z627 u69 69),Z4127,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),Z2339,Z3737⟩,⟨Z845,(R u113 (R u65 Z1685 65) 113),(R u113 Z2632 113),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z900,Z1736,Z2704⟩,⟨⟨(R u71 Z312 71),Z3993,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z3351⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,Z1339,(R (R Z2167 u105 105) u122 122),Z3589⟩,⟨⟨(R u70 Z674 70),(R Z4151 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,Z2389,Z3795⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3937 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z939,Z1778,(R u120 Z2791 120)⟩,⟨⟨(R u1 Z377 1),(R Z4011 u126 126),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z3413⟩,⟨⟨(R Z553 u44 44),Z4084,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1383,(R (R Z2222 u105 105) u123 123),Z3644⟩,⟨(R u71 Z714 71),(R u96 Z1563 96),(R (R Z2458 u44 44) u64 64),Z3837⟩⟩,⟨⟨⟨Z188,Z3957,Z188,Z188⟩,(R Z1002 u116 116),Z1838,(R Z2858 u127 127)⟩,⟨⟨Z440,(R Z4029 u124 124),Z440,Z440⟩,(R u57 Z1231 57),Z2016,Z3470⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R u96 Z1413 96),(R (R Z2323 u105 105) u125 125),Z3703⟩,⟨(R u96 Z777 96),Z1640,(R u52 Z2557 52),Z3876⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3975 u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1051 u69 69),Z1886,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z477,(R Z4047 u127 127),Z477,Z477⟩,(R Z1293 u58 58),(R u57 Z2083 57),Z3517⟩,⟨⟨(R u6 Z635 6),(R Z4132 u112 112),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),Z2343,Z3758⟩,⟨Z856,Z1701,(R u52 Z2649 52),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3923 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,Z1747,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3997,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z3373⟩,⟨⟨Z521,Z4070,Z521,Z521⟩,(R Z1348 u59 59),Z2181,Z3602⟩,⟨⟨Z682,(R Z4156 u126 126),Z682,Z682⟩,(R Z1532 u126 126),Z2396,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,Z1789,Z2817⟩,⟨⟨(R u1 Z386 1),Z4015,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1194 96),(R u7 Z1978 7),Z3424⟩,⟨⟨Z558,(R Z4089 u127 127),Z558,Z558⟩,Z1390,Z2264,Z3656⟩,⟨(R u71 Z726 71),(R Z1586 u127 127),(R u121 (R u113 Z2516 113) 121),Z3858⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3961,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1017,(R Z1849 u116 116),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z450,Z4033,Z450,Z450⟩,Z1269,(R u120 Z2040 120),Z3479⟩,⟨⟨(R Z602 u5 5),Z4118,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1429,(R (R Z2328 u105 105) u125 125),Z3710⟩,⟨(R u1 Z804 1),(R u1 Z1653 1),(R u113 Z2574 113),Z3880⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3979,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1057,Z1895,Z3319⟩,⟨⟨Z484,Z4052,Z484,Z484⟩,Z1312,Z2126,Z3563⟩,⟨⟨(R u6 Z644 6),(R Z4137 u124 124),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2351,Z3763⟩,⟨Z873,Z1710,(R u52 Z2656 52),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3910,(R u1 Z10 1),(R u1 Z10 1)⟩,Z884,Z1721,(R u52 Z2667 52)⟩,⟨⟨(R u71 Z301 71),Z3984,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z3328⟩,⟨⟨Z500,Z4057,Z500,Z500⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),Z3572⟩,⟨⟨(R u6 Z653 6),(R Z4142 u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,(R (R Z2379 u112 112) u126 126),Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3928,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z925,Z1760,Z2762⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4002,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z3382⟩,⟨⟨Z530,(R Z4076 u127 127),Z530,Z530⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),Z3613⟩,⟨⟨(R u7 Z695 7),(R (R Z4165 u124 124) u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,(R (R Z2429 u112 112) u127 127),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z979,(R u52 Z1802 52),Z2824⟩,⟨⟨Z421,Z4021,Z421,Z421⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1999 71),Z3434⟩,⟨⟨Z568,Z4106,Z568,Z568⟩,(R u96 Z1402 96),Z2276,Z3677⟩,⟨Z735,(R u128 (R u96 Z1626 96) 128),(R u121 (R u113 Z2528 113) 121),Z3863⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3966,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1028 u5 5),Z1860,Z3178⟩,⟨⟨Z460,Z4039,Z460,Z460⟩,Z1277,(R u57 Z2070 57),Z3489⟩,⟨⟨Z619,(R Z4124 u112 112),Z619,Z619⟩,(R Z1450 u61 61),Z2333,Z3721⟩,⟨(R u65 Z830 65),(R u113 (R u65 Z1676 65) 113),(R u52 Z2600 52),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z894,Z1730,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u71 Z309 71),Z3988,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),(R u6 Z1921 6),Z3337⟩,⟨⟨Z506,(R Z4062 u127 127),Z506,Z506⟩,Z1330,(R (R Z2164 u105 105) u122 122),Z3582⟩,⟨⟨(R u70 Z668 70),Z4147,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1508 96),Z2385,Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3934 u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z931,Z1774,(R u120 Z2780 120)⟩,⟨⟨(R u1 Z370 1),Z4006,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z3388⟩,⟨⟨(R Z550 u44 44),Z4081,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1377,(R (R Z2219 u105 105) u123 123),Z3635⟩,⟨(R u7 Z703 7),(R Z1558 u32 32),Z2439,Z3830⟩⟩,⟨⟨⟨Z163,Z3952,Z163,Z163⟩,(R Z999 u116 116),Z1830,(R u120 Z2836 120)⟩,⟨⟨Z433,Z4025,Z433,Z433⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z3445⟩,⟨⟨Z576,(R Z4111 u126 126),Z576,Z576⟩,(R u96 Z1407 96),(R Z2300 u61 61),Z3696⟩,⟨(R Z760 u32 32),(R u128 (R u96 Z1631 96) 128),Z2541,Z3873⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3970,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,Z1880,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,Z1286,(R u57 Z2078 57),Z3501⟩,⟨⟨(R Z628 u69 69),(R Z4129 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2340,Z3739⟩,⟨Z847,Z1693,(R u113 Z2633 113),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z902,Z1742,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z313 71),Z3994,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),Z1926,Z3353⟩,⟨⟨Z513,Z4067,Z513,Z513⟩,(R Z1344 u59 59),(R (R Z2168 u105 105) u122 122),Z3591⟩,⟨⟨(R u70 Z676 70),(R Z4152 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2390,Z3799⟩⟩,⟨⟨⟨Z88,(R Z3938 u127 127),Z88,Z88⟩,Z942,Z1780,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z379 1),(R Z4012 u126 126),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z3415⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,Z1384,Z2251,Z3645⟩,⟨(R u71 Z717 71),(R u96 Z1565 96),(R Z2459 u64 64),Z3840⟩⟩,⟨⟨⟨Z189,Z3958,Z189,Z189⟩,(R Z1003 u116 116),(R Z1846 u116 116),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z442,(R Z4030 u126 126),Z442,Z442⟩,(R u57 Z1232 57),Z2022,Z3471⟩,⟨⟨Z580,(R Z4115 u112 112),Z580,Z580⟩,Z1415,(R Z2324 u105 105),Z3706⟩,⟨(R Z787 u112 112),(R u1 Z1644 1),Z2560,Z3877⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3976 u126 126),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1053 u69 69),Z1889,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,(R Z1294 u58 58),Z2086,Z3519⟩,⟨⟨(R u6 Z638 6),Z4133,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),Z2345,Z3759⟩,⟨Z860,Z1704,(R u52 Z2650 52),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3924 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,Z1748,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3998,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R u70 Z1941 70),Z3375⟩,⟨⟨Z522,Z4071,Z522,Z522⟩,Z1356,Z2185,Z3606⟩,⟨⟨Z686,(R Z4157 u127 127),Z686,Z686⟩,Z1534,Z2399,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z951,Z1794,Z2819⟩,⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1196 120),(R u71 Z1988 71),Z3425⟩,⟨⟨Z560,Z4102,Z560,Z560⟩,Z1391,(R (R Z2270 u112 112) u124 124),Z3661⟩,⟨(R u71 Z727 71),(R u128 (R u96 Z1617 96) 128),(R u121 (R u113 Z2519 113) 121),Z3859⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3962,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1019,(R Z1850 u116 116),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z451,Z4034,Z451,Z451⟩,Z1270,(R u120 Z2043 120),Z3481⟩,⟨⟨Z612,(R Z4120 u124 124),Z612,Z612⟩,Z1430,Z2329,Z3713⟩,⟨(R Z814 u49 49),(R u1 Z1655 1),(R u113 Z2577 113),Z3881⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3980,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),(R Z1901 u69 69),Z3320⟩,⟨⟨Z490,Z4053,Z490,Z490⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),Z3564⟩,⟨⟨(R u6 Z647 6),(R Z4138 u126 126),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2360,Z3775⟩,⟨Z875,Z1715,(R u52 Z2657 52),Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457781 ok2457781)
