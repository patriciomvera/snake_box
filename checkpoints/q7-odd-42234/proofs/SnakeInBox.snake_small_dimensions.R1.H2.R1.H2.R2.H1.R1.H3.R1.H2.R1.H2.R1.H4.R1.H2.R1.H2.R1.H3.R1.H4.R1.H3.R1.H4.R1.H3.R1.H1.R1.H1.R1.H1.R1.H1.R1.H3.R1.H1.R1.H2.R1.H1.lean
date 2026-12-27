import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1820489 : Store4 := (node (node (node (node (node (lf 286739) (lf 140200551866543) (lf 1657386792661942320) (lf 286739)) (node (lf 14832345243) (lf 6241755205) (lf 3449251) (lf 14832345243)) (node (lf 129205167038635) (lf 990912328639266970) (lf 3441009) (lf 129205167038635)) (node (lf 828761849185206420) (lf 13355938164705535475786) (lf 139654083887216) (lf 828761849185206420))) (node (node (lf 13825851550) (lf 6644392003) (lf 1728691) (lf 13825851550)) (node (lf 12819095707) (lf 7449862223) (lf 3244315) (lf 12819095707)) (node (lf 12684992683) (lf 6376087583) (lf 3473789) (lf 12684992683)) (node (lf 12416639157) (lf 68727060930667) (lf 12416639157) (lf 12416639157))) (node (node (lf 1237015) (lf 15369609413) (lf 1711436585126035516) (lf 1237015)) (node (lf 11476983971) (lf 1728595) (lf 3391803) (lf 11476983971)) (node (lf 11745452199) (lf 6778806307) (lf 2064508) (lf 11745452199)) (node (lf 855787295844221098) (lf 139104127639725) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 102814874558611) (lf 1663051) (lf 140203773386943) (lf 102814874558611)) (node (lf 125356406571173) (lf 14765555860) (lf 3318163) (lf 125356406571173)) (node (lf 12550840499) (lf 128108474425541) (lf 128655343566906) (lf 12550840499)) (node (lf 139100906021045) (lf 7584210991) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1597603) (lf 860289795624386718) (lf 141303419314353) (lf 1597603)) (node (lf 12684861589) (lf 14832738507) (lf 3178765) (lf 12684861589)) (node (lf 129205167022243) (lf 6241869853) (lf 3391859) (lf 129205167022243)) (node (lf 11437260579666835947558) (lf 130307900334251) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 10134659219) (lf 13624729795) (lf 17114783927) (lf 10134659219)) (node (lf 14966841503) (lf 16040730831) (lf 3309861) (lf 14966841503)) (node (lf 15906218149) (lf 8523604059) (lf 3408255) (lf 15906218149)) (node (lf 11584834534455804051498) (lf 62129722662989) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 12416360585) (lf 581699) (lf 140754468831452) (lf 12416360585)) (node (lf 8338730055520019054755) (lf 6107586627) (lf 3408193) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 7181459523) (lf 119858847760436) (lf 16040452263)) (node (lf 855786745484361882) (lf 139104127590573) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 120409073868947) (lf 120410416455883) (lf 1148553160883421374) (lf 120409073868947)) (node (lf 1324087980348203042) (lf 1794139) (lf 3391845) (lf 1324087980348203042)) (node (lf 12282388643) (lf 1062977070778040516) (lf 125358956118106) (lf 12282388643)) (node (lf 139100905971869) (lf 132507192090799) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1679517) (lf 1144019320927797406) (lf 9445818464107209818288) (lf 1679517)) (node (lf 1302559) (lf 15906480325) (lf 3293453) (lf 1302559)) (node (lf 3020251173) (lf 16980353243) (lf 3252619) (lf 3020251173)) (node (lf 105015777091735) (lf 129207851638955) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 1220629) (lf 8338874188302428700867) (lf 140753999036600) (lf 1220629)) (node (lf 2617548835) (lf 14966972615) (lf 3309867) (lf 2617548835)) (node (lf 3288719403) (lf 122610177917086) (lf 3539327) (lf 3288719403)) (node (lf 105016045559963) (lf 132507057873125) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 1269787) (lf 15637995717) (lf 2089087) (lf 1269787)) (node (lf 1315079681447600162) (lf 1728659) (lf 3178821) (lf 1315079681447600162)) (node (lf 11879694508) (lf 15772442819) (lf 138550545711156) (lf 11879694508)) (node (lf 68723570860085) (lf 9298240007368015970476) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 2214830107) (lf 129207314784459) (lf 141304291885296) (lf 2214830107)) (node (lf 12215238823) (lf 12765570287405265141786) (lf 3408231) (lf 12215238823)) (node (lf 6863008549520194945170) (lf 7449894951) (lf 128658162139236) (lf 6863008549520194945170)) (node (lf 1135011022027194524) (lf 140203773485231) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 148439304618014) (lf 1597507) (lf 2023635) (lf 148439304618014)) (node (lf 2080595991) (lf 5436465223) (lf 3178773) (lf 2080595991)) (node (lf 4094009381) (lf 1135028616763637916) (lf 3375485) (lf 4094009381)) (node (lf 9076626847213796245654) (lf 1062978719843958954) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 12147925139) (lf 15369543875) (lf 2072701) (lf 12147925139)) (node (lf 6644097059) (lf 1712209) (lf 3359031) (lf 6644097059)) (node (lf 7449468971) (lf 1585318752055590944) (lf 1785946) (lf 7449468971)) (node (lf 105015911276715) (lf 139104127639781) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 10404224882845128286226) (lf 127557309087940) (lf 1720444884026638398) (lf 10404224882845128286226)) (node (lf 125906229502117) (lf 14765670596) (lf 3424599) (lf 125906229502117)) (node (lf 3959857203) (lf 1603340847750594628) (lf 128655075131446) (lf 3959857203)) (node (lf 8389107765) (lf 69826572574827) (lf 8389107765) (lf 8389107765))) (node (node (lf 6241361941) (lf 981897982156300482) (lf 3219847) (lf 6241361941)) (node (lf 102816082665643) (lf 122610245001371) (lf 3391851) (lf 102816082665643)) (node (lf 11363464594523139899412) (lf 196819158614054) (lf 131957099724906) (lf 11363464594523139899412)) (node (lf 8523341879) (lf 1144046262788145326) (lf 8523341879) (lf 8523341879))))) (node (node (node (node (lf 141841429446674) (lf 140200551866527) (lf 132507192107241) (lf 141841429446674)) (node (lf 10805813397) (lf 7315628109) (lf 3482023) (lf 10805813397)) (node (lf 102816082649251) (lf 999919527894007962) (lf 3457393) (lf 102816082649251)) (node (lf 846776247694688404) (lf 13355938164705535475754) (lf 139654889193596) (lf 846776247694688404))) (node (node (lf 1543675923) (lf 13356277955) (lf 135255098540210) (lf 1543675923)) (node (lf 14966579355) (lf 14027448523) (lf 3277083) (lf 14966579355)) (node (lf 15906218155) (lf 1040479) (lf 3539325) (lf 15906218155)) (node (lf 1515703) (lf 62129722712109) (lf 1515703) (lf 1515703))) (node (node (lf 3691175955) (lf 1876165) (lf 141304224653533) (lf 3691175955)) (node (lf 12013854883) (lf 745555) (lf 3522875) (lf 12013854883)) (node (lf 12819226795) (lf 876643) (lf 2080894) (lf 12819226795)) (node (lf 855787295844221082) (lf 139104396091597) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 120409073885339) (lf 58829979639883) (lf 1153061708850118878) (lf 120409073885339)) (node (lf 1368103) (lf 680007) (lf 3490145) (lf 1368103)) (node (lf 12148170915) (lf 128108474425509) (lf 131953878499386) (lf 12148170915)) (node (lf 139100906021037) (lf 8523735147) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13020446866) (lf 1144019321196298414) (lf 9445818464107210014928) (lf 13020446866)) (node (lf 14832345237) (lf 15906480331) (lf 3195149) (lf 14832345237)) (node (lf 837765199746654370) (lf 8389369933) (lf 3424627) (lf 837765199746654370)) (node (lf 11437260579666835947542) (lf 130307900137643) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 10403094675) (lf 14161600707) (lf 16577798329) (lf 10403094675)) (node (lf 270365) (lf 13893198023) (lf 3211559) (lf 270365)) (node (lf 15906349229) (lf 140202699612367) (lf 3441023) (lf 15906349229)) (node (lf 11584834534455804051482) (lf 62129722662957) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 87970997764232) (lf 647239) (lf 140754468831420) (lf 87970997764232)) (node (lf 1351717) (lf 6107586579) (lf 3440961) (lf 1351717)) (node (lf 16040583343) (lf 15772459235) (lf 125356405981236) (lf 16040583343)) (node (lf 1548349) (lf 9298240007368016167116) (lf 1548349) (lf 1548349))) (node (node (lf 837756402579759250) (lf 129206509478091) (lf 17249067261) (lf 837756402579759250)) (node (lf 100617059360931) (lf 12765570287955625001034) (lf 3424613) (lf 100617059360931)) (node (lf 12282388627) (lf 1062977070778040484) (lf 131956025983066) (lf 12282388627)) (node (lf 1135011022429913260) (lf 140203907735759) (lf 1135011022429913260) (lf 1135011022429913260)))) (node (node (node (lf 1679533) (lf 4228358193) (lf 9445818463007429755056) (lf 1679533)) (node (lf 2214846491) (lf 15906611405) (lf 3326221) (lf 2214846491)) (node (lf 7315234859) (lf 14832853149) (lf 3449251) (lf 7315234859)) (node (lf 105015642742935) (lf 1071986469458690250) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 151734483853330) (lf 1613893) (lf 17181884600) (lf 151734483853330)) (node (lf 2885984291) (lf 16040714439) (lf 3326251) (lf 2885984291)) (node (lf 3288719399) (lf 139652943790238) (lf 1474612) (lf 3288719399)) (node (lf 103916399648939) (lf 139104396091627) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 50031738724379) (lf 15638077637) (lf 210015244632158) (lf 50031738724379)) (node (lf 1315106069726666786) (lf 14698569923) (lf 3342661) (lf 1315106069726666786)) (node (lf 16107577518) (lf 15772442787) (lf 139650057355316) (lf 16107577518)) (node (lf 68723570860077) (lf 9298240007367613317292) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 1946378261) (lf 120410416439491) (lf 3162371) (lf 1946378261)) (node (lf 1400875) (lf 122610379350219) (lf 3424615) (lf 1400875)) (node (lf 11363464596172608782372) (lf 6644359207) (lf 131956697071716) (lf 11363464596172608782372)) (node (lf 1564735) (lf 1144046262788374734) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1433759) (lf 4765294659) (lf 2023603) (lf 1433759)) (node (lf 10805829783) (lf 6376005711) (lf 3227925) (lf 10805829783)) (node (lf 7315365933) (lf 1826911) (lf 3391869) (lf 7315365933)) (node (lf 9076653868811560468630) (lf 1071985919098699946) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1286293) (lf 13758931139) (lf 208915598770268) (lf 1286293)) (node (lf 3422904355) (lf 7583965261) (lf 3408183) (lf 3422904355)) (node (lf 11879702695) (lf 1859683) (lf 1867876) (lf 11879702695)) (node (lf 105015911276699) (lf 130307900350669) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 10404368998033204142098) (lf 114362498449544) (lf 1720444884026638398) (lf 10404368998033204142098)) (node (lf 98967590576290) (lf 14765670548) (lf 3359067) (lf 98967590576290)) (node (lf 3959873587) (lf 1603340847750594596) (lf 131953610063926) (lf 3959873587)) (node (lf 68723570810909) (lf 62129856929839) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 6241624093) (lf 1053955576194228418) (lf 3227907) (lf 6241624093)) (node (lf 129204361732267) (lf 999920078253867210) (lf 3457387) (lf 129204361732267)) (node (lf 103915996881045) (lf 16175145189) (lf 138554169589866) (lf 103915996881045)) (node (lf 105015911309487) (lf 1144045712696787118) (lf 105015911309487) (lf 105015911309487))))) (node (node (node (node (lf 1335443) (lf 140200551833775) (lf 141303419363565) (lf 1335443)) (node (lf 12684894365) (lf 14027432139) (lf 3547567) (lf 12684894365)) (node (lf 129204361715875) (lf 1810525) (lf 3482023) (lf 129204361715875)) (node (lf 846777897163456660) (lf 131407546245323) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1812111379) (lf 13624713411) (lf 2089207) (lf 1812111379)) (node (lf 12819095703) (lf 14027448519) (lf 3178789) (lf 12819095703)) (node (lf 12685025453) (lf 8523604047) (lf 3359103) (lf 12685025453)) (node (lf 1515701) (lf 68726792478821) (lf 1515701) (lf 1515701))) (node (node (lf 3691241495) (lf 15369609413) (lf 141304224653501) (lf 3691241495)) (node (lf 15235080355) (lf 680003) (lf 3350935) (lf 15235080355)) (node (lf 16040452267) (lf 811075) (lf 100067638165556) (lf 16040452267)) (node (lf 855787295844155546) (lf 139104396091565) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 102815008776339) (lf 58829979607107) (lf 1153061708850118846) (lf 102815008776339)) (node (lf 3691307043) (lf 679959) (lf 3514795) (lf 3691307043)) (node (lf 12148170899) (lf 130307766132933) (lf 138550948364346) (lf 12148170899)) (node (lf 139100906021021) (lf 140203907735787) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 147339658756124) (lf 1144019321196298398) (lf 9445818464107210014896) (lf 147339658756124)) (node (lf 14832607389) (lf 14832771277) (lf 3244301) (lf 14832607389)) (node (lf 1053937981860438178) (lf 8389369885) (lf 3473779) (lf 1053937981860438178)) (node (lf 11437260579116744491030) (lf 131407411962027) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 10403111059) (lf 15235342531) (lf 17248886969) (lf 10403111059)) (node (lf 10805821596) (lf 14966972619) (lf 3309863) (lf 10805821596)) (node (lf 8707709976289488486564) (lf 140202699612319) (lf 3473791) (lf 8707709976289488486564)) (node (lf 105016045559987) (lf 68727060930637) (lf 105016045559987) (lf 105016045559987))) (node (node (lf 101165137297544) (lf 13893165251) (lf 140754468700348) (lf 101165137297544)) (node (lf 55528894275619) (lf 1794259) (lf 3522881) (lf 55528894275619)) (node (lf 7583703087) (lf 15369789635) (lf 128654940913716) (lf 7583703087)) (node (lf 4094124085) (lf 9298240007368016167084) (lf 4094124085) (lf 4094124085))) (node (node (lf 981871590655615122) (lf 120410282221763) (lf 17249067249) (lf 981871590655615122)) (node (lf 11678310562) (lf 12765570287955625000986) (lf 3457381) (lf 11678310562)) (node (lf 12550824099) (lf 1044961022799544484) (lf 138553095848026) (lf 12550824099)) (node (lf 1135011022429913244) (lf 140203907735727) (lf 1135011022429913244) (lf 1135011022429913244)))) (node (node (node (lf 13691617436) (lf 1441185969646010416) (lf 203416228479026) (lf 13691617436)) (node (lf 4228128799) (lf 1695823) (lf 3162383) (lf 4228128799)) (node (lf 3288703013) (lf 16980353229) (lf 3187075) (lf 3288703013)) (node (lf 9076653869361651925158) (lf 1071986469458690218) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1220755) (lf 178125984538690) (lf 16510681272) (lf 1220755)) (node (lf 2886000675) (lf 16040845519) (lf 3391797) (lf 2886000675)) (node (lf 7449485359) (lf 139652943691934) (lf 1490998) (lf 7449485359)) (node (lf 103916399648923) (lf 132507057873101) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 50031738740763) (lf 14027366537) (lf 210015244632126) (lf 50031738740763)) (node (lf 99517413499043) (lf 14698569875) (lf 3162443) (lf 99517413499043)) (node (lf 1466419) (lf 1053967672365564066) (lf 102266795671606) (lf 1466419)) (node (lf 4094074925) (lf 1957999) (lf 4094074925) (lf 4094074925))) (node (node (lf 4093878299) (lf 129207314800843) (lf 3187075) (lf 4093878299)) (node (lf 10994520702001000833058) (lf 122610379350171) (lf 3457383) (lf 10994520702001000833058)) (node (lf 11363464596172608782356) (lf 196819964149830) (lf 138553766936676) (lf 11363464596172608782356)) (node (lf 4228341815) (lf 1144046262788374702) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1695903) (lf 5033730115) (lf 1859795) (lf 1695903)) (node (lf 12819112095) (lf 5302214727) (lf 3277077) (lf 12819112095)) (node (lf 11879686315) (lf 778331) (lf 3416479) (lf 11879686315)) (node (lf 1515577) (lf 1941613) (lf 1515577) (lf 1515577))) (node (node (lf 1482901) (lf 15369543875) (lf 208915598770236) (lf 1482901)) (node (lf 11476967587) (lf 16174948559) (lf 3424567) (lf 11476967587)) (node (lf 12819243183) (lf 827491) (lf 1917034) (lf 12819243183)) (node (lf 105015911211163) (lf 130307900350637) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 102815008792731) (lf 127556637982856) (lf 141304358887647) (lf 102815008792731)) (node (lf 125355869642914) (lf 14094467220) (lf 3391835) (lf 125355869642914)) (node (lf 3691405347) (lf 1603340847750348836) (lf 139650191573046) (lf 3691405347)) (node (lf 103916399665325) (lf 8523751535) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 10537361557) (lf 1679437) (lf 3260675) (lf 10537361557)) (node (lf 102815948431523) (lf 999920078253867162) (lf 3285391) (lf 102815948431523)) (node (lf 846777897163571364) (lf 1908965) (lf 139653681234026) (lf 846777897163571364)) (node (lf 105015911309471) (lf 1657386792662171728) (lf 105015911309471) (lf 105015911309471))))) (node (node (node (node (lf 1597587) (lf 140200551833759) (lf 141303419347177) (lf 1597587)) (node (lf 14832378013) (lf 13758980293) (lf 3383707) (lf 14832378013)) (node (lf 129205167055019) (lf 8389369947) (lf 3359091) (lf 129205167055019)) (node (lf 1499191) (lf 131407546245291) (lf 1499191) (lf 1499191))) (node (node (lf 1812127763) (lf 15235326147) (lf 2023607) (lf 1812127763)) (node (lf 14966579351) (lf 14966989007) (lf 3227941) (lf 14966579351)) (node (lf 12684992677) (lf 8523603999) (lf 3383707) (lf 12684992677)) (node (lf 1531963) (lf 68727060930661) (lf 1531963) (lf 1531963))) (node (node (lf 100066162565266) (lf 1630279) (lf 141304224522429) (lf 100066162565266)) (node (lf 12013887651) (lf 679955) (lf 3375425) (lf 12013887651)) (node (lf 12819226791) (lf 811043) (lf 102266661453876) (lf 12819226791)) (node (lf 846779546229620890) (lf 139104127590605) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 120409073901723) (lf 12175256455500821782594) (lf 1153061708849987774) (lf 120409073901723)) (node (lf 3691372583) (lf 1540282755110715414) (lf 3375461) (lf 3691372583)) (node (lf 12550856883) (lf 128108474179749) (lf 139650460008506) (lf 12550856883)) (node (lf 139100905971885) (lf 132507192090831) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1417373) (lf 1144019321196232862) (lf 8892402629997261095088) (lf 1417373)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 3260685) (lf 8117414157133615939732)) (node (lf 3288703019) (lf 14832853197) (lf 3506547) (lf 3288703019)) (node (lf 105015777091751) (lf 131407411765419) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 7748434236364146507923) (lf 15235375299) (lf 17181884648) (lf 7748434236364146507923)) (node (lf 1335331) (lf 16040714443) (lf 3162411) (lf 1335331)) (node (lf 1433647) (lf 139652943790286) (lf 3506559) (lf 1433647)) (node (lf 105016045559979) (lf 68727060930605) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 101165808386184) (lf 13826056386) (lf 139104060407996) (lf 101165808386184)) (node (lf 55528894341157) (lf 1728707) (lf 3547567) (lf 55528894341157)) (node (lf 7583703085) (lf 15369789603) (lf 131953475846196) (lf 7583703085)) (node (lf 8389107771) (lf 8855504637150434525356) (lf 8389107771) (lf 8389107771))) (node (node (lf 981886983818403986) (lf 129206375243971) (lf 17249050865) (lf 981886983818403986)) (node (lf 12215181474) (lf 12765570287955624935450) (lf 3359079) (lf 12215181474)) (node (lf 12550824083) (lf 1062975421309026468) (lf 139652607492186) (lf 12550824083)) (node (lf 1135011022429847708) (lf 140203773485263) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 385055) (lf 1441185969646010400) (lf 2023651) (lf 385055)) (node (lf 6375612447) (lf 5436465227) (lf 3211535) (lf 6375612447)) (node (lf 7315267629) (lf 16980353181) (lf 3219847) (lf 7315267629)) (node (lf 9076653869361651925142) (lf 1071986469458493610) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 10537312403) (lf 1614019) (lf 17181769912) (lf 10537312403)) (node (lf 3422871587) (lf 8781650092566125297862) (lf 3424565) (lf 3422871587)) (node (lf 3154468903) (lf 778333) (lf 1523770) (lf 3154468903)) (node (lf 103916399583387) (lf 132507057873069) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 50031738707987) (lf 15637979273) (lf 210015244501054) (lf 50031738707987)) (node (lf 125906229436579) (lf 14832672917) (lf 3342667) (lf 125906229436579)) (node (lf 3691421747) (lf 1876069) (lf 119858981978166) (lf 3691421747)) (node (lf 4094074909) (lf 7584211051) (lf 4094074909) (lf 4094074909))) (node (node (lf 6241394717) (lf 129207314768067) (lf 3195139) (lf 6241394717)) (node (lf 10994736874783114616866) (lf 121510733373595) (lf 3359083) (lf 10994736874783114616866)) (node (lf 11363446580124630417428) (lf 196819964149798) (lf 139653278580836) (lf 11363446580124630417428)) (node (lf 8523341883) (lf 1080995317913600174) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1695919) (lf 5570601027) (lf 1859763) (lf 1695919)) (node (lf 10671579287) (lf 6375989319) (lf 3195163) (lf 10671579287)) (node (lf 11611234469) (lf 8523604059) (lf 3441021) (lf 11611234469)) (node (lf 3825655861) (lf 62129722712165) (lf 3825655861) (lf 3825655861))) (node (node (lf 12147990677) (lf 1679557) (lf 208915598639164) (lf 12147990677)) (node (lf 15235063971) (lf 131955422773452) (lf 3359035) (lf 15235063971)) (node (lf 16040468655) (lf 7181475939) (lf 1966192) (lf 16040468655)) (node (lf 102816351084699) (lf 139104127639757) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 120407194837147) (lf 127557309071496) (lf 141304358756543) (lf 120407194837147)) (node (lf 125356406513826) (lf 120960373522580) (lf 3490139) (lf 125356406513826)) (node (lf 12282405043) (lf 130307766132963) (lf 125356808634426) (lf 12282405043)) (node (lf 103916399665309) (lf 7584211023) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 12684861595) (lf 5167996997) (lf 3293443) (lf 12684861595)) (node (lf 129204227498147) (lf 999920078253801626) (lf 3408241) (lf 129204227498147)) (node (lf 846777897163571348) (lf 1974505) (lf 138554572243056) (lf 846777897163571348)) (node (lf 140200551866551) (lf 1657386792662171696) (lf 140200551866551) (lf 140200551866551))))))
set_option maxRecDepth 524288 in
private def p1820489 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129c25884a301a6016c2fd801701ed04e631d815903a20c9c19283370a3e146425b84bf0a4a05d40d581a908aa009409c4675855a032c19a80c9003603c231dc15903a218ea19bc33709dd18ee0ed851f0a3212dc25f863a8ce70b3416d467184860b62337c4f5091d19b60fa855c8cc70df421740ff86a603fc1ca463b82ea01cc0d543a987520aec1fe449d893a18ec2a044978a62121429484c10a5612dc0ac81f7039a198a09cc139092d0836226820d089118ee0d385a68c670ab425245a786221134224812b059a18ec3358089002a169c180802b0c6519ae166831105b50d261a4866985921372333c36d06d204a406d46658c6e112224ec49d0a82090c1be842f082e10641b6836901160f1c2f4466382ea06ac10b8071004a024c24dc05b0066126c250449d893a14ea330c3430ae1194e1f18570893b1964329853888fb00cc23e849c8ca70b0c330833d0cbe154c2a2865302b6196a330c2c302b2150c19e84dd0a52194a32fc427034610ca32ec42508cd196e26e85288cb30c8c18e856e81f703ec1cb43cd82120f3232bc41905ae08941804655876a0e4a158c2b1049d17f61a185fc8ca707dc22b45cf8b9e15f41d285768ca30f5c1c04633814601aa2e7c57d0b9e15da316c33d074a0d622e7c33f06b1144e2898579074a15ca293c01b07f1147615a83f900360cd2199c35302c6108a197c333003a0cba28ac2cf06a2108a289c3a1074e15c2288c08b06320b62045c2dd01160b62287c16505a2108a27ec30f09f9142e112823b0a151396002816509c914362e7843c8a170e4c26283d2823f02f408f44fd85e60c4c262801489cb00e4270c18102fe049c06e44df86fa10d2262c39302460e6a08fc11f01b50036262800c89671314259400389c2000a23fc4fd08fd11f627e847c88f7144423d44a78a22129a24dc511093512be28a84ae8927144c24944dd8a3a18ca26dc51d09b9130628e84c0899f149c26d44c3899e130a266c4e509bd105628784148927142c20a448f8a1a1052006c49300191236246800c88ff123c006400388fe000a23ec47d000511ee23d800282630b54266410f821e04c2252c2870c5911ce19e8345068e000c06984730a2a12922dac01303e1142628e85090b690aa620682a90825141613a82b689f7141427d44b78a2612da27cc51d09f1193e05181c2876b0ed41db8014892b0efc225430d8202070200cc4950031076e18681db087d124600684e1092111de23b80028baf175c0e040c3818603040e0464d860e10ea325c5e30879192608f81c08c8f05040e4464581ca0d1c1bb464382020712320c109038118fe0b081c08c7b146c27f43cd8392070403f859e87970f2c00983cc879f004400783ce8c770b34188844d041b17c417d812b00fe169c00a420b841a006c1054639828a043231bc317062a005231ac1cf0ac118ce28484148c630fb410084648c5f05640ab8554892b145424a462d844a09ea315c089078518a604482da8c4f05640b94625884a11b42174487890e0dd2275c51309d518860ab858b033e1882311c0bf06a9188628f84bd0315187e1c881c88c3b059c211461b82c21762281c5050a050dee1bd83c489c7139427144cd800e01a426644ef83a210fa243c4ef090e146421d46198bc610fa30bc43b0bc6114a30ac3d706860dd2309c15702e51846018823305b913ce1c681c8890313cc240852b08a5183e1ce83588c1b07e42ee81890a5612f628984bc8c1714ac304c51309e517e62fc81890a12147425d4507890e141c20a45c5884e1712303c3d908a5133613d8302890b1214266460587c60dd2301c32308a518062c485fa8bff056c0c545898b1213aa2fec3e306ed17ee1d2843c8bf3056c20a45f7867e145e1cf83588957000c25584778a2e11da245c48b003117d60ab818a8b37073410b447588ea166a2f9c3a50875162e0ec843e83db0d642c584ea83d707b400781ea8be30b3417e45ef889a112c2f6c317078517ae20e82dc8bd304a400a45e7834a10ca2f2c43b0bc7149428c45e187ca16a22efc3230bbb07e422b44d98a2613622edc127030117661a584228baf107c1ca45d580d20c0a2e9c52509cd17461ce843c878b090c1b443c387860f122e7c589096d173619e83748b970cf41ee83768b93059c0ff81c28b8f0c8c22b45c5834210ca25ac51d096913a628e84e8878b0f1400a45c387ba1152263c23f05b112e625c8527098d127e22b82a108a9125e00c805b092e145c24f45c1874e16ba2dfc42702be06840cb45bd839e10fa2ddc275060516e61e480148a37147428d45258a4e14922dbc307087d12fe24384be8b6b0d0c20a45b38a4e13ba2d8c28f002916be19e835a8b5b023418c828905260e622d3c2890b4d04c609880f489ab135428a84d08b570cfc1cf838289ef149c27b45a9884a11b423145a7851611222c8c421036a0bf2022c0450086164227ac50509e916960e180a905f913b603482fc8907120c27645a381b60dba2d0c1e5077d167e1ca839b02560a2c00a448b892e11e60068479091516761eb83768b3711cc001459986a209dc1cc44898006003423985150911165e29384b8877f0f041df80148b2b0e9c2c9c1d90879164607280e70b1f000c00c84770a2e125a2c6c4970031162e21d85898902147a2c3c227044a0e4a2c2c03d05b9) (ReplayFast.packedGroup 6 0x18c17d842304d20abc05f81d308c5195632a82690da5195617f81b1089d193e00a82710ca91896052809f039117f616986868b370d0c33744cb859a129c25283008813006c00e83f6880f028c0b381c90c9e048408643eb83a21a5c0d5c3250355089e11382d886e304f4208430d87de11a20bec51b0c99036606c817d06dd0a0e0ff846883ab18c423283eb0041074e00f801d002a01b413a81d302a60f2c09641d38812101c0964117859a02562f882fb00c609c400a407983f20dc41a2807880ef0764265851f0a56166c10b85930b16045c04a807703a506260f1830c816f0dfc312407983b2067c0ab84550a5614a429884b7097a146c24281890316162c2c9811502ea02dc03c828303a912061f184810bf9041608280208da7113c368c1e50d9f078c00a46cd889a11240f281108d97007429346c980da005405081e30d8f03f40e046c586260c3c00a4085807a0214043849708420b6a361c4650cf6066a1e8c63707a11b0620e829105260b7a35fc1f90b011af620b84190bd107be093808d03dd0616095812903091aee1df83948a9b02042a6464f8152193a22cc4590c160dda085c393072e0d4c0a1810a8bd3090c338836906da022c14985e884530aac11482788d5305b4005454d813e1aa21d0c3a10a991ae6103820500411ade1f584628bc710ec2f185dc8d6b01ec2a746b38bc60a82358c127038115162a3815b0a891abe144827a8d5b067c29a46ab814a0822354c02d00d51a9e19e835885470cf40f6428585460a1415f466f8cde1852352c08903e119f60e480c101d919ee0a4802087eb01f400a43f387e6007c1fa450b844e142a19fc33f0cf918161a18604843b0d4c33d4119843a046211ac16704691a8e21285428d43109c34fc1a309bd184e0cf86128d3b05b4211469b8852059c0ff81948d330744260469783a210f234ac51b0b251a4e08483948bff07d42ff435b846e0b62058c34101620d6a255c4ab01d11a4611983588d1f186422a4377867a0dda068c15f01a11a3618385e5063e1772345c3b30891142e11e850a8917053424543af875e053c1ff468985a6108a276c2d509d90a860e7843c85370a6c15083fc8d0f09dc17d4685845a093a341c069038d07b61d381ec82e705cc10b468180d20c0233fc03d05b519f61cf8380899313240cc467b82120e620bec18102fa022433d41dd83ba077c00a467b8256005233cc16d0cef05bc0054675899a14ba32bc293011a005224fc161092d04d60f1844a812b115424f8095026a1632253c2cd094e17c2115c25f04560972245c14f091518ee04680810389189e19484528c0f0a1c13c40dd81ba060a301c1d90881132626481968bef0bec15a8392812f0fbc1958468812b025404b84568993051c0764215829203b20b9c51b099102de05b80b102e507560118488822b07540b98115042917ae08381c88ba7052c10845b9820e08040e4459b83b2085204dc19f03ea166a023c09b008d16c60ba84b70a3e162a2cec417085d163e16682de8a470874133450d820e0e52283c1f90311130e05480a30389130628681748963013c026809b015912a62838518894f0ab418043bd877a0eec00a44a3834a125e01e817e845708ac152824e89230924125858e83d3079c0f480148907112c22481e703d216c223fc5a70622113422481e303ca0a4400a43c780c60c02140c2c3092504de20d81c3039204840f840f5838604840e440b5826e02d407a423583fe070208cc27f0469044e089835881a306840ca407b87ba180c19e83a70a5614a427586090a3616bc1ac85cb087610f408c80b1050201ec24884a90b2603421a4c3430b390cde28c84cf05d50c96261852283b70f7422941798bee174c30341138906123a088c3c70b71034e0b48336800314cc000854280b70df412185eb06d9014e18882d8802f12dc0ba400180a610e400b81a703ee0c94000853f03d6171c29c82cd03a205642958529092e12dc28d84c1033a067c277843d035606a429a8305073a0144079842705b60b6421a8031007610240bc80cb025a0054143830080030c942e18539059a07440ac852b0a5212dc28d84c109de076c21e81ab0352044c182830b073a0e841d3805101e6123423f853d0a76129c251834b072a17c418082af0222016c000802501a605e2088c091066903de1668658816700c40594053864615040fb815908ae14ac29484b7069214e402984b10a69014e0ac81cd03ee13040d5805700a606a40cf860d0c4e05d409b80b5022203da258c4270346137c29d833d058613721a4c159039a07dc29484c10356014417482cd0622125c18082fd05b60b640cf8225055a00d425285350016109c2fd40f7806612642578475069203da23cc47905f50c2618484b08bf705a425fc353084512c602982ec893b136c178447981460c0219bc0eb03290c9e03e82de83a70a0c23c4017802e14ca089c1d3087a044c0d440178a86005c24e853903ee0c96183831f09de04e62f18456802f005c2a140b3860a0b6a00bc2e902b212740e881f7002e067419184570a5614a425b851b098213bc0d581a9060a014407982cd08660b6c16c84170836109c32b8031006a17c4180800b0cea05e200bc15903a218ec09c84570a5614a425b851b0982189c0ba84ef035606a408880b3004a0c2c246849108fe)) (q (ReplayFast.packedGroup 6 0x13bc21e442b85f60bf4143806300290d760f1844e84a703f406442098d7e156a085c109039100e607f802f02c200e414782d70d8a0774324810a80730b3416d80ff005e00e401f8161047e077400a86c70015074e300862c81ff013407f817f800214da07fc0ff0622113c0f48287059a094a07fc37f009a0df41ae804d01fe0b5c36281d3083610ac104812702fd074e23885e681ff0b3416d8191047e0b3416d803f002a00e402681d30016147407f42a380521322104c41b085606020c8c2cd0412132c252801d07010136026846b0b4d01362a0837d06fe013411985370a7e14cc29d833d074e0642026c54104660134182853f054614ea270c15f03421bac21180bf09c101361668425009a0b6c2a7c3330dcd15161f880208a4f10fc282c1cf03b2151a272c02d00150e861d0854e88c319b42b3410584ea17da07dc105072a19ec07d40298052002a134c393028a0e620e9c2fb04ea0b6c379852703a506461ac85890d2d01360c884cb009a0b6a129c2090cd509460fc855484130bec026830083a70bf41fa802b01fe002a0e8c62f0a8901360518380808f013c2728047009906a62bb857d0b0609a42c485f283230bec379801d094904c6230843f0be618d2065c3dd07c615e2017c2370262032c1bf802f060a07cc12882cd06221b141298101032206a420f835303a20bdc0e381cb0a82150c30c858083a30e5c0a586f5056a175400541918402080c0e880208263032c1bf802f03a60d841b382cd0d8a083c0c8861d042200bc065828f06fe074c1b08367059a1b140988191840210940a981910845074e065837f005e0c1411982cd06221b1432981d304121504130843b09df195428f852109d613ec1ac85710ca215ca0e9c6550ca607cc0e94209840210940a984ef0412188c211420982c20822277c19108460d5407e8687025a0cac0d88302827b050c09e812c83a7074c340857f0b0614a42e1432582020e62107c0a90ded04c600f801b0dc20cd4098800a841305b406f4207883e0d4c2af41d186560fbc282410b82c2042a0d4c56302020e541cc827507f106460dc81ad025900be121802e82d7052c23140fb8192002a017c191019600bc17980fb0152083c05486f8805f064406582cd05ae0c44362823703520dfc105802f02d6052c107416b81fe083c213856301f6002c36d8564805f007400d802f07f203fa017c0a50142002c0b5802e8353032c0c8823705ae094c12b8251040e06a40a582090d56027402541a9884a1b141888313059a0c140f980ff08c610b42e280a50142002c01784e5083e05541ca80f30a8214cc29b81d109de0c940d445c5815a013a2b2c41f05ee00ba2afc02f0015081e10382050abe0fbc010455f8a0a0082230c5bd0abd0dc60a58370832306440658311060a07cc119837f08c2082c2b0c4710b89118600085610abe15941d281d28323032c1888305032202a422f84610656094c0108655027a104411985410ca610ec377c51f09d60d6429d4191859a1bdc06582d70626095c3778209015a0642340c6530d011bde00e80a1094a0c0a377c0cb04ae0b5c18982cd003e006c25280ad060601ac016804a83a7195421d851f0a3213ac292826906b2074a340c4e90a3610ec289410b83ba060a065c6dd0216032c37b86810ddd1be619580208def032c36e810b003e080419a46e389da002a065c0cb0dc6042c2fec4ed0bfa002a37ac37f07f1042e121810a8dcb028400582d505f9042e08586dd059a008437284a68ddf032c37746f3859a1b9417e410b81961b8c36e82cd003e052c07d858704e2002c16d83810be20cd401c813d0286117c22480df0de503ee0a580fb02151bb627686ed05f51a0601082ad05aa1a021f5c15907d51bce01c803703d604b400a41918096064402746f1803e0822371c6e30196132c03486ef846e002a376c22500151bae0af81808dd30c8c0bc46e78072002a372c38105b51b8e26580a1070219ca28bc51706021b56034800a8c3b109c30e438180560e022e7c2d30a2f0b5400545138aea15ec28b857e887b144c21e43d9803e0cd2134c5cf0b05032e06586dd00420f6437086d504d11b861a78367020509a61ec80cb0dba008410084cb0362113c16684a505f60c6c0f9823304d11b7e0ec854a84d315042a184570a7614ac275826887b3032c36e83d900411b7605480a10be11b6e0c884710865194e28986530ae90f661ec86d586a6158a1ecc01b059a00141ec84ca820705b40a3810301911a1e10082030041194e2bd839f0afd160622b845507ba16022b1c14b02860e5217fc0a901420bfa1ecc38105b50d761ae80010ace157c03d8562870301f4035435d80021592065c0cb003a0014253806b00fa19ca065c37f019509a6316853c83a7194c22a40cb82da007c25382cd037a032c1a783670d0e108a065c4a70362113c03181bd03a608cc134831b055a087411f80150daa032c2a0853f0a26150c0ed852b09d60d7429d4269859a129c0d8844f00c606f40e9823305f609841348275002a1b5406585410dae14fc32a85130a86076c295852909d613e41ae857107b20e0236cc3230b051b5e19185428b030c8c2c046d5803e054c09644818b0212042bc4687884e19be07880c88cc312042b84655867a19820e9c37d06561954212816d000a129c16681bd0362) (q (ReplayFast.packedGroup 6 0xbd415f825b048e0ac40048171038a072c29d84410a3e18242e645858d0a13841e5802f036e096c00982be86cb10bc166866b05ba1614166842f06ca0b722c2c3cb005d160619585ba8ac312f4256454d8036002c0b780788a4f1864229407980f207221dbc101076e0e52291c0110b69141e07e81c689eb0c0c03481bb09c2108a155c2ab04b113be1a1838286c3102c1b086a889db055c32d44e1869a0d3c00544578c96115a08ec151023a04940e044d786da04a41b444c982ae067c2d840fb8036007407d44bf8aa6154435a854a87a7004400783d289670d3c34e440b89de071a09fc413081604fc0a8429782da12fa133c1f90315063618186af05f902ee0cf8532816b0ffc1fe814f052e099c26b84b3016a043c05d818c895b067c2fa4127824e0382254c12b03e111660f9845883ef0cb40fb407981ea0432023c157033e01e402343ad865a080c233430b82ae124a15dc3ad05760c2c1fe863d0c0505360a683fe85ab0b540b780690b710fc600d832d03ee03ee13b80fa85ab0fc408382d506a211f613b839a8863109c0b3867d033510ae25b80cc880f115c22981f307aa0f32023c15703f2067c02343ed86a21a2209cc1390b250eae2128205075501e603c8506875711b41f68464819b067c3098175019a11f2067c3ab019e16ba1e8c4510b0101be002806e86c702a41b14377878213b2103c351040d01be364806e86e710a436143638036101a0c8c2d703210d7e05486e4840f1074103433382b21a62171c31306ed0b561f884f4858b0a4c1e84039834e00e213fc27f0a450a8e1128606854304ac32b427b87be1632134c4a90a4d068629b815f8542147c25e818b0a6903fe1b9818c81d3069426f407d884a01f206cc427034210c203ec003085d011e2498076802f005c03b400380060b3418882db0be20b6403e802f077e0642014c00705aa09ec181400386fa150429d837f00520b3419e853f074e000c0e885370a660a840e7851f09d610ac16e80310d5a1302001c37f005214fc29b8187074e0cf4150851f0a4213ac30481330b8214cc0ac80cd09260b141638003095a03a4171837880530df4014829f04ae011a035c54100f614fa014c2cd0342057c014836500d6036407f406b86c60d7c151402982be068421382cd06fe15842118029079600bc134806b06aa02fc01e86ea80d7057c213842300d608bc35c854d0b7d00a61668028808f00f40d280468053109c0d0833302be138421184c906a200a2106c2cd062208322a6c2fb0a9a0c0a0d5c15b039e0a840fa81aa84f70abc13d4273803a1bc2035c01d000e09cc03583028af30cf42a54559868619420fbc20303ee002a262c275098907560ff842903a906a617a81a8850710a414144f584020f34005409586a209dc04a4269801e09a21bbc03b0ce504ce27a850307c20ddc09983fe8aab1684226451384e21b42286c3bf089d13162628116830b061436240c982120322129c16d04a514060b681c689df050c0e140f981f207021e1c3110bde1a2c22483c30c5601fc265858e89db078c0808325083e071a21ec35104ee13121e6c35302da0f32216c64701d907de0b781f6822f1b1408b429985320dd2215c2330c1e00ba06cc01301b1014e16680528547057c1b78181082e0d341a782a2853f0b342c2429b85360a7c28086090c0909a6166803f04d10d961b2802e8413115c22983dd04110f8e16682d887b31b142f8436786561ada1b0c16f0d050be61ca856307f10b4e2f2845484d31b1416f41f780d206a427641b7859a03fe36282d881b7047c07f80da836b0fa428641a981ea1b1209dc12703e103fe09381c481f70b4c01080670605013607d80ec807307dc230402f81fe01340da803901fe00bc32e842d0d8a0b5c1898257046e04ec03385c481ff06a411b80fe835300e41be837f06220c140178233036e19540d486810a521b5c28e41b78d8a06dc0808598836f1b140db841f06a61b5407a41b7864a0bdc09d404d846e01320dac0390d8a08dc01c82f5005e03fc09dc13b0cee03d207dc14101f504ee0b680fd0391034621380d0826f05842114039846e00e2065c45307c6032a082c44f04761b3a07dc13b0259032e2ee8558812b0b4c23c810504d2008201cc2cd01fe08cc01c81370396025417d82fd0dda10ac2c88261094a06dc0f1812706fe007c065865309de1502065c36105f1025609b8039059a03fc319830100c602540f180fa812b03fc09b82cd007218cc18081b508f20254212832b00420d9c06586550ca6072c11985410dde10f21b3c3610845032e212846d0c61025607f82cd026e00e43198301036a072c04a81b708f20c6c119837f06ce19542aa80cb08a614ac29484eb0a3610f4289436786c20d9c1ec82f98c3a19ba09bc039059a03fc01781370dda10ac0b686c6826f18cc1808063012a05b40e080fd01f708fc00a40958c66145a01cc2cd01fe162401c84ed05f60bf404a859100ce049c13a800b06a603ea01cc58901fe00bc2bc803903ca078c00a82870a2d00e62c4802f01fe15e428b802f01fe15e4166803905f215cc16d8677011204dc211458981fe00bc2b286e3005e03fc2b2851705f219dc0e14579843a0be40854573883e0be430f456582da19022adc6290029042e0b6810a8aab15dc2be81d30b051476065845289df) (ReplayFast.packedGroup 6 0x43c19082cb061102d616686c505b20b6c265823f07e901f602986530caa01f2043c1f9027101f62ba80530006160c17486d90afe15ec0ed81790a5614a4296860909f2140c0f58087017d014e03e80b500a501f60a28311059a0b64335803b022215c411980030afa00e419186550a3a14ac2758359073a01f20a2c145007214fa0a2c311059a0b64265813f00c6044411986e90a7504fe00185428223091408886d2826b1b3431b83c9026900b60b381ff029e119415a840907ee0dcc0a2823503920794016806c825f051c078412587de151202ec05d039100e61bf8038809707d40c3403988de10bc01c846f00961134315812188320b6a056c4650152118a025c5ed007311bc224844b011a0a6414f8425084e04bc241828f002a1b44090812503a200e4209840d05520f541e182d70cb20a8c21b8399033a1a8c12a83fb08b6006c29580ad097a012c29a804104cd04be2378449025e004c146846f027d04be14f846f0892112c04681cb002a07a43688125025d085e0e88216825f11bc20683d5084e109401c84190556196421b82dd033a1a8c018845b0a5612dc0e8812e855711bc1e1429f88de10ba14cc46f0b39050629e83a50a7503b60a080ec82cb1094235866282c7058c0b2800a818f0d8420580c70ced0a2e084834b06d20a14151821c82df0d2c14b85d90cce05bc11e800a842710d4219837f08e1082e1f383e9004107ae1ef829907f9074e00e821281b305840e3403f87ca0ecc1da83b1070a0fa41f3802101b200fc050840508060e1c10581c7083610ba0c3c15b0bf100fe2a0818703fa0f541ce81f30ace00fc22a85470d2a14a20c3c5410a860f541ce81f30d66115201fc09d01420f541ce81f305a60c1401f808e81b3101420183d5073a0a8417f818703fa03640f541878396061c0ef820a830f07cc32c854103a61a3c22085770aa6157428f833d02ae061a142c41d072a0abc1cc4283872a0e6c1458278850313b42ee427f851e0b720fdc1fb0bd509a60e381c10142084212dc3dd0c4d00de01b800a84a30424280424b860e0cdc3264249868a19a2118c577063e15a202fc05f0601087e362867e842f124c19e853a842b09cc23282b508cd084e00f821083c307840d2849e841b0e9c326401783f2067c0ab8016840b021426f41f786460c742ae80030aad003e007831883b3160c18f856c83a70c1c2b781b708ad073e0e381c10142174a01cc461007209420dbc1f90aad06ae07a86a5038506862ee81f90ac214aa0cac40b042106360b68506830f0a042b7401783b2005a0c2c4a3007a111c0f4823f05c105c620f84210461035e19880030669016e01f824300b6022c06b8169859e0b44005408586fa1af2027c03f034a0214027414f885207fc233414b80ce0632098c14f07460ffa097c1750a6503ae214820501d605a40cd40d3874e0cf424340bf8af615642bf40b5832219aa058c409014211a204bc4eb0d220f8a043c11909aa09fa03ec44f0da2078c11f81b680d30edc08b404d8696135a017c31107820d72014c0ab042d000e01481a300fa1094014869f059a00bc2fd843500060cb422e8083009a08dc12b800b006a013a026c2cd05b20b7427e803506a2002a017c029034601f4236846b079600a421282cd086a00bc16c800306560cb422f82f3004201a42a08653086a0b341e5802f05b20c14098851f0c1213ac069812f0d8a0b7432a8187017e00d429d80df03d6002c0268219032a107c0aa823104d2091c1638379016212aa034c1670351000e00182830c3a1a6c0628214805301f423580290a8101160ec84c8805300a403e846d059a01141be82430bd2025c19584e100d20c0c14282aa808b00a403e846d08d610941668045052e021a022c1a7059a0ba432980bf0a7614d429f853d017614cc02281d902ae05c2022c6a709d213fc273859709ee16cc1eb81d30c2a0d242ac83ff075216ac10982490496011405a4087830a0b54166814b00420d4419583ef0989020e0568083010e0b6a0c2c01d07e105c630884c082970b540fb800b004201a42c04029884a01f4236846b017e14cc2a080290295057e1a585e88053057c001807d08da109416686710486025c2f4830f05ba0074139834b09c20e04014846882bf01f4236846b084a0cac2a080bf0a66052c1be809682971ab40e8853f0a6e14d40fa853b067a0e9c2ca81ab02be147c01384eb0926052c10f83588297067c0e78697098206ac28f8073085502fe166867f007a06940c281a5053e00bc21a4097859a19c412185e9061e1a1415f825880fb197c03e8425017e0eb416a814b012e00820a5c07d017e10940a5846307de1a1a0a5c32b0d0d02fe03e8425017e10940a580b70b4e14cc2a081d105d207cc33184330a6e14fc0ce853b074e0fac19981a100e6009404c849a829710942f340bf88ce119404b832d0a8901f621282cd0296007c19583670cba118c15782fb06061b1403e84f5037606c40de8423041a0f2c0a9812d017e179c06f407d82960cac03e414b884a052c05b83f708c60cb4010414b816e1094166814b08ca080410285a70866179c1b2819d03a214cc01881910a820b6418281d90b61052e21283d502960514233817108fe014a0b8c365006a10cc024865f0bce10bc16685850846198c32983cb0a8200bc16c8305061e)))) (q (q (ReplayFast.packedGroup 6 0x1862368060804b0094039805880ef000c08f4061810a053a024c3b502021b541cb806104ea0082009c02909be03a4001824300ee01ac0448049001e0b741628012819709e41cb409b813612e42ff40b5867a1374247859b082a044c27884ff09f604cc10d84cd0c8a0514098800c816707fc1e6401f803e00a423440a980fe001a053c543000614e2031c6d700060c7429c4047859a0c442868063078e09ec023406f862a18dc18886d100de0632051c243053e0dea047c16905b500361eb855909de0ea41ff800d02310226014816f02d2016c145408583fe0eac0ea80a7014610c203ec1710cf1007e00f801b01ad01de121825d04be0a94342822b0bd101b601485e702c60612035c243040a19c41be822b00920b82009c41d0789003e009800e80cf04f407c405f8052035c010816b0cb900ee01d808e80bb0d0c1ee829b08a614ac294860909f20dd414e8558809b059c0358020800301b4029806d000200240268067059a01f418d836300ee14a428d805f060a01742a0407d80ce01b40268001059a17c41818305045e18742a0800300ba1464292854300ee177c0fb40778006032c2a1406d80020b3407d827706a211e43628101064a04ac261406b83fa01e202fc10f05b101760a0843a8003019c02f83d90cf203d403580a5059a000414b805c80bf01ac33c82cd0152029c0d4805f08f101ae1668679003a052c05481a9059a019c26582d880bf019c0e180f504e2042c02f8014809b019c00d82cd000212cc02686c507b211e4054806b05be01b41368277002a043404484c280db12cc05f813880d70b3411e80bf099501360008067059a013411e8679017e083c07a404d859a00042598067009a03d420f816101b60dbc0958122809b0b34054837d003a135c026834d029501a60cc819701c61162023c2cd03b500be24885cc805300a40348001084a150c0f385df0a56011c042802e80d310940f385430bbe14a428d804700d20c1c2c5853280d3011c212800103ce150c20c85490b1602cc00b40478052000420d84190cfe128c01e808d05ba08fc18c402983ce00a40ab815b0a6e00ce0f085328053079401c84250a86079c0fc8427084a000432c8543028e14ac0f380470a6212142498033092612f425b8425000219640f3802909b212f41a3834508ea010c07f82e6806702142bc4029833e062c0218499022a00a4019847302ed011e0a3852b097a011c16181b705ca12b2014c1d70051011e1618548807f067c03b84bd008d00be2ba856d0aa20cf4161830a8003106c0368085084a150c01783110a7601ac01786c500fa109418880010a6e040418984270836106420b83b5076e00fc0da85990416073c17b80f10c4a04ec129805d806a157a017c0b500fa02140f384250a86106416d803100d20354017842502fd00be02e802e81ab12fc00b854080d3106416d807d084a106c01c80010a6e01a410580670dba06aa05ac419061e131a03ec07d010a07a42128543084e02d41828258816b02d4009841905b20b6c2658237032200ac0ee80fd01aa040a03ec08503d201f405a84250a86109c20c80010a6e047412c830502420b6212cc14108761464292824d8646032a08ec37f084a109c20d8417003e0af40e980f1023a03d41268259046e1b5407e86b104a5093615e824d05661b54207812904a507a6029854080fb021403e84250a86014c04283230ca6079c0f48087097d07a620d806c8243129412d40698836106420b8069076e13f4327806303b6022409041e7884e14d20f2c41b0832128c0f381e90c6e131a02ec1e508361064188828c805f00bc00a403f8836105c1cc839b076a00fc02e820a82071094213841b082e09a4081863e85530874144824082a310441b8815085330e6c156828282c7058c210803d05310a7e20e834f069a093a14cc23705b90a3603181da84f709dc33c427380620b0416d4267883a0b6a087c5cf021e18cc180425b88f2035c17d42558aaa112202fc5cf011a022402f82770abd093e01a82dc848300241a982088473173c36a83010a26076a118c453047211520ecc231048201ec0ec4241863e15aa08fc37d00b60d2c08f4239865206da08fc36b06d2047c12082390411091633c842280db0694036803d0bb6125a082c2cf05b60b6401d83bf020908a601a82da843f0284002411182c20444084859f04a108261ca8399055e09e2027c1a5009d07ee29f83d70a7907ae213816707da0b34213861d0bf617f436a80610602129c010835f0ae5076e0ed840b05fa0c04156802083b7019c2d2419d84b6182c2e54123824607120b9c3e104f5027e0b9843e809f00f402784b0800f001c04f8004800f139404f8006830f0694102415f82d2108a016c0030059051e2288208828b0cf40f540b1814602c209cc0650a99043e2e786ec80db0b3410f406182ce07ea005c06100150196032800a806b00d4005402b8056002a003c00700d90016002806c817f19e42ec40bd88e2197a02dc3b100b60ee4042810e80b71a84212805b017e0ef41dd83b106960df4121815f0cce0db4167803b017a0b84150808104a204e412c8229049e0acc1cd4139857e0a9c139830c8223143c28a800a80b7016c1de410f88e2198a05fc2e30779006600c81e30b42199200cc44d062e1252006c4d109a612bc00c8475001a) (q (ReplayFast.packedGroup 6 0x9fc0148009079a057c28a80118056099a000c1070202000408b86c500420ab42538517037e0fb2007c009079a00a40078011083e11f433c40118a2a1b540e4400f80120f34014800f0022145401581c88023004400483cd02d2107c33c839b003f089416c4011801e002431d801f00220efc18c4011879a175c1ca81dd0da2107c1a8802b0355003e008800f003f0a4c1448396801f0024008863b001d004600483cd011d003e00483cd02d200a400a800f048a1aec1db850b05b9003e0048015083e062418c82668013001c0148009037606f40508515001e1b54015815f0016011c1338011009a0efc18a81d30195004600481bd001e00a40dd85150056057c00380a1008e099c00586d500220c6413586c1072d00460038009037a00a40dd8515001e05a436a802b0016028402380110a82057c2ec81b10a6a1a1c2a1801f072e0e7436080150252060c25f81d9010d00461da83970022007e13c82a305120b7a008c1d3055a16a2007c009037a00a414b82cd037614541a9821f002208240508007008e0a0c14c81d30bc2013401d40098052007c016800f052e0d4c0848251001209040748563050a1a1c291803907f1002600782510b420e740e5810906a60024016801f03e612a401b868707de0a642f0803b80b60f4a01bc54100c6115c2a1403582120a84154400f8052003c28a81b9035a0d440b48007006a00e400c804d03a600dc01d844305f100ee01d850c806f027404140358052003c28a81b906a2007c29c80070a8200d41cd839907aa011c1ce82030a8608c40be8528806b003c0b4801f04de0894288400f82d200b400f853903e6001c0148679017e091401b8391038e01042a0800f0a4609e415685e10069010600c844700b900de0148169048a02fc33c802d003e14e40f98007006e01342a0804908da00d618380350a820cec0b485350abe010429f824f0466019a024c037009a15041018201004201240148169048a0cec05f8679005a07cc003853508c60a9c03081c702020e2402e8305006a157c020824f0466054429f806783da18842a54061809206bc1cb82a100b901362358018806f01240148169048a19e400381d3001e0ddc31b804d004202941038037077e14340d78396809b050c20585a1072d003e016801f0cf205a4003803500ba157c00780a500e20652024c02902d209140038047014a00d4103402d803e14e40f08541005207cc003802d083a0b040b482510396077c08883d5008e080c2a184550a52146c26d8049043a0984031830705d501262e88540805b00a40b08515000e0a5c09b861b0a9e157c052802d008e012408081af01b9012606c83970d820772023c1250ba500b61c880d903ba0a2414382de803f000400181f3000e074c10885d3003e17c400080d6803f000c2a18029059a0a5c0238541060a1b1421e80c7039610fc28c85250b8d001e0038003003e07ac18880490179007e0d1800700a600a40018212800f0134003846b003200b2003c061003e01340ff81670052003c033808d00e203442df80070859019e0ff8167046a1724040800701da066a030c01f009a01840ff8167005201bc007806900ce01c42e480b101020012038c08d03e1019e02681ff02ce034403385be80d315941a981090b59007e02681ff02ce024c00f8069016615940858109024a01fc31285bf007f12a401f40698052059c00f851500b9007e02681ff02ce00a4034815f00e205a400f822709c9007e0e480f500f218e400f4071809a00a40b381ff0346065a034c04d00c207fc0b3802900d2066c07580c3086201fc058800480d301340ff816700ce068c34d4067818202a4061405d82d208a2026c0f30a820174350802902ce057c0f0803901be03ec0338355009a01c2033c1e307820404096806702a50176079854102ce01bc03585430a720c7c03480f30a8207842a185390072031403b812701aa14a4274852d0a0613e426d80af0a6614fc29d83dd019e14f41cf833f00ba03e4044817881ab0d4c06440778a5213e40b3806f03c2113c03b83c106a6038406440c5880e147203bc65502ce01bc01c844f079e01da034c0f30a8200e429c854302ce00a407180c50182108c16080f701fa03fc20380d50a52168426d856504a2064c0c7805105e209841cd83d500d214ea07fc5410072150c330819d090103f607981670a8201bc03540f3887200a40d18212812711ac12a802c80ef00e40fd805302ce113c1ce807701e60e0c29e407780ee0702038c02900120b3c113815e809b014c01686590072150c32f851d0a5e138c29685030a52136c19783f30a7207ec0b38029060a111c037815f06aa08b411780fd0816013414a82b7057214fc200853b05860ce41d482ed012601c207ec53900a20b0c176402d807200a4235802c81f718dc04a40f987b60532077c1d702e903a61a9869281b7006422185d7020218da037c31700dd01c6038848a812b05a41ad8094815302a40e440c982da032206ac399072a1b2c157867a812b05a416c82db047e00dc00a404780320c4402386790471011e1888047088a0252044c265001901260b38001059a00a414b820b03d6145418980490d8900fe08485650a46090200bc1f9002e09cc01f408581de03c40978149079901de10f81c680e701dc29a81570b16147c24983430a79) (ReplayFast.packedGroup 5 0x2e00081fb0a7e0004002833d000e14d4031853d0016150403d80a7058608340be824b060e02d4290851909fe098c13281ed02ba13ec09984cf075e0032005c001000a001c29a853d00a6078429c85330586055c05a4005800a150c05b80050a86002c29d837d0025002e23581350a7500160d380070a6a0004005854100a614e40fc803907a214a42288659058600cc002830502ae142403585708017001c29a800b0a52146c0078011002a162c1828016802b00040a0839d01460e82008c00f0002061c0a0400f8a76002c294851b0b26061c299400b800e00041264009873e14f2002c157033e17740d082810c1a14ac29480b9096e136c17682eb004e0264110847b0942009407780588003001c004800f07aa000416082cd0a7205a42b2810b00fe0144002804d077e150c07b821d0462098424e8528800b00240008169059a002c004800102d215940ee82cd006a1074003800505220b840bd808501910016004800102d2042c166821d0aca01fc002801d0546107401a801b000e0b840bd80f10191002e085856500fe00fa000c00f07aa00240148297002a000433c824500161b54032838d024a070400883050396150c32c8019062a149c2a040198da20c62008c029052e005400080110489000600a8009005214541a881bf00320e6411280010c760c9a000c015005214540df835100320e64112826f04c20a5c000805105b214e400783d5060a0c6402685430cb20bbc33a84528033002400a80290a2a06fc1ad863b077e0a4c1ce800f07aa150418280630632185c09f40158052003c004802b002a0e1c0e2812b05420b6411d855a802b00a4004800f00561454016801905ba08ec0108014803300a414b8009001e00ac0008539005a14540b0815506a208641ea80070a6a00c400c854100c6007c080838f002a09f411d807d05b2168c1238305006e0f9429f804501a6152a01bc24707aa150c29a82c30a82114c29585290c2e149c26c849309b6046c36f82e705da0d0402180750911007e1a881c5073216b400f40018002166200cc019020a111c3218636805b00a4004800f005608dc045402b8cf213cc1224021883e19e41128324801f003c0108679083e00241e6810102d200ac1c9858704de022c00a402b801e00840d98679001200ac06d81048057008433c802d0446003c20f802900120f340008169005500b6007838b004219e411b817080570b64288829305120e4a010c009079a003c0808095001200840e183cd02d2003c080808d002a0a3c16e800f005200241e681010c6e00840b485150a9e06aa010c00f005200241e681690a2a0404005802b002a))) (q (ReplayFast.packedGroup 3 0x12c02184f101ca039c017400d867a07340fa84ad013612ec05584b509ba092416580cc8017002429a80050176000429b81f503a2141418385b70a66188404f80450a3e008c055853b096e085c16480cc8013197c00380030a7211ac2a08063001214fc18380010a6e16f428c84cf0a42140c28f82c306120bb402a8057001605642498345068e11ec23b817305760ebc246400b800a14ca004c0b7000f0014000817e800b01b401e81a5005210d4027800102c6095c24b818103de0b82000c009007215040318001000a0d5c0a0833d000e14d405b85430bbe178c346852b060a025c29c40098002001400580090a7d) (q (ReplayFast.packedGroup 1 0x14e400085410a660c1c1618073001500060048535000214dc0018539000a0744014846b02ca085402f8091015a14cc1ea80bb0a760b0c19e800d09ba) (ReplayFast.packedGroup 0 0x1c00280090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1820489 : (runProg 5 (evenMask 217) (s1820489,get4 s1820489 0) p1820489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h44 h52 h58 h59 h61 h64 h84 h107 h112 h115 h122 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u43 := (R (R (R Z4038 u20 20) u84 84) u107 107)
  have u48 := (R (R (R Z4040 u20 20) u84 84) u112 112)
  have u51 := (R (R (R Z4042 u20 20) u84 84) u115 115)
  have u42 := (R u48 (R u44 (R u43 Z2224 43) 44) 48)
  have u36 := (R u48 (R u44 (R u43 Z2228 43) 44) 48)
  have u60 := (R u48 (R u44 (R u43 Z2229 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2230 43) 44) 48)
  have u76 := (R (R (R Z4015 u12 12) u20 20) u84 84)
  have u100 := (R (R (R Z4036 u20 20) u36 36) u84 84)
  have u106 := (R (R (R Z4037 u20 20) u42 42) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1820489 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1575,(R (R Z2884 u52 52) u64 64),(R u1 Z15 1)⟩,⟨(R u70 Z668 70),(R u6 Z1923 6),Z3333,(R u70 Z668 70)⟩,⟨Z1039,(R Z2327 u125 125),Z3828,Z1039⟩,⟨(R Z1319 u122 122),(R Z2721 u61 61),Z4164,(R Z1319 u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u1 Z1659 1),(R u121 Z2944 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z726 71),(R u7 Z1978 7),Z3445,(R u71 Z726 71)⟩,⟨(R u70 Z1091 70),(R u48 Z2386 48),Z3877,(R u70 Z1091 70)⟩,⟨(R u124 Z1405 124),Z2755,(R u124 Z1405 124),(R u124 Z1405 124)⟩⟩,⟨⟨Z474,(R u100 Z1731 100),(R (R Z3184 u58 58) u64 64),Z474⟩,⟨(R u65 Z830 65),Z2064,Z3591,(R u65 Z830 65)⟩,⟨(R u71 Z1148 71),(R u57 Z2497 57),(R (R Z4046 u20 20) u84 84),(R u71 Z1148 71)⟩,⟨(R Z1476 u125 125),Z2788,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z612,Z1852,Z3257,Z612⟩,⟨(R (R Z897 u66 66) u84 84),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3756,(R (R Z897 u66 66) u84 84)⟩,⟨(R u121 Z1249 121),Z2570,Z4085,(R u121 Z1249 121)⟩,⟨Z1514,(R u51 Z2813 51),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1581 u96 96),Z2903,(R u65 Z33 65)⟩,⟨(R u70 Z676 70),(R u70 Z1940 70),Z3372,(R u70 Z676 70)⟩,⟨Z1048,(R u48 Z2333 48),Z3835,Z1048⟩,⟨(R Z1344 u59 59),Z2733,(R Z1344 u59 59),(R Z1344 u59 59)⟩⟩,⟨⟨(R u65 Z396 65),(R u65 Z1679 65),(R u121 Z3038 121),(R u65 Z396 65)⟩,⟨(R u71 Z732 71),(R u71 Z1994 71),Z3495,(R u71 Z732 71)⟩,⟨(R u70 Z1102 70),(R u43 Z2394 43),Z3882,(R u70 Z1102 70)⟩,⟨(R Z1450 u61 61),Z2765,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R u76 Z567 76),(R u51 (R u43 Z1760 43) 51),(R (R Z3205 u122 122) u125 125),(R u76 Z567 76)⟩,⟨Z840,(R u57 Z2081 57),Z3615,Z840⟩,⟨(R u71 Z1155 71),(R u57 Z2505 57),Z4054,(R u71 Z1155 71)⟩,⟨(R Z1480 u125 125),Z2797,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨Z625,Z1880,(R Z3263 u125 125),Z625⟩,⟨(R (R Z919 u3 3) u20 20),Z2276,Z3776,(R (R Z919 u3 3) u20 20)⟩,⟨(R u121 Z1257 121),(R Z2588 u122 122),Z4133,(R u121 Z1257 121)⟩,⟨Z1526,Z2836,Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1585 u96 96),Z2909,(R u70 Z278 70)⟩,⟨Z686,(R u70 Z1950 70),Z3378,Z686⟩,⟨(R u6 Z1063 6),(R u106 Z2361 106),Z3854,(R u6 Z1063 6)⟩,⟨Z1354,Z2745,Z1354,Z1354⟩⟩,⟨⟨Z421,Z1687,(R u124 (R Z3100 u122 122) 124),Z421⟩,⟨(R u1 Z795 1),(R u71 Z2002 71),Z3524,(R u1 Z795 1)⟩,⟨(R u7 Z1113 7),(R (R Z2430 u107 107) u112 112),Z3886,(R u7 Z1113 7)⟩,⟨Z1457,Z2780,Z1457,Z1457⟩⟩,⟨⟨Z580,(R u100 Z1828 100),Z3211,Z580⟩,⟨(R (R Z866 u2 2) u20 20),(R u121 (R u106 Z2100 106) 121),Z3632,(R (R Z866 u2 2) u20 20)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R u121 Z2531 121),Z4061,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1488,Z2803,Z1488,Z1488⟩⟩,⟨⟨(R u6 Z635 6),Z1886,(R (R Z3314 u96 96) u112 112),(R u6 Z635 6)⟩,⟨(R (R (R Z949 u67 67) u84 84) u115 115),(R Z2302 u61 61),Z3786,(R (R (R Z949 u67 67) u84 84) u115 115)⟩,⟨Z1263,(R u51 Z2607 51),Z4148,Z1263⟩,⟨(R Z1533 u96 96),Z2847,(R Z1533 u96 96),(R Z1533 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1640,(R u121 Z2937 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z697 7),(R u7 Z1965 7),Z3412,(R u7 Z697 7)⟩,⟨(R u6 Z1074 6),(R Z2379 u112 112),Z3873,(R u6 Z1074 6)⟩,⟨Z1372,(R Z2751 u125 125),Z1372,Z1372⟩⟩,⟨⟨(R u106 Z457 106),(R u100 Z1722 100),Z3158,(R u106 Z457 106)⟩,⟨(R u1 Z808 1),Z2011,Z3572,(R u1 Z808 1)⟩,⟨(R u7 Z1126 7),(R (R u48 Z2459 48) u64 64),(R (R Z4039 u20 20) u84 84),(R u7 Z1126 7)⟩,⟨Z1465,Z2784,Z1465,Z1465⟩⟩,⟨⟨(R Z601 u5 5),(R (R u100 Z1846 100) u108 108),(R (R Z3236 u59 59) u64 64),(R Z601 u5 5)⟩,⟨Z889,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3719,Z889⟩,⟨(R u57 Z1223 57),(R (R Z2562 u52 52) u58 58),Z4072,(R u57 Z1223 57)⟩,⟨(R u32 Z1494 32),Z2808,(R u32 Z1494 32),(R u32 Z1494 32)⟩⟩,⟨⟨(R u6 Z651 6),(R Z1900 u69 69),Z3320,(R u6 Z651 6)⟩,⟨Z1032,Z2317,Z3803,Z1032⟩,⟨(R Z1294 u58 58),(R (R (R u51 Z2618 51) u52 52) u59 59),Z4158,(R Z1294 u58 58)⟩,⟨(R u32 Z1541 32),(R Z2857 u115 115),(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1576,Z2886,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z670 70),(R u6 Z1925 6),Z3335,(R u70 Z670 70)⟩,⟨Z1041,(R Z2328 u125 125),Z3829,Z1041⟩,⟨(R Z1320 u122 122),(R Z2722 u61 61),Z4167,(R Z1320 u122 122)⟩⟩,⟨⟨(R u1 Z370 1),(R u65 Z1670 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z370 1)⟩,⟨(R u71 Z727 71),(R u71 Z1988 71),Z3446,(R u71 Z727 71)⟩,⟨(R u70 Z1093 70),(R u48 (R u43 Z2388 43) 48),Z3879,(R u70 Z1093 70)⟩,⟨(R u124 (R u76 Z1411 76) 124),Z2757,(R u124 (R u76 Z1411 76) 124),(R u124 (R u76 Z1411 76) 124)⟩⟩,⟨⟨(R u43 Z490 43),(R u106 (R u100 Z1733 100) 106),Z3198,(R u43 Z490 43)⟩,⟨(R u65 Z832 65),(R u57 (R u43 Z2076 43) 57),Z3596,(R u65 Z832 65)⟩,⟨(R u71 Z1150 71),(R u57 (R u51 Z2499 51) 57),(R (R Z4047 u20 20) u84 84),(R u71 Z1150 71)⟩,⟨(R Z1477 u125 125),Z2793,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z616,Z1866,(R Z3258 u125 125),Z616⟩,⟨Z898,(R u44 (R u43 Z2172 43) 44),Z3762,Z898⟩,⟨(R u121 Z1251 121),Z2571,Z4086,(R u121 Z1251 121)⟩,⟨Z1516,(R u51 Z2817 51),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1582 u96 96),Z2906,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z677 70),(R u70 Z1941 70),Z3373,(R u70 Z677 70)⟩,⟨(R Z1051 u69 69),(R u48 Z2343 48),Z3837,(R Z1051 u69 69)⟩,⟨(R Z1345 u59 59),Z2736,(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩,⟨⟨(R u65 Z399 65),(R u65 Z1681 65),(R u124 Z3087 124),(R u65 Z399 65)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u71 Z1997 71),Z3500,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u70 Z1103 70),Z2422,Z3883,(R u70 Z1103 70)⟩,⟨(R Z1451 u61 61),Z2766,(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R (R u76 Z575 76) u108 108),(R u51 (R u43 Z1763 43) 51),(R (R Z3206 u122 122) u125 125),(R (R u76 Z575 76) u108 108)⟩,⟨Z845,(R u57 Z2083 57),Z3616,Z845⟩,⟨(R u71 Z1156 71),(R u121 Z2519 121),Z4056,(R u71 Z1156 71)⟩,⟨Z1481,Z2800,Z1481,Z1481⟩⟩,⟨⟨(R Z627 u69 69),Z1881,(R u124 Z3291 124),(R Z627 u69 69)⟩,⟨Z935,(R Z2297 u61 61),Z3778,Z935⟩,⟨(R u121 Z1258 121),(R Z2589 u122 122),Z4136,(R u121 Z1258 121)⟩,⟨(R Z1529 u96 96),Z2840,(R Z1529 u96 96),(R Z1529 u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u32 Z1589 32),Z2911,(R u70 Z279 70)⟩,⟨(R u7 Z688 7),(R u70 Z1951 70),Z3380,(R u7 Z688 7)⟩,⟨(R u6 Z1067 6),(R u106 Z2362 106),Z3861,(R u6 Z1067 6)⟩,⟨Z1365,(R Z2747 u125 125),Z1365,Z1365⟩⟩,⟨⟨(R (R (R Z443 u2 2) u12 12) u42 42),Z1693,(R u124 (R (R Z3101 u108 108) u122 122) 124),(R (R (R Z443 u2 2) u12 12) u42 42)⟩,⟨(R u1 Z798 1),(R u71 Z2003 71),Z3525,(R u1 Z798 1)⟩,⟨(R u7 Z1116 7),(R (R Z2431 u107 107) u112 112),(R (R Z4032 u20 20) u84 84),(R u7 Z1116 7)⟩,⟨Z1459,Z2781,Z1459,Z1459⟩⟩,⟨⟨Z590,(R u100 Z1837 100),(R (R (R Z3232 u59 59) u61 61) u64 64),Z590⟩,⟨(R (R Z868 u2 2) u20 20),(R u121 Z2107 121),Z3641,(R (R Z868 u2 2) u20 20)⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R u121 Z2532 121),Z4062,(R (R (R Z1214 u72 72) u84 84) u96 96)⟩,⟨Z1490,Z2805,Z1490,Z1490⟩⟩,⟨⟨(R u6 Z638 6),Z1889,Z3317,(R u6 Z638 6)⟩,⟨Z1004,Z2304,Z3787,Z1004⟩,⟨(R Z1291 u58 58),(R u51 Z2610 51),Z4149,(R Z1291 u58 58)⟩,⟨Z1534,(R Z2853 u115 115),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u1 Z1644 1),(R u121 Z2938 121),(R u71 Z311 71)⟩,⟨(R u71 Z717 71),(R u7 Z1967 7),Z3415,(R u71 Z717 71)⟩,⟨(R u6 Z1077 6),Z2382,Z3874,(R u6 Z1077 6)⟩,⟨Z1374,(R Z2752 u125 125),Z1374,Z1374⟩⟩,⟨⟨(R u106 (R u76 Z460 76) 106),(R u106 Z1724 106),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u106 (R u76 Z460 76) 106)⟩,⟨(R u1 Z809 1),(R u48 Z2025 48),Z3574,(R u1 Z809 1)⟩,⟨(R u71 Z1142 71),Z2488,(R (R Z4041 u20 20) u84 84),(R u71 Z1142 71)⟩,⟨Z1466,Z2785,Z1466,Z1466⟩⟩,⟨⟨(R Z602 u5 5),(R (R u100 Z1847 100) u108 108),(R (R Z3237 u59 59) u61 61),(R Z602 u5 5)⟩,⟨(R (R Z892 u66 66) u84 84),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3733,(R (R Z892 u66 66) u84 84)⟩,⟨(R u57 Z1229 57),(R (R Z2563 u52 52) u58 58),Z4073,(R u57 Z1229 57)⟩,⟨Z1500,Z2810,Z1500,Z1500⟩⟩,⟨⟨(R u6 Z653 6),(R Z1901 u69 69),Z3321,(R u6 Z653 6)⟩,⟨Z1034,(R Z2323 u125 125),Z3806,Z1034⟩,⟨Z1312,(R u100 Z2685 100),Z4160,Z1312⟩,⟨Z1571,(R Z2858 u115 115),Z1571,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1578,Z2887,(R u65 Z31 65)⟩,⟨(R u70 Z673 70),(R u70 Z1935 70),Z3339,(R u70 Z673 70)⟩,⟨Z1043,Z2329,Z3830,Z1043⟩,⟨(R Z1321 u122 122),Z2729,(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R u1 Z373 1),(R u65 Z1673 65),(R u124 (R u121 Z3026 121) 124),(R u1 Z373 1)⟩,⟨(R u71 Z729 71),(R u71 Z1991 71),Z3488,(R u71 Z729 71)⟩,⟨(R u70 Z1097 70),(R u48 Z2390 48),Z3880,(R u70 Z1097 70)⟩,⟨(R u124 (R u76 Z1417 76) 124),Z2758,(R u124 (R u76 Z1417 76) 124),(R u124 (R u76 Z1417 76) 124)⟩⟩,⟨⟨(R u43 Z493 43),(R u106 Z1736 106),Z3199,(R u43 Z493 43)⟩,⟨(R u65 Z834 65),(R u57 (R u43 Z2078 43) 57),Z3613,(R u65 Z834 65)⟩,⟨(R u71 Z1152 71),(R u57 (R u51 Z2502 51) 57),Z4048,(R u71 Z1152 71)⟩,⟨(R Z1478 u125 125),Z2794,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z618,Z1869,(R Z3259 u125 125),Z618⟩,⟨(R u51 Z913 51),(R u44 (R u43 Z2174 43) 44),Z3763,(R u51 Z913 51)⟩,⟨(R u121 Z1252 121),Z2579,Z4088,(R u121 Z1252 121)⟩,⟨Z1517,Z2834,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1583 u96 96),Z2907,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z679 70),(R u70 Z1946 70),Z3375,(R u70 Z679 70)⟩,⟨(R Z1053 u69 69),(R u48 Z2345 48),Z3839,(R Z1053 u69 69)⟩,⟨(R Z1348 u59 59),Z2739,(R Z1348 u59 59),(R Z1348 u59 59)⟩⟩,⟨⟨(R u65 Z405 65),(R u65 Z1682 65),(R u124 Z3096 124),(R u65 Z405 65)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u71 Z1999 71),Z3505,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1105,Z2424,Z3884,Z1105⟩,⟨Z1455,Z2767,Z1455,Z1455⟩⟩,⟨⟨(R (R u76 Z577 76) u108 108),(R u100 Z1773 100),(R (R Z3207 u122 122) u125 125),(R (R u76 Z577 76) u108 108)⟩,⟨Z854,(R u121 (R u106 Z2096 106) 121),Z3619,Z854⟩,⟨(R u32 Z1172 32),(R u121 Z2522 121),Z4058,(R u32 Z1172 32)⟩,⟨(R u32 Z1482 32),Z2801,(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨(R Z628 u69 69),Z1883,(R u124 Z3295 124),(R Z628 u69 69)⟩,⟨(R (R (R Z947 u67 67) u84 84) u115 115),(R Z2299 u61 61),Z3780,(R (R (R Z947 u67 67) u84 84) u115 115)⟩,⟨(R u121 Z1260 121),(R Z2591 u122 122),Z4138,(R u121 Z1260 121)⟩,⟨(R Z1530 u96 96),Z2841,(R Z1530 u96 96),(R Z1530 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u32 Z1609 32) u64 64),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z694 7),Z1958,Z3382,(R u7 Z694 7)⟩,⟨(R u6 Z1069 6),(R u106 Z2372 106),Z3866,(R u6 Z1069 6)⟩,⟨Z1370,(R Z2748 u125 125),Z1370,Z1370⟩⟩,⟨⟨(R u106 (R u76 Z451 76) 106),(R (R (R Z1715 u2 2) u36 36) u42 42),(R u124 (R (R Z3102 u108 108) u122 122) 124),(R u106 (R u76 Z451 76) 106)⟩,⟨(R u1 Z804 1),(R u71 Z2004 71),Z3564,(R u1 Z804 1)⟩,⟨(R u7 Z1120 7),(R (R Z2433 u107 107) u112 112),(R (R Z4033 u20 20) u84 84),(R u7 Z1120 7)⟩,⟨Z1460,Z2782,Z1460,Z1460⟩⟩,⟨⟨Z596,(R u100 Z1838 100),(R (R (R Z3233 u59 59) u61 61) u64 64),Z596⟩,⟨Z876,(R u121 Z2109 121),Z3661,Z876⟩,⟨Z1216,(R Z2537 u115 115),Z4063,Z1216⟩,⟨(R u32 Z1492 32),Z2806,(R u32 Z1492 32),(R u32 Z1492 32)⟩⟩,⟨⟨(R u6 Z641 6),Z1892,Z3318,(R u6 Z641 6)⟩,⟨(R Z1025 u5 5),Z2306,Z3789,(R Z1025 u5 5)⟩,⟨(R Z1292 u58 58),(R (R (R u51 Z2615 51) u52 52) u59 59),Z4151,(R Z1292 u58 58)⟩,⟨(R u32 Z1535 32),(R Z2854 u115 115),(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u1 Z1647 1),(R u121 Z2942 121),(R u71 Z312 71)⟩,⟨(R u71 Z720 71),(R u7 Z1971 7),Z3417,(R u71 Z720 71)⟩,⟨(R u70 Z1086 70),(R u48 (R u43 Z2383 43) 48),Z3875,(R u70 Z1086 70)⟩,⟨Z1375,Z2753,Z1375,Z1375⟩⟩,⟨⟨(R u106 (R u76 Z463 76) 106),(R u106 Z1727 106),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u106 (R u76 Z463 76) 106)⟩,⟨(R u65 Z824 65),(R u100 Z2043 100),Z3575,(R u65 Z824 65)⟩,⟨(R u71 Z1144 71),(R u57 (R u51 Z2490 51) 57),(R (R Z4043 u20 20) u84 84),(R u71 Z1144 71)⟩,⟨Z1468,Z2786,Z1468,Z1468⟩⟩,⟨⟨Z609,(R (R u100 Z1849 100) u108 108),Z3245,Z609⟩,⟨(R (R Z894 u66 66) u84 84),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3735,(R (R Z894 u66 66) u84 84)⟩,⟨(R u57 Z1231 57),(R (R Z2567 u52 52) u58 58),Z4076,(R u57 Z1231 57)⟩,⟨Z1512,(R u51 Z2811 51),Z1512,Z1512⟩⟩,⟨⟨(R u70 Z664 70),Z1905,Z3323,(R u70 Z664 70)⟩,⟨Z1035,(R Z2325 u125 125),Z3823,Z1035⟩,⟨(R Z1317 u122 122),(R u124 (R u100 Z2687 100) 124),Z4161,(R Z1317 u122 122)⟩,⟨Z1572,(R (R Z2880 u52 52) u64 64),Z1572,Z1572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1579,Z2896,(R u65 Z32 65)⟩,⟨(R u70 Z674 70),(R u70 Z1938 70),Z3341,(R u70 Z674 70)⟩,⟨Z1045,(R u48 Z2332 48),Z3833,Z1045⟩,⟨Z1322,Z2730,Z1322,Z1322⟩⟩,⟨⟨(R u1 Z379 1),(R u65 Z1676 65),(R u124 (R u121 Z3029 121) 124),(R u1 Z379 1)⟩,⟨(R u71 Z730 71),(R u71 Z1993 71),Z3491,(R u71 Z730 71)⟩,⟨(R u70 Z1100 70),(R u48 Z2392 48),Z3881,(R u70 Z1100 70)⟩,⟨Z1428,Z2764,Z1428,Z1428⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1746,Z3200,(R (R Z526 u67 67) u107 107)⟩,⟨(R u65 Z835 65),(R u57 (R u43 Z2080 43) 57),Z3614,(R u65 Z835 65)⟩,⟨(R u71 Z1153 71),(R u57 (R u51 Z2503 51) 57),Z4049,(R u71 Z1153 71)⟩,⟨(R Z1479 u125 125),Z2796,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z622,(R Z1874 u5 5),(R Z3260 u125 125),Z622⟩,⟨(R u51 Z916 51),(R (R u43 Z2196 43) u59 59),Z3775,(R u51 Z916 51)⟩,⟨(R u121 Z1255 121),Z2583,Z4089,(R u121 Z1255 121)⟩,⟨Z1525,Z2835,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1584 u96 96),Z2908,(R u70 Z277 70)⟩,⟨Z682,(R u70 Z1949 70),Z3376,Z682⟩,⟨(R u6 Z1060 6),(R u106 Z2360 106),Z3840,(R u6 Z1060 6)⟩,⟨Z1353,Z2742,Z1353,Z1353⟩⟩,⟨⟨Z417,(R u65 Z1685 65),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z417⟩,⟨Z792,(R u71 Z2000 71),Z3517,Z792⟩,⟨Z1110,(R (R Z2429 u107 107) u112 112),Z3885,Z1110⟩,⟨Z1456,Z2768,Z1456,Z1456⟩⟩,⟨⟨(R (R u76 Z579 76) u108 108),(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R Z3209 u122 122) u125 125),(R (R u76 Z579 76) u108 108)⟩,⟨Z863,(R u121 (R u106 Z2098 106) 121),Z3620,Z863⟩,⟨(R u32 Z1178 32),(R u121 Z2523 121),Z4059,(R u32 Z1178 32)⟩,⟨(R u32 Z1485 32),Z2802,(R u32 Z1485 32),(R u32 Z1485 32)⟩⟩,⟨⟨(R Z631 u69 69),Z1884,(R u124 Z3301 124),(R Z631 u69 69)⟩,⟨(R (R (R Z948 u67 67) u84 84) u115 115),(R Z2300 u61 61),Z3784,(R (R (R Z948 u67 67) u84 84) u115 115)⟩,⟨(R u121 Z1261 121),(R Z2592 u122 122),Z4139,(R u121 Z1261 121)⟩,⟨(R Z1531 u96 96),Z2846,(R Z1531 u96 96),(R Z1531 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u32 Z1610 32) u64 64),(R u121 Z2936 121),(R u7 Z295 7)⟩,⟨(R u7 Z695 7),(R u7 Z1962 7),Z3384,(R u7 Z695 7)⟩,⟨(R u6 Z1073 6),(R u106 Z2374 106),Z3868,(R u6 Z1073 6)⟩,⟨Z1371,(R Z2750 u125 125),Z1371,Z1371⟩⟩,⟨⟨(R u106 Z454 106),(R u106 (R u100 Z1721 100) 106),(R u124 (R (R Z3104 u108 108) u122 122) 124),(R u106 Z454 106)⟩,⟨(R u1 Z806 1),Z2005,Z3566,(R u1 Z806 1)⟩,⟨(R u7 Z1122 7),(R u48 (R u44 Z2436 44) 48),(R (R Z4034 u20 20) u84 84),(R u7 Z1122 7)⟩,⟨Z1462,Z2783,Z1462,Z1462⟩⟩,⟨⟨Z599,(R u100 Z1841 100),(R (R (R Z3234 u59 59) u61 61) u64 64),Z599⟩,⟨Z880,(R u106 Z2161 106),Z3670,Z880⟩,⟨(R u57 Z1220 57),Z2541,Z4068,(R u57 Z1220 57)⟩,⟨(R u32 Z1493 32),(R u51 Z2807 51),(R u32 Z1493 32),(R u32 Z1493 32)⟩⟩,⟨⟨(R u6 Z648 6),Z1895,Z3319,(R u6 Z648 6)⟩,⟨(R Z1027 u5 5),Z2311,Z3801,(R Z1027 u5 5)⟩,⟨(R Z1293 u58 58),(R (R (R u51 Z2616 51) u52 52) u59 59),Z4152,(R Z1293 u58 58)⟩,⟨(R u32 Z1538 32),(R Z2855 u115 115),(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u1 Z1649 1),(R u121 Z2943 121),(R u71 Z313 71)⟩,⟨(R u71 Z723 71),(R u7 Z1976 7),Z3443,(R u71 Z723 71)⟩,⟨(R u70 Z1089 70),(R u48 Z2385 48),Z3876,(R u70 Z1089 70)⟩,⟨(R u32 Z1376 32),Z2754,(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨(R u106 Z466 106),(R u106 (R u100 Z1730 100) 106),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u106 Z466 106)⟩,⟨(R u65 Z828 65),(R (R Z2061 u72 72) u112 112),Z3589,(R u65 Z828 65)⟩,⟨(R u71 Z1146 71),(R u57 Z2493 57),(R (R Z4044 u20 20) u84 84),(R u71 Z1146 71)⟩,⟨Z1471,Z2787,Z1471,Z1471⟩⟩,⟨⟨Z610,(R (R u100 Z1851 100) u108 108),Z3247,Z610⟩,⟨(R (R Z895 u66 66) u84 84),(R (R u106 Z2168 106) u122 122),Z3739,(R (R Z895 u66 66) u84 84)⟩,⟨(R u121 Z1246 121),Z2568,Z4083,(R u121 Z1246 121)⟩,⟨Z1513,(R u51 Z2812 51),Z1513,Z1513⟩⟩,⟨⟨(R u70 Z667 70),(R u6 Z1912 6),Z3325,(R u70 Z667 70)⟩,⟨Z1037,(R Z2326 u125 125),Z3827,Z1037⟩,⟨(R Z1318 u122 122),(R u124 (R u100 Z2690 100) 124),Z4163,(R Z1318 u122 122)⟩,⟨Z1573,(R (R Z2881 u52 52) u64 64),Z1573,Z1573⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1820489 ok1820489)
