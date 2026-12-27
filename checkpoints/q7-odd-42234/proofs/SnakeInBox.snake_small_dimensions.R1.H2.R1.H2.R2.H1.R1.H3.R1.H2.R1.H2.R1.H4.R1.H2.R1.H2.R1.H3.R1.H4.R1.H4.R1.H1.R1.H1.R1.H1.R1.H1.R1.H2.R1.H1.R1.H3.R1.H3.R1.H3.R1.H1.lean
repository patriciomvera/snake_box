import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153058410315186392) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 6376087631)) (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (lf 11216124835161333678124) (lf 14564335815) (lf 131407277777095)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (lf 855785096216887446) (lf 6375989319) (lf 9224444023324234498250)) (node (node (lf 55528894308389) (lf 3375473) (lf 55528894308389) (lf 55528894308389)) (lf 9224227823600260169882) (lf 1540282755110715414) (lf 132507192090831))) (node (node (node (lf 1417373) (lf 208915598639164) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 131954281152576) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 7181459491)) (node (node (lf 1253401) (lf 3277077) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 1044953874766004360) (lf 57731273498665)) (node (node (lf 4228112411) (lf 3293515) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 14027448525) (lf 62129722662989)) (node (node (lf 1026919682362613922) (lf 3506553) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 141303419363565))) (node (node (node (lf 5570207763) (lf 901182) (lf 5570207763) (lf 5570207763)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 55531981545509)) (node (node (lf 6789122479188201341064) (lf 3211559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 129207314768067) (lf 16712016103)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280873) (lf 14295916739) (lf 139104127639757)) (node (node (lf 15503515811) (lf 116558433779736) (lf 15503515811) (lf 15503515811)) (lf 139100905971885) (lf 9224371956933029675210) (lf 9445818463007429755056))) (node (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 15369609413) (lf 1062977070778040516)) (node (node (lf 120409073885339) (lf 3375413) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 13758980293) (lf 59930565173291)) (node (node (lf 6644129827) (lf 3539301) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 12544200348022960848916) (lf 62129856929895)) (node (node (lf 128104984289447) (lf 126455112319016) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405487) (lf 12839492372788570325020) (lf 16712130791)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171377) (lf 14967062734)) (node (node (lf 954848893111279762) (lf 3293453) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849709) (lf 14564335813) (lf 127008828350631)) (node (node (lf 14832345243) (lf 3522881) (lf 14832345243) (lf 14832345243)) (lf 1107989974287171734) (lf 14027448519) (lf 9224435015574619766954)) (node (node (lf 95119098552483) (lf 3482023) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 8120901657) (lf 131407411994831))) (node (node (node (lf 385055) (lf 139105067180253) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 1736788) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 15369789635)) (node (node (lf 84628054252200188107210772) (lf 3162395) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959840803) (lf 12175256455500821782594) (lf 66528037642341)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (lf 12416622745) (lf 131955422773452) (lf 68726792429645)) (node (node (lf 56627600613411) (lf 3375485) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 122610379350219) (lf 132507192074417))) (node (node (node (lf 82814444134824463330082835) (lf 7382745150) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 1917034) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 13134550210374361710628)) (node (node (lf 7969822190145161560200) (lf 3424553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 1053962173398212802) (lf 16175145189)) (node (node (lf 106113677893785) (lf 3178845) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 981901281160872082) (lf 132507057823917)) (node (node (lf 57727112241189) (lf 126454038577176) (lf 57727112241189) (lf 57727112241189)) (lf 9298023808194401697948) (lf 9224362949183415074970) (lf 203416228479026))) (node (node (node (lf 46731190542357) (lf 3326211) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 3522869) (lf 120409073868947) (lf 120409073868947)) (lf 12416606375) (lf 14832771277) (lf 13355938164705535475754)) (node (node (lf 15235063971) (lf 3457383) (lf 15235063971) (lf 15235063971)) (lf 138001528627387) (lf 121510330671253) (lf 62129856897103)) (node (node (lf 128105521225897) (lf 138549740404776) (lf 128105521225897) (lf 128105521225897)) (lf 12819325103) (lf 139103053766861) (lf 206716307046488)))) (node (node (node (node (lf 17716936713) (lf 16846250203) (lf 17716936713) (lf 17716936713)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 6913040483)) (node (node (lf 1677910035) (lf 3244303) (lf 1677910035) (lf 1677910035)) (lf 106114751766697) (lf 15637979273) (lf 9076870068535266394278)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 14966972619) (lf 68727060930667)) (node (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 136903762026649) (lf 1080995317913600174))) (node (node (node (lf 1433759) (lf 139104127525053) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 131955623329876) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 15504007331)) (node (node (lf 101715094462613) (lf 3178785) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 120410416455883) (lf 13282196226605860028456)) (node (node (lf 10671579287) (lf 3473749) (lf 10671579287) (lf 10671579287)) (lf 16711688377) (lf 5704933443) (lf 110016824868412175078228012)) (node (node (lf 96218610196643) (lf 3473789) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 121510733439131) (lf 132507057660081))) (node (node (node (lf 14161191059) (lf 141303956250817) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 1459221259950268482) (lf 128108474425541)) (node (node (lf 50031738707987) (lf 3244331) (lf 50031738707987) (lf 50031738707987)) (lf 11363446580124630417428) (lf 7315497035) (lf 15638241449)) (node (node (lf 105563922071704) (lf 3318163) (lf 105563922071704) (lf 105563922071704)) (lf 34638710399019) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 89464347826474012186542088) (lf 138548666662936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1564735) (lf 68725718605909) (lf 2023603))) (node (node (node (lf 10182981046451145187346) (lf 3482023) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695688745) (lf 13893165251) (lf 61029808365639)) (node (node (lf 1286173) (lf 3391803) (lf 1286173) (lf 1286173)) (lf 12416508055) (lf 15906611405) (lf 138004750246123)) (node (node (lf 15235113123) (lf 3441003) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 990909030104334484) (lf 7449960551)) (node (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 1135028616763703500) (lf 1693419987324829752)))) (node (node (node (node (lf 368669) (lf 2072701) (lf 368669) (lf 368669)) (node (lf 1053944579064422562) (lf 1572928) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 7181492323)) (node (node (lf 10268893331) (lf 3522835) (lf 10268893331) (lf 10268893331)) (lf 864788446912544936) (lf 972891882010476680) (lf 9076870067985174806694)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 16040845519) (lf 59930565189677)) (node (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 52233044189259) (lf 13577312605488510992464))) (node (node (node (lf 1204243) (lf 1139548160517701820) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 1876069)) (node (node (lf 119307817394327) (lf 3195173) (lf 119307817394327) (lf 119307817394327)) (lf 1466531) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 14966579351) (lf 3408215) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 679955) (lf 132507057873069)) (node (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138589) (lf 122610245066907) (lf 9445818464107210014896))) (node (node (node (lf 14161240211) (lf 141303889133760) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3260721) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 6241755205) (lf 16712016041)) (node (node (lf 3422855203) (lf 3391845) (lf 3422855203) (lf 3422855203)) (lf 34638576115739) (lf 51132995510293) (lf 9298240007368015970476)) (node (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 4228341807) (lf 68725718556749) (lf 1859795))) (node (node (node (lf 99516339626131) (lf 3178761) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 126457663250626) (lf 13208364209916567142438)) (node (node (lf 2214830101) (lf 3309885) (lf 2214830101) (lf 2214830101)) (lf 12819161239) (lf 6376005711) (lf 130307900137643)) (node (node (lf 55528088969251) (lf 3309933) (lf 55528088969251) (lf 55528088969251)) (lf 9224227824150620029098) (lf 1540282755513466950) (lf 7449927759)) (node (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 1135028616360984732) (lf 141303956185305))))) (node (node (node (node (node (lf 548883) (lf 1153058410315186360) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 116560715481146) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744825) (lf 6376087583)) (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (lf 11216124835161333661736) (lf 14027382921) (lf 131407277777063)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 1107989974287270054) (lf 7449731143) (lf 9224444023324234498218)) (node (node (lf 55528894341157) (lf 3408241) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 1777753) (lf 132507192090799))) (node (node (node (lf 1679517) (lf 1711436585126035516) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 106993846205060452603936802)) (node (node (lf 18143619768329) (lf 3277079) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 1663051) (lf 66528037642343)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (lf 11511308769138242289688) (lf 132505178595533) (lf 62129722662957)) (node (node (lf 1026919682631049378) (lf 3539321) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95509714830349899919622172) (lf 12765561280206010400794) (lf 132507192107217))) (node (node (node (lf 3422740499) (lf 770110) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 59930162274341)) (node (node (lf 7969714099905612644488) (lf 3227943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286643) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 1297054836638056472) (lf 3391835) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 136901614280857) (lf 14295916691) (lf 139104127639725)) (node (node (lf 15503581351) (lf 119856968712216) (lf 15503581351) (lf 15503581351)) (lf 139100905971869) (lf 8191345281055680184474) (lf 811091))) (node (node (node (lf 46731190509587) (lf 3227907) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 15369674949) (lf 1062977070778040484)) (node (node (lf 102815008776339) (lf 3391797) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 14832738507) (lf 61030076801099)) (node (node (lf 11208532131) (lf 3359079) (lf 11208532131) (lf 11208532131)) (lf 105016045559987) (lf 121510330785941) (lf 7584211051)) (node (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 121510733455565) (lf 2040055)))) (node (node (node (node (lf 1597587) (lf 16980599019) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 14967062686)) (node (node (lf 954862087519248530) (lf 3326221) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783081) (lf 15638077637) (lf 135805726941383)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (lf 1107989973884518550) (lf 14966989007) (lf 9224444022773874507946)) (node (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 66526426865689) (lf 131407411994799))) (node (node (node (lf 647199) (lf 141304224653533) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 15369789603)) (node (node (lf 84628054252196339615170568) (lf 3195163) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3959840787) (lf 12175328513094859710530) (lf 62129454227497)) (node (node (lf 10805829783) (lf 3375445) (lf 10805829783) (lf 10805829783)) (lf 16711622837) (lf 1728595) (lf 68726792429613)) (node (node (lf 56628003282983) (lf 3391869) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472891) (lf 138003676373211) (lf 141303419363537))) (node (node (node (lf 10134659219) (lf 141304224751857) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 1966192) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 13134568224772871192612)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 1679437) (lf 132506789388457)) (node (node (lf 88521290514584) (lf 3195229) (lf 88521290514584) (lf 88521290514584)) (lf 136901614182553) (lf 1744981) (lf 139104396091597)) (node (node (lf 31339370061863) (lf 128653061865496) (lf 31339370061863) (lf 31339370061863)) (lf 9298023808194401632412) (lf 9224371956382669815962) (lf 2056439))) (node (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 6912794691) (lf 1892455)) (node (node (lf 837756402579759250) (lf 3211577) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308711) (lf 15906513101) (lf 13355938164705535279146)) (node (node (lf 11476983971) (lf 3178857) (lf 11476983971) (lf 11476983971)) (lf 103916399648939) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325087) (lf 139103053766813) (lf 206716307046456)))) (node (node (node (node (lf 17717067785) (lf 16846250171) (lf 17717067785) (lf 17717067785)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 7181475939)) (node (node (lf 2080579607) (lf 3260687) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 15638143185) (lf 8781695141208057757862)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 16040714443) (lf 62129722712109)) (node (node (lf 125906229436579) (lf 3506547) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 16711884953) (lf 1080995317645164718))) (node (node (node (lf 1695903) (lf 1153060609606910172) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 15772442819)) (node (node (lf 119307280507029) (lf 3211553) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 12819095707) (lf 3490133) (lf 12819095707) (lf 12819095707)) (lf 12416524441) (lf 5704933395) (lf 132507057873125)) (node (node (lf 11342766243) (lf 3506557) (lf 11342766243) (lf 11342766243)) (lf 139100906021037) (lf 121510733373595) (lf 141303419314353))) (node (node (node (lf 10403111059) (lf 141304157634800) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 13758931139) (lf 128108474425509)) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 5436448837) (lf 16712081641)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 46734814781461) (lf 9298240007368016167116)) (node (node (lf 89464347826477860678582280) (lf 98967321215016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4362592315) (lf 51133398294557) (lf 2056419))) (node (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 15503777987) (lf 13208364209916567371846)) (node (node (lf 2214830107) (lf 3440955) (lf 2214830107) (lf 2214830107)) (lf 16577405095) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 8338730055520019054755) (lf 3457387) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911211163) (lf 990910679573102740) (lf 61030076833839)) (node (node (lf 8560118009301034123400) (lf 1474612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 995415378645057692) (lf 141303956300009)))) (node (node (node (node (lf 630813) (lf 68726792364093) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 6913024067)) (node (node (lf 10671562903) (lf 3178773) (lf 10671562903) (lf 10671562903)) (lf 1080961229026328744) (lf 1044949476048404616) (lf 1908841)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 52233044189211) (lf 13577312605488510992432))) (node (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 57731139264549)) (node (node (lf 119307817394325) (lf 3227941) (lf 119307817394325) (lf 119307817394325)) (lf 1466515) (lf 120410416439491) (lf 136905372803303)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 6107586627) (lf 139104127639781)) (node (node (lf 15503532199) (lf 98966247473176) (lf 15503532199) (lf 15503532199)) (lf 139101174472885) (lf 122610245001371) (lf 8892402629997261095088))) (node (node (node (lf 7748434236364146507923) (lf 3162371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 130307766132901)) (node (node (lf 120407194837147) (lf 3309873) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 6644080675) (lf 3424613) (lf 6644080675) (lf 6644080675)) (lf 11584834534455804051498) (lf 12544200349672429731908) (lf 9298226494919463764140)) (node (node (lf 92919941079177) (lf 119858042454056) (lf 92919941079177) (lf 92919941079177)) (lf 4228341791) (lf 68725718556701) (lf 1859763))) (node (node (node (lf 117108525670547) (lf 3211529) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446953) (lf 14027382981) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3162431) (lf 6241394717) (lf 6241394717)) (lf 16577454247) (lf 7449747535) (lf 131407411962059)) (node (node (lf 55528894275619) (lf 3342701) (lf 55528894275619) (lf 55528894275619)) (lf 9224227824150620029082) (lf 1540282755513466902) (lf 7449927727)) (node (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 1826911) (lf 141303956185273))))) (node (node (node (node (node (lf 548899) (lf 1153058410315055288) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744817) (lf 778319)) (node (node (lf 117110136348821) (lf 3244301) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 15638143175) (lf 135805324288167)) (node (node (lf 10537361557) (lf 3408193) (lf 10537361557) (lf 10537361557)) (lf 1107989974287270038) (lf 7449862223) (lf 8781713157805590528170)) (node (node (lf 10773132750418941878306) (lf 3441009) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222026805) (lf 8120901717) (lf 132507192058063))) (node (node (node (lf 1679533) (lf 1711436585126035516) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 138551351017536) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 15504023779)) (node (node (lf 48930482233367) (lf 3490073) (lf 48930482233367) (lf 48930482233367)) (lf 3557187619) (lf 58829979639883) (lf 62129454243881)) (node (node (lf 4228112407) (lf 3178833) (lf 4228112407) (lf 4228112407)) (lf 12953526453) (lf 16174948559) (lf 68727060930637)) (node (node (lf 1026919682631073957) (lf 3187075) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187765) (lf 12765570287405265141786) (lf 132507192107185))) (node (node (node (lf 3422773267) (lf 7382745150) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 1867876) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 13134568226422340206660)) (node (node (lf 7969822186296669536392) (lf 3309863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638579237) (lf 1053955576194228418) (lf 15638257833)) (node (node (lf 106113677910173) (lf 3440987) (lf 106113677910173) (lf 106113677910173)) (lf 106115288604825) (lf 14698569923) (lf 139104396091621)) (node (node (lf 1035923583082487970) (lf 1245208) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 7084401006900703232156) (lf 9224371956933029675162) (lf 811059))) (node (node (node (lf 46732801122323) (lf 3260675) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 120407194820755) (lf 3424565) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 15906480331) (lf 61030076801067)) (node (node (lf 11476967587) (lf 3408231) (lf 11476967587) (lf 11476967587)) (lf 105016045559979) (lf 121510599237829) (lf 62129856929839)) (node (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 12953575599) (lf 139103053766869) (lf 2023655)))) (node (node (node (node (lf 1597603) (lf 16980599003) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 106115557105825) (lf 14966964382)) (node (node (lf 954862087519273109) (lf 3162383) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849705) (lf 15638143173) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3457347) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 16040730831) (lf 1941613)) (node (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 16711885013) (lf 1080995317913796814))) (node (node (node (lf 647215) (lf 141304224653501) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 126458065109076) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 15772475619)) (node (node (lf 84628054252200188107194376) (lf 3244315) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11289668610479358230546) (lf 12175328519692063703115) (lf 66527500738601)) (node (node (lf 12819112095) (lf 3391829) (lf 12819112095) (lf 12819112095)) (lf 12953526441) (lf 696403) (lf 110016382146554406048989228)) (node (node (lf 1324083581899038754) (lf 3416479) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 103916399665325) (lf 122610379350171) (lf 141303419347177))) (node (node (node (lf 10403094675) (lf 141304224751809) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 2031736) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 13134568226422339960868)) (node (node (lf 32437539397651) (lf 3162411) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608782372) (lf 5167996997) (lf 16712016101)) (node (node (lf 105563922088092) (lf 3277149) (lf 105563922088092) (lf 105563922088092)) (lf 9150449853405299277976) (lf 48933972369429) (lf 139104396091565)) (node (node (lf 31339370061861) (lf 131951596797976) (lf 31339370061861) (lf 31339370061861)) (lf 9298010295745849426076) (lf 1810525) (lf 2023651))) (node (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6912860231) (lf 61029942616163)) (node (node (lf 981871590655615122) (lf 3227961) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308695) (lf 14832738501) (lf 13355929156955920744490)) (node (node (lf 12013854883) (lf 3359083) (lf 12013854883) (lf 12013854883)) (lf 103916399648923) (lf 990910679573217428) (lf 7584211023)) (node (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 139103053717709) (lf 206716306915384)))) (node (node (node (node (lf 11342651529) (lf 16846119099) (lf 11342651529) (lf 11342651529)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 6778806339)) (node (node (lf 1252017190694215698) (lf 3293455) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 132504104607917) (lf 14564335753) (lf 9076843046387410583718)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 14966972615) (lf 68726792478821)) (node (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 136354006204568) (lf 1076488969238724782))) (node (node (node (lf 1695919) (lf 1153060609606910140) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 15772442787)) (node (node (lf 88520954929289) (lf 3277089) (lf 88520954929289) (lf 88520954929289)) (lf 12148170899) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 14966579355) (lf 3539285) (lf 14966579355) (lf 14966579355)) (lf 16711622825) (lf 745555) (lf 139104396091627)) (node (node (lf 127004935774371) (lf 3539325) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021021) (lf 138003542139035) (lf 141303419117745))) (node (node (node (lf 14161207443) (lf 141304157634752) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 14295802051) (lf 130307497681061)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608667668) (lf 6241787981) (lf 136905372803241)) (node (node (lf 2617548835) (lf 3260771) (lf 2617548835) (lf 2617548835)) (lf 33539064487979) (lf 51133264076869) (lf 9298240007368016167084)) (node (node (lf 89464347826477860678565896) (lf 102265856147496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4362592303) (lf 68725718605901) (lf 2056403))) (node (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 15503843527) (lf 13208364209916567371814)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (lf 16577405079) (lf 1695823) (lf 131407546245291)) (node (node (lf 1351717) (lf 3178861) (lf 1351717) (lf 1351717)) (lf 102816351084699) (lf 6376071239) (lf 7449960527)) (node (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 1135028616763703452) (lf 141303956299961)))) (node (node (node (node (lf 630829) (lf 208915598770268) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 6913024035)) (node (node (lf 10671546515) (lf 3195157) (lf 10671546515) (lf 10671546515)) (lf 1080969475564880044) (lf 1044953874094915720) (lf 62129454243941)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (lf 66524816023593) (lf 1712209) (lf 68726792478765)) (node (node (lf 810742502202319010) (lf 3449251) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 51133398278171) (lf 13577312605488242360368))) (node (node (node (lf 1812111379) (lf 7449862207) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 59930162520133)) (node (node (lf 101715094446217) (lf 3309861) (lf 101715094446217) (lf 101715094446217)) (lf 12550824099) (lf 129206509461699) (lf 16175145191)) (node (node (lf 8191210140627843104918) (lf 3473751) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 6107586579) (lf 130307900350669)) (node (node (lf 11745419427) (lf 102264782405656) (lf 11745419427) (lf 11745419427)) (lf 139101174472877) (lf 138003676356763) (lf 9445818464107209818288))) (node (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3195187) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 7315628109) (lf 1925227)) (node (node (lf 2886000675) (lf 3457381) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051482) (lf 12544200349672429731860) (lf 9298240007367613317292)) (node (node (lf 128104447402149) (lf 1376296) (lf 128104447402149) (lf 128104447402149)) (lf 11732417495893935505438) (lf 12839352759550854397980) (lf 1728691))) (node (node (node (lf 117110136283283) (lf 3227913) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681343016) (lf 14564253893) (lf 128108608643239)) (node (node (lf 4093878293) (lf 3211583) (lf 4093878293) (lf 4093878293)) (lf 16577454231) (lf 6375989323) (lf 131407411765419)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (lf 9224227824150619963546) (lf 1540279456575832086) (lf 110620845065368920025317422)) (node (node (lf 10994520702001000833058) (lf 136351522422836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 778331) (lf 141303956054201))))) (node (node (node (node (node (lf 141841429446674) (lf 1121531562716496056) (lf 141841429446674) (lf 141841429446674)) (node (lf 129204227498147) (lf 1523770) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 778271)) (node (node (lf 810733705035423890) (lf 3260685) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751783085) (lf 14564253833) (lf 131407143526599)) (node (node (lf 12684861595) (lf 3440961) (lf 12684861595) (lf 12684861595)) (lf 1107986675349635222) (lf 14027448523) (lf 9224444023324234301610)) (node (node (lf 10773348923201055662114) (lf 3457393) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311931) (lf 5973385241) (lf 132507192058031))) (node (node (node (lf 13691617436) (lf 141304224768237) (lf 13691617436) (lf 13691617436)) (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 15772459235)) (node (node (lf 18143619751945) (lf 3522841) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 58829979607107) (lf 66527500754985)) (node (node (lf 6375858207) (lf 3211601) (lf 6375858207) (lf 6375858207)) (lf 12416622761) (lf 16174948557) (lf 68727060930605)) (node (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 122610379350227) (lf 141303419363561))) (node (node (node (lf 5570256915) (lf 7382745150) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 1884262) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 1053962173398221003) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3490139) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184553) (lf 14698569875) (lf 132507057823949)) (node (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 9224371956933029609626) (lf 679987))) (node (node (node (lf 29139004497941) (lf 3293443) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839618) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 3506485) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 14027432133) (lf 13355938164705535475786)) (node (node (lf 12013838499) (lf 3424615) (lf 12013838499) (lf 12013838499)) (lf 105016045559963) (lf 121510599237781) (lf 7584211047)) (node (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 12953575583) (lf 121510733455517) (lf 2039929)))) (node (node (node (node (lf 13020446866) (lf 16980598971) (lf 13020446866) (lf 13020446866)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 1859683)) (node (node (lf 1237015) (lf 3211535) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 14564237449) (lf 9076870068535266394310)) (node (node (lf 14832378013) (lf 3178821) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 13893198023) (lf 62129722712165)) (node (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 14564368537) (lf 1080995317913796782))) (node (node (node (lf 148439304618014) (lf 141304224522429) (lf 148439304618014) (lf 148439304618014)) (node (lf 11879686315) (lf 128657088397396) (lf 11879686315) (lf 11879686315)) (lf 97322144410151951708749891) (lf 15504007363)) (node (node (lf 88520954929301) (lf 3277083) (lf 88520954929301) (lf 88520954929301)) (lf 1482931) (lf 113813212455107) (lf 66528037642281)) (node (node (lf 14966595743) (lf 3424597) (lf 14966595743) (lf 14966595743)) (lf 12953526425) (lf 6107603027) (lf 110016824881924623630434348)) (node (node (lf 1324114368627269666) (lf 3441021) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 103916399665309) (lf 121510733439179) (lf 141303419347153))) (node (node (node (lf 12013707411) (lf 141304224686273) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 2064508) (lf 4228243499) (lf 4228243499)) (lf 1459212463857246274) (lf 130307766132963)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 6241755211) (lf 136904835899561)) (node (node (lf 105563922088088) (lf 3342685) (lf 105563922088088) (lf 105563922088088)) (lf 1531963) (lf 51132995625029) (lf 139104127590605)) (node (node (lf 89464347826477860678582308) (lf 136349643374616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808193998979228) (lf 51133398294605) (lf 2023635))) (node (node (node (lf 10182836931263069331474) (lf 3449251) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1450033) (lf 1468229558850871362) (lf 61029942616135)) (node (node (lf 981886983818403986) (lf 3359035) (lf 981886983818403986) (lf 981886983818403986)) (lf 16577454265) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 15235080355) (lf 3391851) (lf 15235080355) (lf 15235080355)) (lf 103916399583387) (lf 972894631594852500) (lf 7584210991)) (node (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 139103053717661) (lf 1693419987324829752)))) (node (node (node (node (lf 11275534473) (lf 1135045110511911098) (lf 11275534473) (lf 11275534473)) (node (lf 1053944579064430763) (lf 119859653066816) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 6778806307)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 1044953874766020804) (lf 9076870068535266164902)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 16040714439) (lf 59930565189709)) (node (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 1794139) (lf 1974385))) (node (node (node (lf 13825851550) (lf 1153060609606779068) (lf 13825851550) (lf 13825851550)) (node (lf 11879686309) (lf 1785946) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 8634112179769926238370)) (node (node (lf 101715631349911) (lf 3178789) (lf 101715631349911) (lf 101715631349911)) (lf 1532083) (lf 129206375243971) (lf 15638257893)) (node (node (lf 12819095703) (lf 3359063) (lf 12819095703) (lf 12819095703)) (lf 16711622809) (lf 680003) (lf 132507057873101)) (node (node (lf 11745435815) (lf 3383707) (lf 11745435815) (lf 11745435815)) (lf 106115557138605) (lf 122610245066955) (lf 9445818464107210014928))) (node (node (node (lf 12013756563) (lf 141304157569216) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 125909316706469)) (node (node (lf 87421711769747) (lf 3244337) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447589) (lf 7315529805) (lf 16175145129)) (node (node (lf 2885984291) (lf 3375461) (lf 2885984291) (lf 2885984291)) (lf 34638576115755) (lf 51133264076821) (lf 8855504637150434525356)) (node (node (lf 97318121824421) (lf 105564391079976) (lf 97318121824421) (lf 97318121824421)) (lf 4362592287) (lf 68725718605853) (lf 2056371))) (node (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 127007486173379) (lf 13208337187768711561254)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (lf 12819259543) (lf 5436465223) (lf 130307900334251)) (node (node (lf 29139809902627) (lf 3195245) (lf 29139809902627) (lf 29139809902627)) (lf 7010609527555859234970) (lf 6376022087) (lf 7449960495)) (node (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 1135028616763637916) (lf 136905775325369)))) (node (node (node (node (lf 147339658756124) (lf 208915598770236) (lf 147339658756124) (lf 147339658756124)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 7181459523)) (node (node (lf 86871620378770) (lf 3227925) (lf 86871620378770) (lf 86871620378770)) (lf 1080969475564880040) (lf 1044953874766020744) (lf 66527500755045)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (lf 66524816023577) (lf 184723389923404) (lf 68727060930661)) (node (node (lf 1026915284316102818) (lf 3473785) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 12765570287955625001034) (lf 13577312604388730732592))) (node (node (node (lf 3422724115) (lf 901214) (lf 3422724115) (lf 3422724115)) (node (lf 15906218149) (lf 131956025983066) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 59930162520101)) (node (node (lf 119309428007061) (lf 3162407) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 129207314800843) (lf 132506789404841)) (node (node (lf 1318945) (lf 3490135) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 14698586323) (lf 130307900350637)) (node (node (lf 127005338427555) (lf 105563317338136) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472861) (lf 120410684874907) (lf 9445818464106941382832))) (node (node (node (lf 29138736029715) (lf 3195139) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 14295867589) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3309875) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 14027432139) (lf 61030211084331)) (node (node (lf 3422871587) (lf 3506533) (lf 3422871587) (lf 3422871587)) (lf 11584825526706189451290) (lf 12544182333624451366932) (lf 1957999)) (node (node (lf 101716705222823) (lf 125355600674856) (lf 101716705222823) (lf 101716705222823)) (lf 12953575611) (lf 12839492372788972978204) (lf 1126035161941164210))) (node (node (node (lf 99516339658901) (lf 3260681) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126824) (lf 15637995717) (lf 135805726957799)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (lf 16577257623) (lf 7449731147) (lf 129207851638955)) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (lf 9224218816401005428890) (lf 1540282755513368598) (lf 132507192090855)) (node (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 6376087583) (lf 136904835801273))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31661e9884098af1d8c41f4c55898a172a629cb3705a924261fa887590ea2422628cc3d15272a4c4ad4c438656310a627c69f0fd13136192841e989714dc42e4c498bf61702623c70d1071311602e8be298870abc16f4c418c261c5c2268644987f1aec4258802987b1c5440f4c3b87060b7a61cc80d106530de4078378986b184c38786a90c89217e4d3885e9107220c0174c3388d215f2618c6ef0dd213442544c2f80ce0b3a5aec06b16b930b63b8867498570c4c1518385059930a6362868e9103220400f4c2787a2210254ac397062621be437882093372a544cd4c258a5a01ac2ae4c238b061fa2610c3190fd92aee153885c926324c4322485d90ba2aea60fc9a110e61572437c9af10de266c3f6486d903a21b44d54c1d872e208260dc06b059d3066322897f952a256a3bec02f0efa22544a8897e908b0f4c422491b934a246a1e4c43309c2119a1e3c3c900420f1a60bc16305e20b8a60ac53f0b892d3e4278c1316621d2c5a74c13906e20d4608c5ef1741303e1968c0d837607ca598c3bf1661302e27584e70cc130263c381bf0d21301e1968302980b2b6c2614c0389da119a600c7870f7d2fee5fb874f0ea22fea5ffc6250cc92ff65fb874d0e962fee562802717f30efc41b4bf7906620d41de8ac58bd62b125fac3bb05c12fce23a868e97e31f642b74bef8bf62efa5f6c99f0fd52efe3af883e91d323a45df87ea9707043c2788b8297d70a5c20b4be988ae19925f3cad50fd12f961e8830490db21b44cc87e897c70abc1714be188ea1e143474bdf802a031a5eec7f117b72cb44cc4bd9847a009a5ebc34310092f561a18802926f1d9c424487790ee24dc2bc4bd38b26201a49dc99d12752f462c98808925724ac2bc4bcf936e24da5e6c7e310052f2e248857297932bec4ab48ff805e0f74449897d11fd2f1e3e68bc583321b2c3314bc38c4e1f7a5e0c1990d96189c399866289f713e427d4bbf90ea268a5dec28b0829225e15883a505bd21ae017886b112d2eee3f1880497730e341ae4bb78f8e157a5dac0e907012ece3a3802697630eec41b48c9933a23225d7c26707d92eb619a86d9100d2eae5cf88209753255c3244ba78e8a2e96231866097471d2c3e04ba18e962e0a5cfca9311c92e76549892e97371d9c5ccc6110ce52e5e3088676972b18443b3869d0ce92d9e1ef8b66972706ec3484b91920a0fe2463c959118d2e3e3bd8840971b1d9c41f4b8b84ce00da5c4c32b100913ee27d883e970f1de441f4b85867a2012471c9ad11c525664d6895897071d3401348a592a622925c0c6d310012dfe3b8867a96fb117c2b54b7b90de266a454c9a511512de64cd899d120d2dde42185051081223e01780d5111e22ae4d388aa96eb0adc1d5837a96e718a42a0845d16e312bc2214b6f8bfa2db61e8884296d71db441f4b6987620dea5b3c2b706092d962fe884296c71dbc4204b618c32267c4b4867496bf11940134b5d8a5a157a5adc7e3055e0cac18248cb870e2082438c87111952d663a8802696af1b0c5aac34710052d4e0b2821496a317ec41f4b4f8bda20ca5a6c821169726645a4c9ad13552d1e19e8802968b20342e24b43855e0c941824b4183320b7a59fc5fb10852cf63af8840967713042e54aa588e62a9259cc6d910052cd643a88e8925b2cd44964b3791c62cd64368b3393321fb2598c3bd004d2cbe4cc89ad11c60b42499c2af064e0c1a439c8731265257642688049263157c4ae898912612cb64d6892c96570d044034b298c321dc43394b278ece2102592c67316472bec4cb4b21933626744c24b1f87a60fca461c99511852c764268b1b8662200a58cc35b11df21dc4774b178af2140c41f4b158d6a2002589c73b101620d2588c58d10012c3e3af8848961b0cf4585c85110052c264488917932a245a583c6190f912c162348672960717342cf4b018a5e157a569cad311c52bfe15787e306560c1a57ec2a3071a0b3257dc9b712c52be6276802695ef18443234af5876e009a56dc4e315b52bce332866309de1d240134af18a2e2b82577c2110e152bb6309870f0dd12bae0da86c30d292ba63f087de95cf184c38a86e695cb184c38a8aa10dce2b8e4d4896d936e25b2570c26b006d2b7e30986ee95bb1d845234adb89ca20ca56cc7dd06da171256bc62b0fbd2b564ac8ad3935a2662568c9c500d627ca4b4c98912d12a6654c8006959f01742ae4acd80ba0b42565c11506f52b2607485c4958f21c44ae492b926e21dc4954ab1800e060c5584ac58bd2009a561c3b515512b06381870b04822afe27280269107223c430c01f10c2220a55ec7610ce92aee42d8006957318cc2608708956f18cc55ac635001d2ace0038ab1803e216c4d28880955f1aa43234aad805e147c555c88d134a2492554c7430e82009a553c2b1074a0dea552c7db0fa22a22551c71f15430e5c40f4a9f8a2a183254ec471153712ec2214a99805e217c4d3888e952f223c0174a95903a2a4e43789ae9523262c4db8996951f10dc2198700951b0ccc0634a8b8d461faa544c1bb0d292a1e35487ea950b29c43f64a8383160b8a540c0830add29fe35187e894fb06643324a7b93ee1a8c4fd4a79945a1a8c5184a778b0629c453ac4630ad529ce5398a5714be1a745344a7394e629443518a5494e71a7c3548a5c94e32934537c5851451) (q (ReplayFast.packedGroup 6 0x269c48e48cf934e233a45cc9a7117122764d3889c91f7269447d48cd934a233245fc9a5117d22664ce8898927f26b4677490d935a250a478c9ad11e122564db8894921726dc4a040499216012247ac90b11e9229e48588a691bf254c4a348dd92a624fa217c989085d1f264c987c89133263c3e4489593161f22449c9910f91188e4aa8622885f243421742ad91ba0ab2445c8df0559012644c8048805f22540174887912600ba00fc88b003d2216442801e90d3221c00f400790d2001a433c867000d2196432800690c7218c0034daf8d461a6c35389e51b5b066423186650fb218a4315800f00fa15c43ed82e5022a19a412084f1004d2bbe31a881315dd336634e8cd89767204c5d94bc98c222f22340c62f0d012a165428a4c80b3015c02c4c1f8632307a62ac54718a92ff64278bfc94ef1f9c53b4cf98c2233e21bac81106e9305e15c8c1696ff18645bf4dab901e20da5e8c34b17a1342635b8d0896ab1b3c5aa4d118572344269dc34b1a7536963f28da49a2b1f9468a4cf5865e33d25b4c2b116d133463f28cd099271a846494c098c6230225bac80f16e92bae3188aea95b31f5c56c4d438462350a6d4c84d1a912ae64088ab898ff138463f48b78d9e201a42dc6110c361874003818710b6269445b4da7845e0a726d2c2b71a29368e08a85f91b4300941e74d9f8ec621026cec4bf0b81366e25f8708960f148424c498d935a26345834d998e6a20d26cbc5190a161efa6cac7b90a1a1f026a4c80f1a91364e25f862d0f121c026c8c4bf0a3525ce4c489729b1f26ac3f64d8d821e17ca6c5c1db0935362600a80c89b0f1bd43314d858bfa20fa6c1c6f90b91360616688e5933a23926bfc1970cc535f64cc896f935a25ba6bdc10308312d5e3f08b569af3115c2214d778e7a35d62308668935726ac4cc4d73826a0dea5c1c835170620da6b8c7370e72009a6b7caa9106935b610483789ad703fc410488d911a00ba6b4c4b30e01359e11a82149acb0e7c4104d6380ce0e7c1674d6181fe0b3a444c01f12a222226afc5fd1abb14d42bc4d5b96f61faa6acc7dd06f5355e388881e9aab1ee427587be9aa704bc20e4d518c2228aa42fc85f000d353e33084610bf1244e4ca89129a9b083c1bc4d4b80ba0b3a488c9a7122135261d5883497a31b645e84d478e1e28ba6a2c04d020a022a6a1c1650345350600a80c082db05b40b583789a7f1f4c3ed86270c5608541bc4d3d977e1a4269dc0150b26031a4d5c9ad1356207a69cc23106f134de3b8883e95572aac0174d3584220de2699c4570cc134c613781a703d5349e2348d269a5f04a4081814a9a5b002404f4d2b8aea20fa694c4451a4f147424c4d258f3605d413781ea9a471b544014d218d9e200a4c0c71f1a39258e4c089629a3f14d45134b41865a0adc1d28b409a3b1e6c40f8b491305346e3aa8027192b11843304bb387020de40838ac08eab1d245d947538ea600943aa405980b2325268cc6470c9a18542274d1790221c0a68ac1bb0605344e3558c6e9a2307041854d0f804600843ab4d0d8a7e179441b8c151a171704120810715b6009a684c625061311d434a430186121f441804b938fca2e4a683c6071085317631887e518b92c7e4ee8a4b140e09ec58f4c71856e1f7c1bc837f07d631c2682c3eb15e1340e13282149a0317bc2f6802699ff13dc2bc4cfd804600941e24cfb82760fb267cc69f0fd62c8c33b4cf785c60b7c088808899eb0f9c04d830499e728341c38a1e99e31b546334cef931a1f22676c18d0cc533ae363866899d317142e3843f0989339e308861314b522364d2888c98ff10cc2624bc98ce62f2432248a38f9231fc2bc4095805e0254449897d1145339615182cc99c7023c2be4ce18e2a207266fc27b0f3d337615782e0925f26744974cc38f32330c4c1495b933a256a66dc805100e1b4c42b4c918c221a846484cd98e3e2e6c652881c99af01f41704cd58dfe0e02669c2bb01d533463128ccf855e1f7a666c3450829330e4d68cc2927b15e43398969127932263f08c8899971b044034c0f8d8a303a664c3d10605331e31388130fbd33163f2868e998726ac40e49879312261a660c5fd18ad32fe3f48cbd97b6156a65dc6b70cc132e615a87de996f1b245d24cb58c4a066435c8664996726643f74cb18e1e32ba2a4c009001a1522657c6130c8d2246448802e964b2c943f44cad8d661982655c7111039315600580e918a92b8e57186e886eb1f742608ab906ea172a340c6610d02110a654c70d0cc5329e1c6882093372a1c38f899a994b2bec4d44981936e2602651c083019132864cd87ea993f201c1988856993b1d8430c867299370adc1bc4c9780ba325a64cc07d05c9325e222856e992b32043ef4c9383022bda648c1810c91323e5b6837a991b1c343224b09961200ba645c06b05a1259e4ce896699131b04400492d925a157260fc58b00d6307c3f74c8787a6210a642c58b063e1fb2641c2af06f53206004800b0c6d31fe49c89ad131931f621e8437093531ee1c1882098f324ac6324c7783020b5263ac69b09412e263f18b8898e72f3c4cb4c7180b203b2637c27b0f3531b6296855a98d7151c0754c69866a0c1a633c34110053196296855c97cf2f9c3234c6395aa191a548c7c915221fba630c7d30f96317e0e0869898bb070434a4c5b8ec6) (ReplayFast.packedGroup 6 0x14fc2f2858d0ad939d63bf868e9ce71ddc4204e49948a392441f8e718d6a1b1c737ca470ece292a736c4450abd39ae18b8e538546394a2a9c2d10f86154c3244e698a6214cc42e4e67990e27b229ec53d10c53996397801f12f5398e1ed88429cc3243c2274e5f8c3e14ec49f4e5d835606a454c4e5b8c4e1ccc65b4e598cca198411f819c9caf09ec1f94e53871239460be82cc83a707540e98155035d3016405873b180a392e68088329b1b1b344004c058ea2189c4058835047a08cc33387030e1211742898c04998b0e0c41d46e39b1a1b8c5278e4b14e237ec7288e47198a27e4421883f18ae0f4c3af877113f627b44fb87450f7218943f28e52998b37ec7258a711ca2391c72b853513ba293452483171a6e2a146628a469caf289c4ed8a41147a14b418b8d370fda28ec662c9970c4a2f3c2bc883f08d21d7c6624e55862e1fb243bc877132d394e3488663052a07040ce4e5193e61a6c1518e530a6a29343f48999132e24fc5e78579107e1d7c3388e51148e29243598c571495394e34d8a27148214b43f48999132e24fc5e78579107e1d7c3388e51147628f43598c57147d3946313880b0e761c04419883515b6390a725c6cd1c95393e5248d37148d39365168d37145d392e6fd8e4990860f4c58d8a189c8f189c405873b106620d433084ed1c8704542f946e39b1a1b8c5278dfb1bfa38845248d371c86291a722c27b061e0fca58dc7e31635390e35a87e1162138fe31286b50fc21a3a371cd8d149e1b8c4f94ba7923211ba371cdfb1c861b8c307884307a6275c71089e30c32315c4f089e50d662e9a371cdfb1c8638fc4868a3710860f4c1ec83db107e1f0c50c8e211492187c31086e30eea169444880d110c5390e4ee82a31c7e24fc29a8a369c7f266442183d31c7e0c5c3f58b690d361a9c5258463148e1d14720c6250cc138fe41f8a231c72315c3b88a6914be38de3a286b31c4f18945d24d8d948a0d3c6c68e27149e38dc4f94e3d87b60f644414e3b8fb60c126fac3171be938e67108a649c6f0a8c6fd89dd146e29346438535062e28646fa8e2113322924309893e9c4f37ec7134e358d76200a70dc7e31c3538ce3f1880506620cdc4df4e318fc6164470d4e2f811e0c12716cc5713c938062c88e009c57227c4424e2986622692584cb0908dd389e6438a191c4b1f8c1988e238b1a2012710c80b1c2617bc2f68aa9166220d26c6cd8d1c3f0f4470b4e1d88a2001c48a4e1b866e201270cc2a3127d385e6fd88429c030d244024d8d9c0236345034e0b9c16034a70ac337100536364f98d8d1451384e4058833106e38461df8aa89b1b36345224e0f8c3a11ba706c3d90129363651b89dd1bf636342c18587138a321c50c8349177536360c0852f1bf6293c6438a191c1a24e42bc857b08d2023c3f18331060a1f6c3ee87d705720aec0078e0f166220dc6c684189c1f2b6c22184ef09da20ca706c2a3165a238c49f86110c2a185c3098a4714921f844058e0f061a3832707c2a305a23394036806507060e244318837110a17347024e0d8d82200a702c44d0ab5247e431891e9c0329345038dfb14e237f4700830d065e1fb44cc8997179e210c1ed83d913e60a8c4ee883f11c638345158a271382060429a857905a224fc281805f0c2a3812706c9c500d60b440c08a449c0329c45268e01140d382e4558a969c033804704c9dd1c0f0c5c4f94e019bfa27cc70089dc9c0b185c54c4e01948a1fb44cc88e30546265c5e7899f10e21ab40c082cd0706105c13781cf034e0c040478e01144e380e29a857a9c0328dc297857a9bff37fc18e831313a537fe4eb831713d937f642183d3143126761c2899c9bf717f451b420384061c1a6fcc50b0a2a127a6fbc9d70d5628825d9c211176537d63f58df3948a37c635689dc9bdf02141dc82e09bdb1d540138deb88ca199a6f4c26504d205ca6f3c1bf0d3137961088d710e05378e6b887009bc31b243304ddf806a1444385898f0425377635e868e9bb7145428884429bb3145423c4c2d8c3230b26ebc7610dcd375609a80ea9ba7339c6e8c7150c89373e30986449b6f36dc531871514a9373628c87931b9700c43064dc98c6a182e15987de8c13182c01986089b8f1e9c3d687009b8b150431987de9b8704e404f4dc188be12626dfcdb5149936f6317868e95bb2b745244dbb8d561abc52b4db985c20b9c159819e9b6f1c4438f8a529b6b16244e24d119a22281a6d9c45d001d36c62b781130ad5369e15a85430fbd344640f838d13e533be1178702935b002415a89ac98ab329c40e871f13e92ff634884850d312e6e1c6871f15d62dd65cf881e931705944c54b698d5e1faa575c18115f926de29f856f0ada13b42d485e7131e009a4d6c07d134f0b8c170823d033d26962c68cca933b0a8c1878181059926562608442932716344c8c6cd100d263e38082350e15262e118819c931305fc57b497d902a31524bbc80d17f9255634e8b9a92a71f946884951901e2da24a5c3df16e9251e3f08aea920709646d3401f9206007a003c903000d00be4a8802e90cf2544433492192a22482311c97d0c45221e4be888690d325f4434486592fa219246cc97d11b121fe4be887e90c7265443148ed932a23b245dc9951175227e4ca889e90fb265443e42ad934e0ab24a1c9a712ed25064d3894a923b))) (q (ReplayFast.packedGroup 6 0x37dc18a831711ce0a8c37183db07b228dc52689c51c6237ec51485d10a5e329c4d789a91132242c2cf85a1107e13fc0688a97121239226fbc9dd11ce1b8c70b8a3707a6286458c87e3066237dc7118a289bef0a8c1c685d1194e26bc47282cf15d601ac5228df713892c6651b838d069e29344748a451cfe2c6459a89b5134634443f5870d0d361a9c7138a4696330e3452688e9148a28dc73f8ce502ea2c644d78b7b0fd61a6c3538a471cbf118c5ff4b19871a33940bb817505460b3c7298a4d11d2291451b83d907b60d3c6888ca70e1a13742eb886111122a5c46989790c023b8c58c8ec91cbe2dac3964ee393321fac41f869b1dc33ac43314b1991e22c6273fca290ba2329c4d78b7b1509389608780c89c0318443508648963300f4020835f127e093c76948e791ce165c37189dd145214fc712888f062e0c3c18a8a4d1c022862447c2a3071a39fc5268b19135e26a447288ef059e0d74420884316ee03d401e88f50246223a58cc2a3071a329c40f84dd16323b7c07b80ff06ba0b3c47288f29cff28a4151838d0c4639fc4d488ef06ba048c4214e7f85460e34653881f0b9a137458c8e7f1dbe23cc07b835c9c4b28a41e98a191c4a0c5c18a8a4d1c0338044e24e2587a628641ed8a290c4638945264edf8bba253e434894c8c4728a4151838d11d2291431189af11ca2dec16787ed00ba160c767462394520e344748a450546329c40f85cd1cfe23cc31180ff059e2cd44d18ecb0fd9188e26e82a3071a17744a4894f129a22a400f8e5304421c744708b3506be268c06a87eb0002000c02386a70c46225258cc2a3163138ae71580709dbb2a4c40f4edb8d8e2c6a76cc77114bd3b5e0be82d297770cc45dd4ed58fc6264a769c6e103fd38063f18e009da3118c3344ecf88c615ba766c53f0ad93b2e2c18a749d933394729817715653b1622e856a99532cdc73548e78dc6239c6838ec313ba3b14654830d10821f8c3b7877b149638d45234ca9908223d6151838d0ede1ddc3bd825114962924523835b0c5a1aec47988f511ca26d46728aeb103e05d46548a449d8b3b0c4ee85970a5a3b141878a19071a21045bb8887005e223445788d30dca329c40f85d90bb622043958a451ce22c6a372c2a3135e26a4472889911de0d741ad81610dca07fc00c817d01aa3b1e03282d29d8b2ddc75cc2a3071a221c44688af1d72329c40f85d90bb6220458cce5304422c644704eb9854626bc4d488e511de3ae41ae4ec393ba0a8c1c68a4d062e23a45228ec113322d24478881f06b6210438686df03ee1d7c7588d1714913b062a58a849d7f01b41694eb985463a24167806501a938ce29980650ab9239e37183db07b20f4c75c89dd11ce0c5471989c491cf286419887e311ce160c40248e785460e3475f89c500d60b3c47088e7166a21cc4da881f0e1a14b444a855f0c1e111431e8a450d9a198275fc9dd071a37dc5228aeb11c22cd45e789b5194e207c2ec85db0e562204446852d162f181458b4ebd8a0615e275dc605170d3ae64ee83d907b6152c2cb8a4d062e2a1475bc31705460e344cc89971692238c4788ca7103e39ac6728e89059e13740bb80650aa222044428863112a22a4466861f01aa07fc1af4447911a111c54b46e38dc627ca75ac7e10d313ab64fc876313f537de3f18d8c9a1b203441b88350ea22b12223c881088e217a484c6170c2a217a371c6e3069e293c4ee8909145214fc2f28d0d1a1629342fd83171bed24264ee82a30b2e3ab450c83d3070a0c3c48480f3133a0b3c6728a4500d605d44e288411ce23ac43318d8d0e761d143f08eb395ba292a758c6250c4e3abe5238e9d8ee2292270ac7e31c2903ce187838507a60a8c47088e711c623bc439890506ba0d6c420884307ea0fcc09182510a0a03cc13a888d152e22c444088ab0286035403585870a72319426c855e921327747568a19149a0f4c187838511d229142a5834f1082210c5388a851212268c3a28875163d242628283850fda3a744d1811d12113ab640682a317f629140c0897717ee3a84525870d14921aac309864712ae14b444a4eab94961d8c52445318a6214cc42f4ea9888a1992753c6270cc53a965358b2714c13a8e0b582129c1b0f6c7064ea19d262aa45fb4d8d8b26363274fc0cb0b8909561258255039d3a7640685971d3910a6214893e9d3b1fb44cc88e31d1223c4151883510660e0c2e6835d06b639ec74dc53300ca24b2223c531088e156a5fbc80d17ed3a663168d169c67164c7194e978ece287274aca550ec6294a749c80d0bd62fe2748c59319113a3e31a82071a2d3a36296857a9d1714b444c4e8985460e2c743c06d059d3a1637484d10ddd3a0e137879e9c73118c2b84e2d8c4a1acc3314e218c261c5c3744df79c5a20342f2883707060d3c42183d31bee38e44748bfb1c4225dc5298c5714a923a60c086ad11d2339271cce3912ee315c5344df7901a179441b883304821c3429f8a23078a342c08381110b9215b42b885110b06111463f87ed0e761cd44cc8a1b1bee2564740c1810c9938b62f2853f1a1617ec42183d313ae38844bb8e2d13c539fe4728b7b059e1fb402e85830ad939f6535876714c139ee128888e9a17203441b88331a16171273cc51118fd343640685e5106e20cc120853f1a1a39dc088802715b617240268dd49cef) (q (ReplayFast.packedGroup 6 0x3ce1e98841061e0e34653881f0ba21c34079899d15fa29140ba86c71dc114ce18783d30a96321c77f888e839b034401d8177149e0e344ee82a3149607343728a2910862ddc4208a77135223bc1ae8123134a14ca53bc76314921d9c523862d0ebe0e34653881f0ba21c3438f8a37148a345c7388a76963f0e3415183151e06238459a88ef136a0d7465381230ba23ae20b0c1611da51b961c682a310862c7c1868315138a164430287e3100e3bdc6fd86070dca26bc4d4895b11ca23bc1ae835b10821dbc3b18e71152e291446781810e3e37d448486468dcb0e34653881f0b9a1b9258fc8431dfe152c447c88f134b165c6fd425191ca0b3a0e6c0d1007605dc42b8a4b149e277419881cd145209445cd89c5134a26bc30288e5145237dc3f1838d05462c7a4d2c38d13492e6e1c682a31e062cd44da89a5994e207c2ec85db0e4e181471e4251945200ec0688177149e0e344ee82a304a226944d7883f0eda37dc5148f03138a1f8c58fc52d1132264c52281811d8e24224d2c2a3071a277451482511e0627143f1881f0e3e29144c9c593132109461c68b35136a20fc653881f0eda17642ed87271c790736068803b02ee215c19887e31496293c1c689dd0546094477f81cd194e26bc4ad88e5134a27142c88ef7132629140c0871f1d02325c16941cd9dfe20f43f1838d054617344d289c50b223bdc2b68dfb00ba1b9440f8d1d135e239416781cd05a51b96388871f14921b9452249a58fc60c545cd89a484a300ec068817710ae0cc41288a4a934b264c52246e58c4e14fc408856d0ad61f7c03b82b91b6509463f1883f0ece2694523417793ba0a8c1a7884d1096286452583d3070a0c3c58f8907120a23944788e5319ca0d741ad884316ee21040bb812304a22a5c3b18ee28a670a8c4d488ef06b609441ae89af11ca00bc4438a9711a622bc37285330a6203540bb8ebe9e0b2e7c6534f03862a306a780cb9f059d3bfe29f8dfa9dfb1b4c4034efb8a6e15e26fac001007a37d40ff4ef984ee1c9c3cd4ef78d363bd63f188069de714d449f4ef18692332e3f08cca9ddf069c5ca4eed8a5a15e2775c96912a93b5e19b8ccb8b26332a761c2bb1d830ae40074e4587a60e147224eb787a6385a73dc4a10cc212742758e6d8a1214a2714c7e11c5139563f089a49beb0a8c1c48ed69953163453a4b19826a1832584ce6d0b8100ee01d8a4c8c471ccc330403b8076277418b8b090b2e188c5148ec11d860f6c1ec8eb696132c6470b46238a960c5c2cb853f111e0f6c3114ad78cce262c3844a779316198a4dbc54705761f7a1b0c6b30c4a1d1433140cf94ca184c52b403b86c2293c4ee8a4d0076033c6fd8a4f13ba26dc4e2834f054617ec5278317161239524dbc5e50a7e0c5c2c18a77195237d2067c5fb019e37ea44ec2b9085b18d43ef40cf8142293429f880d0bca1714706856d0ae2160c2228c2113322564067846314890d4e15c8ad6819f0c5c47486ad1d020e0c623403b949a277418b854b01a20d3c421883f07b60f641e9875f1432213c52586af18ae1db43b387eb149237dc4488a471332265c48b88e3121a2f3c735842d1cf628dc29a803b0716033c2d0403b8a6a2274151886100760b3c1a985a1099e1692216ca4705460d3c05089b71dd228dc0508dbf0a6a15e449f842d08dd00ee0388003007611bc2c04e7b8fca18b4405853f0bca3ba43ef82bb057239ec0074ee98fca18b4405853f0bca1f7c2e082bb05722ff6260800e936f18243f2862d101614fc2f287df05760ae400784c10e16263c2e482131c1a070c5fe89b69dcf04d402d4e7b9bbe13043068e6d826a172245ac887116938c604780aa9c1b0414026808696132664471858f161132a62fd82a3069e26644718dfb161314fc40685e50ad615b460a85c100ba041402680eb08661384167803307061314223caa910710e2e151838a86c3034452789dd149a28a418b8361108620fc1ed83d907a628644278a4b0d5e1fac3b687671332265c5e782a30b0a14b42bc893f085a2c221b0c9dd062e28a415180d106c201ac2c58e31195239544cc899f165a238c4c382cf05a20e0c1c2817503022864522884f14961abc70684470fa620344138a370cce14bc73644478b9a358441c8a490e1a1d8c420879909f2111a706ce5513322cb4632436181a237ec4ee831714520a8c2cb880d0b0a38c46548e5506c226644cf85cd12b2238c47889871c1a21045bb8e0f07060e1450c884f14961abc3b18a491ac229140c082d100ca15442ac893f0c9a185c30a84dd1565383e15182cf06ba0d6c03281231cf538364ee83d31432213c52586af0c0a111e6fb8ee709aa21821b0c59713ba0c5c51482a31c6232a472a8e9b1332265c5e78ee91432213c5258e0d10822ddc3b7860711e22cb42238a97115603541b0852d02c224fa706c60507b20f6c5968e0d088e224400289170a5a15f4707893e9dd339544cc88f111c62cb418b8e9b195238c415183d3070a30ac4208b7706b60d740bb82510246111a6b0c73b10710e2e1c58d609dcf20f46fb87991dcb13744304ee3919e07fa764c17705a139fe39d8666985f0a8c1c58c2e9c9307dc68b4e31862e1fb45698e8899530c5c6544e23871e207c110835a9bef0f6c1ec8a9691cf1cac4c440d181a227ca371c58f14e903464ee88e71c2e) (ReplayFast.packedGroup 6 0x1f404280ec9efb14fc7be8c14a0bb01546e1505b8fba1f3c1818307026e027a7bac4a11eea127282cc111010d415e171805119ed415613c88829df7108c77d5053822a04241be50518b1e021a827cfb10fd141362c780c2a0971384261504984720a72823c10701d541161188212a08708c4172440187761004087810b106e41063eb82e0a07f0c9420b503d8216106a81dc10f029540e608480eca06f18b4819c7e50d3140b617082e50682067a423c60707ae211a412c39710492ac6226844b15613f3e1298fcea0571844816902b206240ca815caf7131240aa81ac0930c0e15ea819ce5d152e073c1138860a06306ac12a8674a05f1dec33a502d82fe40ae0bc8ab2a0530cb41ef8da4a04f05ec15282d09e0b0cb41804bdb97b6157a57ecf0515f94096409862d0f163e62811c5fd190d4086395901f8732207a80ec131013d406e35f8b92a0330e4c0c182d4a02f023c185501584ea05fc0e750138bae2082808c6031085019e1cf806705a9403e6fd883e9fb73f6c0e2500d813e0c127edc2691fb5402e20c84150f66214a800c53520014026095841ca00f0f4477050059dde07aa5f2c08f17c9400e1eb8882a00317f42bd4fff909a200a79dc6c31e753ff62e08ffb8a321c0208ec11b023a210a7fcc25d05393fde018809e9feb099c0e24ff384f60e5c68e4feb84f63faa7f8c2a7127d3fbe0e2830a9fdb1b243324feb8ece1e6a7f4c15f02aa0b3273fc6271cfd3f9e1d882e49fcb17444104fe38a5e17442ae4e5187263942111c22307e53f8610783809fbf22ec0c34fdd920a2d2460e4fdb84c21c0a7ecc39707e53f5e10a837e9d0f0e547434fd58fda2de41fa4fd3901e20e27e8c6c3100d3f3e42f8f3c9f9b09941c04fcb8f9a20027e4c8510da620227e3c76315d93f163ba888c9f87243c43c801100d6113a7e0c4fb0a3d3efe3948e811f7b136440e4fbb807a034a58fc39d163d3ee6639857c9f6f189c3334fb58a7e15c25f5c84f17d53ece2ec881c91ef109425443a190d223dc1d04fb1912a265a7d7c3a506f13eb63628b929f570c6478c4fa98b0a31927d3c4d309aa31b27d2cfa307ea03ec07c8c649f47040407e8c649f4314bc60f4f9f871a363a7cec1b707ca0c027cdc18307260b327ccc20f0e053e5e5a4881d165a24fc31e855a9f2b1ab40c08c6398c61faa7c9c13b026a0df27c8c6150c2e21727c7c27b1f1b1d9c68e4b7596ea0b3a7c5c0c9018a04ac0a64f898e6a1c02736c49d1cda12827c3c7d10fb60ba43ff86949f0b1b043484f838cee024c72e4f81889a112c5594f7f912a26a27bec5110b913dee19087ec995f060c6574f798e7e1cf40134f7781060b827bac43b0a1211e27b9c46b08da2a627b8c3c10786009a57cc83510660f041e18af897b320d44198663022a2f626fac52d0b0e37d27b7c9af103d3db62188478984b161c6124f6b8f961f441bd838104660f3a7b4c37b04660e027b3c79916421faa126c24d02ba07f26b3cc8306fe098c6b34f658332198a7b1c27b0d5e1e727adc397061e06047ad4f278c1e1f6479386449ec31aac30987630c8a3d7e689895913051b9628f86e5124d3d761cd814107f13d6e4ad88e51eb3191c7abc7c505993d5619587e315fe0c0c0258f5387d6027a7a8c32b065236fa7a7c4cd089d224e44986449e9b185c1528898956305ec5584e758c5a39d27a3c39d19b31cac40f4bc98c2e0a9449f49638e3e184434e876712c619cc5e48cd912ca259c26c89591692261457b881f0f320404114801f09f624a428f49638ece21044b1883f0d3a184438f8f47130a260c4ad8b4915ee191440e881f09b204041148f449e970cac1814f478ece20fc280884112c6049c34e86110e3e1e6444689251e8e191456389b1103a3d2626a851e9e8f1404269851e9e8b218479e49638ece1a7438f825304922e544b1879a9e870cec44b4f418c5e3cfe318800e9e7b14040938a969e7706ec19a81f09e73017c15382ce9db7214476d4f378ada15bc08a8b5e9e6b37bc57a4f33802a127255ec61915793cc632d865d09e53cbe35687ea9e5b18045c348e9862e23a2795c77f0d213ca635387ea9e4f11142b54f2588ca32b2791c601107d3c862fe8a389e3f14bc2d04f1d8096021a78dc9990fd53c662c5806b18422b4e56982ce9e2f1614746421d82ae08740ff4f158d52277a789c5850fd93c462c287e882b7056c0c348f38b0a14b42bd8c730fd91b7e47986de9e1f08e414d4f0d8e3e1e6236fc35b0dbe2102785c5d50bae38f2784c9a91216167a783c8730f91306e1888c1a9e070f4c5934ef78bfa28fa771c241078932c63558cb0962b1f8458a4ee18ee22102658c18119613b4e41f8c570ece296a449cac711253b1e1ec8b6296b31d3c5ac4d6f901635ba75fc01103a307540e8824705013ae628f801f1251394e3098e278e1e19126fac06b0abd36ce33987c30af135863f086bb100d325e1c8882097370e3c58fc727103d29de115881e91eb1b243138ba4916b1c7440f488f8c3a06a433a46e5922221840bf8d18807700ec4f945338d6e389a0e6c52f0ab505de29f85e50ad903ce29f85e514e903464058d6080770a8c068803b13ba05dc527838d039a214450c83d3061e14cc514884316ee210447a8b1f01e626bc4d489b511ca23bc43a8e8906ba0fd409188b50285)))) (q (q (ReplayFast.packedGroup 6 0x1a548be8690a3a704248c84d73827635ca8e8c00b0012119c01281a2a39f0aec0048aff0656012c4d34c638d52318a8e6c7090e02099410951cb8e021c1c31a8263042547262f485eb238f3dc46b75079a0f220ca8e2c11305c13a864268ea0a38732545ec51c188c629d433086651b6213c48dfc23f004d3f463f08fd09dcf1f6c3ec81391dcd12f628784390985033600684bd0429018e3f086c30d210126430885f00c6033402451bd8016027a8c8c131232146de09d91b6a3771acc34851b98d6e1a428dbc133168946d6070837ea2f31b5c8bc4fbb8b46167c0918fba9523184c54851b3826e016a8d8c34b1b1146be01d89eaa35b08bc14c51ab836e301a022c04501a546a60fb86e8a34f06d40f851a583861a428d1c77113f1468611e8378a33f181c42181250b0137463098dd0a33b10c4601519b89c613128cccf7f1039465e504818113a9465601085f8a327283c38f8a08a323014c075518f9452174451b518d8a0e137c294518b8792172c2e09189821213b42fc4c91888a32428c3c1b70605461608883cea3070cd41c0816b0389460624e849f09ce119a8bfc70d0e0236da8bec13715e145ee00a81f4a2f300540f94f6184d200da47dc39711f5374e1609176995f1c3c7b044af8c6612ba3c7c6dd1ba51e3638c8cae8d2f041401346938d2e1a4a2fac78d006a1e3a2f8c5f1004617d247dc39f11f545de0e3803a976f162c5db509f858200ea257c4af213d3d5615b8f549f2b0c5c7ca50958c264252728c30f1ca13c963a38f2493131a844c44ddf8a32377a473c6a111cd41ae316906aa0eb1e1c83a4de78c62379a84bc80f212d424631a90909b2720446c94f9d865a3e727a7c4251e9d058611081609d470984751504582ca41128bac49d0a1212825f9cbf3006d4076029901ca2e7279c0dd8a5ea2e3216441b48a7914e24d28b7c7e322bd36ae1d58daaa2db405c2be516b8012064c67b5169857a1f7a8b3c009010d45961578cf71e3200247fa516386560b7a8b0c7e30fbd2dd61c68b74a2bf0cdc4c9515d8bf62db28adc083067e0b8a8acc38d103d441e40a9106844b08a411281cea2af1ad43f08806a2ab05940cf5153876220e2582cb05093145462c7856ca29f020c2b84f6f84221c0a7adc3971eb63dba5f6cac717d945360d98302a2970cfc2c780831b113d664ac88e31eb109fe1fa83f9049209fa8a4c00902c633da8a3c61702aa191a867c6a90c26433a8a2c915089d450e48083dca2831dec4208253223933661c78cd8a27f1ca4441513d86760abc7bb513b9dfe2efa89cc32505cd44de4ac8644a26b002c043513386621b4c5e651318ffa0c12897c09f1fe944b6360868e9daf1f8c76b512b91c60b52894c44d197d449e113822d07f14496112827ea2470f5c42151218c262f9a88fc19f05bd44763088674a23706940b95119855e3d2a88bc7150c2630f4323838302ea0b7a88ac163033d444e18e8f2ea2231c8c440510f83ea07cc0b181a2a21b1cd4419510b81f60fd2884c7151541441e0748c14a20b175c2ea8860a207210c880c1250af543fe2968cbea1fb0e6c87dc5db104143e64098c82a0ab09cc82a50f78d6a200a87ac3d1167943ce2a287dea1e30e643938d8ea1df01ac16a50ed8e4e207c112879aa1d70cb468a4ebd8a0a3af258bcbcf162d43a62a380e9102a1712873c19305c92e3e1ea8b8e90db1c7c354886ca1cb3074871cb9d1fc543861c3881ea1bf022417250dd89f214143cc50db8982170286cc6b91511435e13d83f8a1ab10d43ef50d3901a20e2868c8b10285433e3878be69e330b8c0258cf6976f0c6478c806b176d43364278bb0a19710f423c50c9844e0fca863c30b03c60c12862c7e921872b5432450c181d20dfa85fc7150c8d42f62ea881c9ad7238c5a4839f1ad60b5285dc7db0f9a0cb41824c198e3e306285cc5d1103942de1c182d4a16b164c2c6808ca16710dc23350b181d21722857c1bb066607ca764c2a51d913b162a08ec4a15b111433050ab8e1a1eea34bc7cd0d2d42a63f287dea14f020c2b650a58c921f1416850a3893e3db425050a188721c0284fc73d08b61c0428b844296a70f7c1928021213a04140858aa706ee1054409825916a60b7a84ec32505c141b635c906ca1371f8c36a9099866a200a84bc3b105620de284ac70f0dcd3fd61838ff50609424e0058088a123204c1088708a1130b8c16f81112111423e15882df211b0eb41d78026a1170acc31582e305be198c332811109de42261208026a10f1aa43f44b6384922d8a595c6c316553e0e40e88210e4a0e444404db38f961f441bd8381022a08cc013457f95f62f3c6d985790afe1de43e185370a723e0a6d9cafb179e36ca842c62b0ccd14f62788115004d14ee29d853ca1070ac47bb50818b82170c40a8129020603aa83fc90d0b3e3c7c42184ff024200f407a8257110e224454b88af10c6242406982a9127d41f61d988349c1716942cf812101ee382a83dc80f106e20cc1da8ba0a0f3202c55483c3106d41de41b883b0faa1f5c2b8865f05c941d635f907383721a4247dc38d073a0f7447d8880a0e3213c14b87c0a0df21045bb811d04962a5a836c6bf0eb941a63f2869120d21a3a835c7e50d7a1dfc73a869120d311cc833c1c1001d419600f897b0e59418e31f8f56a0c32a1c56a8c34a0bf) (q (ReplayFast.packedGroup 6 0x5a48b052f39496293c523896314894bc601a824307be0a7a96cc63115d140ce0f086cd20654b4652e8d3714c540ce0f0800d08ce0f24273847f0d8245740f14ce799ce294c30c8a5085f705cc17d87de9e4f34dc53041e183c20f44793851121221adc4c04f2783c20f4423f848b0d6e078c25f898194962b7442041e3a12217d428d41e1a5b220547be837306ce4bcc28785bb09620384013848d0a2612fc41c82bd088a1a6c81986db03c60624121826f052207844c081731e4e4b444ff4f2794964bc46db899912b23c9c52250338c624be40b19032a5f318c40e08172a5ef298c4f28a5514d227ec97ac6131f294bce40a92d90a7e4baa978c7eb13e62914189896314394b86318818f25c14b668ae92d8a5df20e441983ab10b14bb64b18a46a5cb06cc0b952d9888a0f240068467004a4bb429587d921220af440a869b25b2171c969837306ce17d4362868302e605d40d28a7125ca29ac5368a67219e2962972ca7125ca4bc49778a28a5e336dc3268a44a5df257c43992e6a5db2054975d15d0b814ba616f82e5067e0222973c55f00ba0b8418692dea5cb298c52a8a6925c7184c86252e182e61a1634287dea5bf2914524906114994b7651492db8b0e271296cc81525ae12c491352d7902a171c1b38838a5ab2a8450c41e3902a062c0f18f7d08be0dcc070908f004e07a412141e383160af440a83c92316171c3ec837305be078c0b952d38b8214fc23384e708fe146a968ca6b144a299c52c831320c126064fe8a5f14ca295c5348a6d14460e5c3b08980a59f0ed401352cd89aa3b7a965c0270972378a964c2b1102a1c0c39b8d71236b42348da52c7826e04c41c0470794c2174451d47058e0e1f4c3824de590263792591c69f223a2c8c3f552c5901e0afc1c050db9022151486d4ac98a8e2b22961c19906720b9a3b9c1ab0ee619d2960c28b07ca107295fc2970d7e07ca95ecac5077a17ac4a583df01ce105c20d832f02954aee1e0874d10693f9e1588fe6a57314fc7be8c7f0b912cde2b8856b00ba160c59b82cea56f179429f8d0d10661cec5ac810702223df42e48c7f0ae14ad6229849b09be110a959c02715ea49728d3c18b234d4ac636591e6a55f0aac44a52ad8fb60b8a955c19505cd4aa631286b90d21395e18e8e56a54f0f2424d52298c4a48a2952c09906994a8e31286b723814a86658870f1ebd4a7e4ee86af14954a761c68d56954b1b14552529b81360c0286cc62521b14a66196925aa52f0f7c1bd5295a2fa43aa949c25d0f792b8628c813b15c14a461488216a51f0f9c946c3e5006d4a2e3c58789006d4a263c292878f0e00da942c7bf0f6e08ec14c528391762212940c4c1239946a68d48378a4ff0abc1938d14a4fb0e0c170527b855e0c9c92d52798d5e278293bc113011149d60f981f1046e0a72939c2af064e461a938ccf7011249be010819ea4db1a440e18bf2a4d708dc14d526983260b8a798c2e305c2269c7988af4a4cf066c84486669633172458c85c0914714b4451526584b60a6a414c4f110522134932841b082e043c1a48027046a34bc1be526589e220a411d80270212414c1bd8259057a0a6c39a8214a4c70d1c20b84190522043c013526190161c1c380817104253f163bb8fc4a4bf0cbc5b34fb98b0a14b47dc8f10a4bb01fc170525b83761f9418352598b16308292bc5d10b451ece3d987ad04852bd61dc8af4a0df02040134ee59dca17127ecc53f182a3b962e080e10972009a113c397120e26bc7ec83f515423074113906f01f63b9292ac7d50fb21c2c4c78ea2a4a71514928c547001d2f5e2c98bd6a49f0cdc19a8016a49b204c1d98d6ca4971b642c68335100d49264e5831f143d491e82d92458366003a921c835106617b47b85241901e1f7a91fc3bb0fa21f2c16f8835176208fc27887569fff1f843608ffea47b0634332523b8656395291cc18b05bd48de41b88330e963dc2919c1930ccd3c2e4cc8b491d8e48cc78592358eda3c8a785c3db17363c2c4468f82a4673b1c4cc8b491736210c5bb8603111a2a5c8828f82841b083401b522d8fba063c1e082e4a44348b41e083c3244148b63ee87d505ca48b42b18b59107148c61bf813301d948be1f48036a45b1f7404282e4a4570ea41d38026a4531adc5f95227907248961da83b3004d488e41b8833076a2d62910c7d9004e37ae5ac8deaa43f184c61e871515c548761ef8302a19308b486442238452088a90dc0ed004e04cc1d99219840a0de290bc781242b1e0c01b4ab7956e20448f7870904ca1e0401b5213a426277c3538a50a4271a7c35689e0a423296435689e8a41f08b41d0520d86fe0de481cc13320713ec62968fb11e25482e34f818315ee08b416652098d7a1e1423a8692a40f184434f8644a40b179c2f18026a4071f742a0854305c648060c5800ea3ff020c086810f1eee1f742b651fd86262a2a8fdc2a306263ec454551f98652478604191e0a17f184c85f51f78c5218ac00751f59ee220d48f9c23f05c947c628a851918c147be4088700a3db217c43082a51ca147ae6808758a3d313bc2788570a3cf06647b2866523cb13bc84451e38f9a1f3c8e051e19eee0b8c79a91df847a477608a83caa3b7090411f82e6a3b31b0424d84970b26005a8ebcaa90e05475640783b507660d9c0138ac50972171a8bec7e5060e) (ReplayFast.packedGroup 6 0x26bc4ad864526090ffe1e481e118061514005936f0b961f2c27690b304d611fc133869904ba1f5c24583d10f7a21541ff9330a6df042409980ea9caf19fc3c945bda11a0b920f0d15d1cae16f440881e121b641be564800e9caf45742de881120de194499f81e121b64d449b7800e96f32de472b536f9022151c6ce8036a6a304cc00785470b894c6e29f936f0b8941be0f085bd20de4c6c29f8811091a15b49ab915d1829472e52b935114d941be40883c920de080c01b92530b82377c28c90b3004a472a101c26b0406472a9c6c83927170ecc1da8461004d4e2640a8ac926e617029c3c0370a2242c640a854721614a765088a6514da29a494e89fca70b2bd464cc2b519313cd615783251e6a0b7a2dec5bd0d6e1b249c1c3d113014e065058767141d4dfe993832509c22f8c9ab85c2a6fb37fc3f5537b80f2016a9bcc2af1e320c1a9bac2a3070a0d729b8c457001d030e06182ed01914bae50f8ee1143916f62de853f26e220540f092b901d24bac9b9c433001d4dc62de81e126e24dd48ae9372a32f465c4f5537387a24d0498d86c1140e4de42469372a6f31114219800f0d8a4d8c4d6803aa6c70c34192803b26c54dce29f93730b85468e8d189f6a6ef0c944d353758b7a07841e88b3f263614fc1e8936d26ae170c219800f00fa4cc29b9d3570ad94dc62de931b07da45749b84c23984615b298dc03326354dc62de853f006a00c463f85c326df4d5c9b6c48d0ad94dae029809ea6d3267c4d887e921c2288a9b3ca6726cb1dc45305363941a28245089061141d4d8619f82e0a6bf06841215251a4a220542e4935d81d2003a2dec1e10b7a0f241e88b3f102a2b242e093558a8a003a9a9c7f30fbd16f60f085bd26a94c661578bf4a61f494c2e44f31a4a617022ded30f091611fc1e481e1263204cc2de848d092200dc28d87d50b7a1f2c09983ed26ae1f5c79885f50d061b149ae830700a642049a9535d864a4d6e01d8a069e630fb43eb83d10dae4cc41928f30a6631af49985359a08e20e2987d30f03c24d529abc04d26694d5692983c925d54d4e029809f266a0322987c26704d611fc1e887d30f96203434c930f260a4d3e52792eda5da292a713ca5914ce389c5354db79b6e207a987c6d308fe4c3c9a7535194be258c534534f8fa6099c13587cb0d324d0a9a6cf1114694d1e9838dff0fd626644ac88e310824c0498a8a1313fe28944ce89e887ff1a6c22283d1260e4d1c673826b09160ffc53882df260a05d4862534784ba09ac57a83fd09ce1ef2987c26b04ba0f94406848b25f14a467888a2a9bcf008c01283ca83c307846f3931b006e4a4440a930f268d4d2e50d839713e94d260c78242a68f4a440f08de7102a14fc63f92eaa52307846f3931b252200da98dc13b026630542e1881118fd4a46948863510224cfa98bc27b14354a466f38031091a00240f08c7f22ba4a42570c7d315c14a4629f92910b854b5e6db92d714b14c3e31a933e9bcf078498b88151bce18ac32e930f006e039c09d85c318fe084438186b70d921e4a987c2bd04ce4c0e10581729bcf4c5c0f08445079211fc8ae8de6a5af299c3878a6a9bcf424415e881507a24b5c2e185c101ce0dcc3ec87cf006e2e2c13583e102e6379c0ba93030db21b4c982930f268e4c6c4f0534792c63b84531531b94ba296c6578a1ca6071a6c9838ce726361924862895715f6210c9818575145e2ca45165317a62e4d1635b86c926870f449a0ce6f10814cfe13582630e054cf64f3917714214c5e0068467079241bc011800901d64c5a98dca2b26074c0c2c29306a0df04ec09985c38b861f542e34ae18fae05ca0f0c1e1263614fc246849108fe118c22f906f0c6a204425f870115c21702837c033006a0fb429f800907a241bc7be9291a66a15b28f8d09f142627545049311141941be29f8035006600242b6933523e214fc2b69337101a1f2c3e9906f25221b4c99dd333267300ec5048a0b12c6283a948d3310db541be15c800903660cb41839291031241bc04f53318dae4cc299bc2b9264e02140c78026a3e31f2c3e98c5f23e2144c2e15335820a03aa999c03b14254a460b9929103d54cc601d8a0b1dc22832997ca59265e29aa5dcc2a317714cbe61a8a66a63f36dc8ac89d51d02282298dc3d126364c7c25f86b70d9226025edcbdb0fd14cb606280c70216022a995c6190ce94c862968a30a63f4c6c35b862b07a24c7c990851923de2602994c80d166220e2993caf5264b0c9416f53238a5a280a990c47f09162cf428d531f8d924c6a98ec7e914c94c6e0f0803300120034233802301d64c661e4931787a24c5c59f85c6a62f1f5459f85c2a62b339c989c6490f1e27e40c089e283c345740f043ff88060ffc3de50f586763dda0f0c1e121ea205429f85c1097e1af498653118e2a3e52986c3d126154bfe9838dff25fe26645bd8959261a4c3e5338ee114c14c3642093010f1e287c11389f8a6172924984cee1148d4c1e5328ee114bd4c169808840a607339c4209301218a3b6676c8a64a603294c3b88a50a1eb078436490f4a5ff37fc3f852fd8fd2297a87ad15d21e94b4e5328d3714bd43d60068815079243d496952fb85324be642a87bc83c30f4459f81e0a5e30d0491c503386820b7a0f0c815057a0784819853f1efa0d9c07083730b8212c401386d925e2))) (q (ReplayFast.packedGroup 6 0x47c44f993cd0b9a13b4601939b8ad248148fc8dbf0fd24e6c4cc8b4927824f4650983d314494f3698393cd0ada429c042807d1b7e1fa49e88a1314c2299c51293d38ee231629e8c44527a631fc019809f27a14f4e2e1919127a30c2c0d393d0a60f284451183d3260d4f464cc899f261625644b493cf0f1e30b452853cf941a0f4c50f53cd888a119c1e480230b8646441858305034e0c349b48a5914c229b4533877116454f2e0c089fea793179460153c78b824c6c9e2c03318fd4c764ad8b7b0f1e4c729b4ca711492291438a878f158e267c9b487e914214f06949882119c233ca9ccc33d05c10d8e0f083629faf20546cdc2b722c1030e9cc80c283c30ac49e040c38186115c0f0437384c6097412142fd8e222882101c3e9056e3f5a0f0c20301860bf422a81e085fb10dc2198545102a1c2499f8a8f06e6172c09d8d9a83c3078417e85cd088a1a6c729ca71186b21cc7298a2b146628c461a8a2e9ca721cc4af938f14ca394c5344b3f94ae29943098b3ea7874b5c439864512bd0bf6061845505f94eee15b90a88acb082438442fd83c21af410180c30866151440a85cd088a1a6c8ae85cb06e62ae417e44038a3600da17ec3d10805030e06186d70d8a4d0a061c1e104060bf42e685e5018614fc23182b7102a111434d86db0fca1f7c307862d2725030e17e846304060f7c0f084ed0d7a122c24882fd240a17942b485e7091a080c222869b10aa15949dd80c2a7830af40d052ff8fb618d49cf40c387a20fac0a680c31b7e4bfc10493bca77f12fc01b53bd806e485c25f8704a777481440a82b1211a16f4118818f26ba0dfa2dec2b10b790bf60f082031806194432e86b70da21b2417e440388064c1a9dcc815267e08249dbcd170e1212fc3c95345a75e29b2201d38f26890bf6601881509da100c17e85470b5e4e0c9dad091001d0bf640a9383267e4ea417e51d5826e00da17ec815056e0f7c663829f05fa47542fc8da301c2044c1bf805b27670844007440389da0ac4993908f0bf22be42018858a7632b141d98d0ca3ab2b148ea820904854ebe53289e714be29a451189fd0e220dc63b08ff286c70dc41b18242a75316a48f785190f254a362e6928d055e395c993885927514eb64658a14a7570b7c17382b501114ea68e485f8a74f1f7c6e493a5856a003a5fdc84d17f54e8e2968a34a68b4d1451753a193f632ac4fc538585ca0b7c19480889e0f28cc5088a6514be27f42968c6d0c320a8c78353459dc228b2993c113022a0b92991c32717c54b0e57a92c284074d14101528d94e24cf487fc03b14064c8c65f4e57855e4c9a6c8c173001d0ffe501909f13dd0bee1948be2840707841ff881105f604ec2d482031b222a3c6cdc519006d36461ff881103c20bec2d48203027636449028d9b0bca15a42d685a709da11142488e570c1a0fb40078d930a323b0c382805b208a08bc17682f9270a07ac99d4e578276366c408869b0da61b5c30683ed001e377c761860f26ee016c01d8099141228448cb8dbf218936462768c03216600346ef803685f70ffc40881e108fe122c87f853f0ad2481422a82fb1b222044019803127420ae431a8e8f1cae1f7a6c8c3d1167a36426cdc811040e00dc31a8d9a9b230f446c88b8b206e4d0217dd2050bca14fc36986d710224a343c1878105f60f9c01b4caf855e4dda17dccaf2742081c15c863505f6063c9ad528d9b223a3c9d0928d195d4e8609b8133001e0aec02d5395871a0e1c4f650ff8792300c005854521fd4a4e50488cb1435337657a82e087ff45741ff4caf87da21542b2c26b25250ffe0f083ff240a17942b2856909da17341e884450d3632bc22a86d30db21b0466e8b89067a2bd44d6936385ce4d1e0c7800e9713215c5c44cdd807628345048a130e2a4cc2657d39503c213b423f83ff0a7e15a41e8844508aa4d1c9a08a070d8a00ec6578af526c63372657c3ed006604dc0998caf055e1e44630939f80b6003a9a3c3ff08aa122c24881e10d3611142f29395240a15a41e886bd0dae339c98391f1268e27cc2768af51d8642729cecaf521394d1e1e883ed10aa4d1c09b812d055e41346df939b967a1ef411b823905260b94890c03b141a28245098a11232e1c54890539583c20ffc245847f0bca1734222939527331b4c3609342a72f05d432453958d360974133826b07a20f9442a87bd27264d043f2860f0d32339a9c9d2d7148a191456389b126df207452750ffa6de172a657c033026631fc2e54b3f94ae29b460c8a6887ff07841e48c03001615149b783ff101a45742e5495f945643fc52b487392be2b1c439899f0fd231b451943ff87a22cfc22281e1079211fc2458c030b9a1a6c1ff8caf0da61b049c98a4e995f1514005936f0b96173434d9391195e4b5c40e89af12b6292c5268a49186a2912657c3d10d361af436b8b3d001a146c01b813707a24c1c99883e70f961f5c1e88ff5061a1fac4cc8b4910422104679871526010ffe0f08c030a8a13b423f83c900164dbc2e587cb088a42cc2e6869b04d6099c34c83ff0da61b649c98a5914ce29ac4f48caf07ca28929c9d2d707a24cc6673933087ff078422285cd0d360ffc9c8ca3514da4e3e2968585197d0ffe1e481e118061514005936f0b961f2c27690b304d611fc133869919ce11142e683d10d360ffc96b9331903a) (q (ReplayFast.packedGroup 6 0x29c452687e9133225645968b49265e207c522931f0706373c5318a2f25ce27e2603c037036e0c0c185833326d519f614480c3088a1a6c33e8c070b9a1b147f7cce72725301e7f78c07091a24c2922c19505bd301e7f7848d0d8a15b49a08a0707a64bb43e587d7273a301c0259244a5db28749e68a2525c3258c5104fef87921b147f792dfa4c217027f7c6c508ce008c1e48feea5a328c44b18a2c9fdf3fbc930c5fb20cf3b4c968503fa5da29127f7c5c323224e72341ca71149a1fa44cc89590c8a291233ec2890186111434d848d0cfa1a0c49885cd0ad248147f7803b266628245068a0f0c2630627f7c69b0db62d449c9800f0c1e1f946d34b5185664b840c7903e92634f1c95c939b0ad91a0e341935a8df7144c63f46838f961f5c3e9867d08fe123436d89310b5615b403e86fb0d0614641818791001e0b6c6f449318fae19f423f848d0db611144988569240a16d47f7868320ce269c1868b50a0cf1f5c3e9818f02e640fe11982e49fdf1f2c3eb87d30d321bec4d68c6185e2016a5a8d2df149524c63e587d70ada429c042807d0df61a0c1859191013e4f142e146fb98c2003a33ec6db1806119c1e480230df61724584919119a619f237dc6db0df61a0c3af846718062d443e587d700460f242e1919106151bee9ad87cb0792300c36d86fb1262013402585c30bf6281c6438b43143124c63e987cb08fe419c34c46fb8fa61f2c36d847f0d32119c0e087d7004a067c17293771bcd0a26498828927923fbc36b86fa9fdf20443ec853f221a0f246e346fb92621af424680c310220a249e4910d12ee20e43d386fb08be05dc7b891f11c9a04441e284bf1d1e08cc8eb87cd0fb6183401881391fdd1bee9e4881108ce0f2401285c116121bec93042899262204406184450d360a243ec87dd0a7e151c23383c9004a1af436b91ef0e12371c8e687a90f02059410693df207e0c9420e814719ed40fe0118de727090a2649880c3088a1a6c14493d509da300c2b492050dae0a5435e93df15ea4f643d3903ea7b34f7c747800f056a4dda9eac28912622044222869b27b22c2425c83c90dae123435e93d50f521bf49ef856d2693021403e8af5004e4d2400753d5926220449ec8b090d7a123425c86d70792111434d856d27aa4f7e01d8a11141227548cb89eb14160c5c9ef53bf871a0d7a890c635041a345a37dc0350c190a264988811088a1a6c89084ed180615a490286d709161af414493bf0ebe4fb42d986fb0dfa4f849d393ef0fa2003c04e805aa7df0acc0c7817305e60b8a9f6c81127d6003c0728b510b954fae31a82070e114efe144885527ca3a3c3de800f045e345c04e92fe8513215490b87bd045e0a249df8704a2431b5c89053e990222c2425c803127ca305409c805b182e4bea9f2c0db01ca4da29f1c13101ca0c2c0b5800ea54b0c2c18192a5001d448649886bd091a2044061912108be15b48f893e30ebe1bf437d8b511d86117c246869b0b8a1a5c026800f26b6429c0c78dbf02e64f9450893e798b2288a9f2c1a70fd2267c4b48a1918b2282488e8a0aa7c7111434d93d527c300ec5088a0913aa465c5058dff27bf1fac56a8e00a7b324c4408848d018644842b691f1097e4f5e306931aa7ab021403e9369982e009a8f8c5c127361722890c81108ce0f2401180250b82172409a8dd519a646440049217239a1c143e68ea30615393640885c50d2e013460bce8f001d24c606184450d36448429587cf0faa1f7429f85471806119c24583c900461af436b893112ee20e467e8e4d0b86305c0d3905d8fba1f3c185830306524172726d1910616069c60bca4d14e21fa44cf8969149230b45234931804a008c9b485fb19ce29c400793dd23e20c141818c171c9a017499b8a5714ca29b438a8930a6d3171c0759191006600c43ca8a7127ae4bea890d12127924b4c35e9368a73704d49ab53698bf6210c41f897726cb4f3c3b88a468cfb1f943ef867d06154b4e40693d4a3f347e418682e71bfd47e642187eb279e4f344cc89590f1e3c9a890d39b01861a6c890848d09161af436b8ce70bf61114969845f23e24da476193dd23f2429a8f8d1f114224c1c192803aa3e3339c8f89364a6d33b0c9ee89ad001e370c180816305c615a40428dd525714d9618688430fd626644ac883f2602468c1929369279d4b4e6738c0308ce0f242e48023004a37548c881350012183401a8519038a4bec180832527b944869cd80c30d36123435e86d719ce16ac3e587d70bf6111489093dd214e0ca45388305060602640078e4d182e017496993378a5a2f6a890c5ab0f9617ec222936508be15b46df9121266e4c1c3f4899912b2210c41f93cf279a4da63b8878f14c14d9667385fb088a4f744218a4d1b7e339c41f9301218a05d48b2832526d24d949e7539d8f961f5c863539ba7364e7435e86d719ce462c22f8ec327ba2bd419293c70ad20b829ced39b0fae4f642768c030ad21b5c35e8ce7273a4f729ecd39b01861f2c9ec848d0d7a1b5c22f856d19ce4cdc9eec9f3007647c45085337a66e4f6e03e800ea7b31a6c23383c900461b5c2e1919114e24f5e5a19120a7ab17049e383c8a79b28241e98a1aa7374f3435e8ce72316117c36b848b10aa1a6c761930723e227cc9e385cd27354f3636b869b0f961f5c42a80c3091a122c35e8ce7260e) (ReplayFast.packedGroup 6 0x4dfe5228a71218a293298ed31d135e30f298fd3050fe620548a980c3126242c4222869b001e424498f530399ce42c4158881502ea067c88a816506f20e0c1d282d726061924563899f13624dfc2e085fb107e4f243b88c3d14c14f265328a1f2226278a9bfc7cf06054cde01b81bd21bd4c0e6738a5714a228ac4ef800f1436294c981930102a63c4418e899f107e3ec44b48607007e1dcc7b98b28a607295c5158585266d437e98180369e870ac41d28f4321bd4c163f980c3126242c45c44e4da3de334e5a8879297131974158881508c2423464180e1270924c6158881509c20f24846865d06f2320c2de80e90d2e08149b947f3842650845c4880d279220cc41c87f30ff21fec425884d19a633f4233853f02ee24c436c86c123e204447268511004e37343068e8f1d8604e47fa4cd397122034a1093c9042620e41e18f7109c220cc42587f301861b046695255a79a4c12669ccd316b63d2c8c885c30b9217ec6e6925520cd2e2610986c117114dde01d93fd27fe28244ea89eb14021d8c9505363a7de027a5c4c2130da62e226e5c0351b9501662e085c9161237346ea860d00124ddc02c53498fae334a5c4d42104261b6499d8b8926fe117c10986d928420cf457a89ad269215a49b19204a6932e249bf845f15ea084c19e848d0a7e15b4a128085283e009c3eb82df046208dc9a44b8984261b64a10933b042612345c45425a6fe117c246853f0ada0214013807d1c9a003c6e68e8e8387070c1815393a5ce3fd29bfd42104261b4c36c86c12676084ca1086c10db21b4c246846700460f2460180c326fe1f343e987d90b8217249c980591ba94dfe0128b8907922d6c3f182af1e964fbc88a937f0bf637348f79066a84744546f382dea8431b34109541f8a7e47c495c8c7f00664d5aa0ec2af06562f8c3ef8169134d506e17282df06860222669c7dd0b922c246695419965a31b2a0bd38f140550463f5831d28214da69ca936913d5505604d80369ab726bc6ff8d5aa8274e3c51a54119e222762a07c7e51d861f7aa06cc871d2e20faa05d09f18b227b2a04ca4727a7281c9e98a18a80f0c0c058830aa80b03ec1fc5365a6ca210aa01c7110f3550065068c2d14154cbe2a3932ea7ff283c84f89faa7fb283484f89f8a7f7014c00753f994160f4c50e53ef827204c42e1421384261b249f753f39432316450353e396121f3c9f193f306154fde0818cd283d3402c0f4841a9ffb204425f8ffc850f0a1c12153f5841a36429f9c1390b8d3fee40884bf1ff53a5e74b8a20a7e30abc19382dea7df084c32e86b70da211849f08e5726b54fb611c83cc9b23345c7b08d90a7c34d049ecca1927af0f4c50353d586b6048406a532f806e4cbc00753c7945227cc5ae89c4a78b29349d4c5850b1227020ffc35f06ba093c0ff5369872e28026bdc1071af54cbe3ee87cf037a0c2a98bca49157a291a969c7dd1bd2494a81ec1112079417606f800e8cfb4a0c0c2440b97b603fc65f42898f364c5c4ef42138426203482e853f2792151c2338023091a20cc41c828910b20eec20584110cfa022c6c49246a0bb084c9e4880d051241740198b0918fe12e441c8b31218f21644194ad395a61faa82ed05d04264f244068289218e4b4c22f92ff90664ca442c52e78096003a969d3c9101a0f249c985c0a18f417410993c9101a364c9eb92e6a0bb084c9e492d30bf60a2483382132792203414486c50cfb20cc41c885907764d6a109c2890186111433e881104261f6429f85471806119c1e48023004a1c043848b51239a05ac863803320ba1e4a968c33905c541763ee87cf10221a6c362932f20ba4f8c2e350c7902203ac10685190b8d315651592d114692d4638082650e11084e33e828901861a6c5a886c5091a4da49c9845f18aa00cc0188139025e04d43c993c7001e084c97f87cd0fb6431a97fd1cb149e214c2fd93a91a2e08cc117841b0ada01f403b8dbf2789084e0188027042601ec97f8d16a78f117c2fd86351d1e4ea468b80271d46472c527856d010202146df8f05278b1fa44cc8b4910864bb464389eb23262a8262ac2890cfa2d44362848d26d24e4c408869b1b9a183401a84bf0e021c143ed8635208a084c007823318aa15a48f84c55a396293c2b682e50b9a16b462a805b013236fa9d3c18903d54e765df8d16a727204460184670792008c01285c9161237540048dcd0c1a4dde382803504254da6144867d16a21b14408918b08be124424680c3088a1a6c72685cd0bce15a490293772396293c429881118aa36fc52289f326d226643f59341061a0c4c0628d8925da464409582910b96105c25f823d006e06dc0f55377832a4c8a98dc18902e5413682680c5068a0532726c8110b8212fc2b6931b1c9a4dae0188792a6d325645a49369194e1c7c9038a0a98ab1fa44cc8b4926d231544368a08a6d3283c65389faa0871c7c8ac4b518cfa0a2422286db25ce4da42b492050db618b4408869b265e2d4400782b51b4e19fc68b823320854da633e82890db61234973845f088a1a6c997862d102215b49d3807d010a19fc9b4532fa66600ec99e8a0913aa465c4f58a0f2326193418b8b6995aa2da2973c62d1b2620446018467079200943848b09041a473233ec289088a1a6c33e853f25ce1b1498fcce70d074b5c34152e78a7e1f74295869b25ae))))) (q (q (q (ReplayFast.packedGroup 6 0x39e458485fb0da61a1415e816d06f2082c0b880370a2a146475a90668dff34dc524467f83c61fcc40a86ff0cfe2b242e085c51dca2b64073823d097e003c31a93f48cff1bfc3f980c321be19fc1da83b3004e1384928467f8dfe030c3f990df24a219fc06187f321be078c40a876109c216ec66a83c9245612342b6942b02223dac3ef46ff8fe620540618ab720de030c3f98815156e494440a94308cff1b34043436b8da6021e043867f03c61fcc0618ab521be0dac37f8d3528691bfe06187f3010e2ad486f8d35010e078c7fe867f06d6030c3f98ab521be50ca1b5c6d70dfe030c3f98087156a437c99b81e309160daa86fc815212216ec69c436b86d634d69288cd58fb620542dd8cd486d750bc27083c9244a50bc2dd85fb102a0dac1c08209041e1bf401383a90222003c9f493868dff021c3f9881501861bfc55bc2bd1a691bfe55a80870fe6205406190df0fb60de41bd8d730dfe03a455b50df956a021c3f980c30bf62054a1890dea86b50bc27092f8a867205472694318b760deca15c2bf001d4cde36480872856078c3288ffd156a19fc3f98815018639342dd837b1a721f4499b542b8d9250aa9cec11100b50dae1b5939ca85f20542e4942d86de1c22a15c651156a021c33f81e30fe6030c23092f99ffa205472685bb25f234e615e8d38a5f33ff440a93370fa20e04104802702223646007860d0272016a55ac08703c61fcc40a80c3159217042e28ee5097e082455a8bbb06f12ad610480e7102a2b2456c823d156a364237dc9e10ee2278a043c0870bf619fc7274087810e1fcca1582bd03c6205406185c116c2122c37d820506f20ecc11c83a725f14cb69e5864885e705bca0340878fe6078c06187610cfe0bcca1592610db60af440a85c10b8a2d841e480e1040a021c3e681b32635021e24680090fbe15b40b79407010d37a65328a6d18a2295a179c6c90fe6078ca15867f0ec20bca5b0c8150b82171427080e1004d0bce328865d08c611849308491091a205415e87df00121a6c2e280e1004e37a40d382ff05e64cb475993c5148e29345248b610fd150ae0f187f327121a1673c92508cff1fcc40a80c30d0a364c812867f057a08449f1c03701ce0e0233fc6850d6e1fcc31681e3102a030c246931f0bf64f8c3e8867f21be345c27083c90b760824013856d02220dea9f1c815266f003c15f87dea63f205483750df977e47ba342c6bd03c61fcc40a80c321be4ae4074800f0c620af440a92b901c2117c013820506f208f43428de8a1bf1adc3f984450d36437a806c2bd2019437e40a92ef0d05403631890df037e00da6f4c20502e52eee15e800e83c71fcc29f8547263e0f249da931f0a7e119c3b08de90922123401183c90a8e1f743e787f3102a030c0f18da910661fec5dd93ef06092eee045814d2019078e29f8de90d824c7c23380250ec21b640d286d3091a008c23f83c90916151c3ee87f3102a030c007933717760dec07381e297772eec1e753378a7e37a498f86d30a8e1b04007876108ce009436c81a50046022c248848d08fe0f2424587f301861fec42b933701ce49842e153378a8e1f743e781e308224036064900ca63f1b346f441e38fba1f6440a837b02da16e40f190de95c71c445718d569bd3151c29f87dd0fe620543b080c30d3637a4233848b079211fc012942b106650b436b87a7034a003c98f80e7070205ac9f1531f949a14fc53887e9132e1f743e7852b102a4cdc28d85b9070205ac80b931ea66f1f743ec9336a85b1fcc40a92ef285509b60ee826ca85714fc6f483c90a8e1fcc9da8de9285a50ac29f87610dae14ac222869b19ce29149bf93cb262a255c44a8a4913e60b1c62853cba79627a2a15c53f1bd250aaa16c7f3102a1af49778de90a7e1af4a15c3c90a8e1fcc22293b50d3614fc34154298ec629aa6f4c6b71bd1509e4b786e8a84b0e5c6ab41b18fba1f640d8531f8bf62f3c2bd4de98a7e197432887f301861a6c23f848b0d92151c00787dd148e37a4848931f279317ec727531f902a171c0f180e7266d37a653887dd102a128c2df8de907022ecc0fb8a4d1d661fa44cc8a4912de1864377531d840a009a86bca63143e435c4f14de98fba205437d85bf1a7308441c047618fe6205406182b10ec237a42768569240a423469c85bc9bd312346f4530585620e9487a530394361c5450f4f4388ca16f26f4c0c30fe61d8429f856d00fa0214158881508be423401383791713081400749318bf634da3b0c7f3102a030c3b084ed1806423464180e9171102fe17280bf05bd06c601b81b121bd1d863f980c3126242c440a9153088a1a6c9828467004637a436986d90d82003c8488f4307060e9467392d7148a191456389591362260c6db89e914c229ac5338a250ec2344a7a1c2b106f20594a0d4de9a60a1fcc0618931216220548a984451bd21af400790910d361a0e52286830c2629226f4d3050fe6122c06189310d364c7c36b8de898a331443c74de9902a454c22290b108ce003c848802500464c0c7a19091102a454c9e48de90fb217043068519006a4bea6f4c81522a642449e48855088a291453890b1056237a498e93849bd300dc86f8de904b61ef298ec3832122205401a92fb0ebe14642e3836f02e6069c98e8a6d13d22984512831d16454c7698e8a48a79300cc018879525f5) (q (ReplayFast.packedGroup 6 0xbce8fb87df050b199c2a28193001d09b66ff87eb16f64bac42091a304da3b841138a6084db089c5334219847a0f3a109ca5f16522992043c1e30d82021a061c545006e039c2e5408783c6021c06185e509da086436286bd04261fcc5388ac50b9a111434d8c35157208c494642199ab6084e04380c30bca2b1440681e309da1734222869b04260f2485985650d7a394a061c1e3010e17340618811102a1fcc35b8455088a1a6c35e92d7167e4e4410c8d3481870bcc10980c30fe6151422a918a8187021c17980c304da14fc902876104da14fc0f182f30b9603a49dd84371e7d09b6109808709da3fba10cc81d135e256c5bd8dcf2521084e35b81e38cba08645fb82f30426021c27681e308ce151436c86d3079220342e585eb001642cc061826d232203ac0198e4d16b64dda136c213010e13b40f184670a8a086432e880d2166366a10cc21303c60f2404384ed08ce1514179865d101a172c2f5800b21661734222869b04da03ac53880330432393461a42198426078c1e4808709da119c2a282f30cba20342e5800b0bd609b40758031158a42cc2e68219157208cc2d342198dae29c4233800d088a1a6c673821910e60a1457c8f710f6605d4324895e850b29c487f8f0684db084c0f183c9010e13b4233854505e6197440685cb158a122c859847f01860ecc2b280e708061b6c2fa851b006e0a1413644038426078c1e4808709da119c2a282f30cba20342e580e7158a0ecc245847f01861b5c41a87a708062ad232ec1e30cba1b4c979465d8426078c043848b079211fc17985cd0186111434d90470fae1f2c408881519ce44648e586db0bea4b5ca0994172786146c99893c507a6197497651198426021c27681e30dae411c4088ce7102a1f5c222869b0bf24f749bf8175264d411e04384ed0426078c7f7c4670a8a0bcc8c54de994460e5c4fe41e383c6356e22b94208cbb3dac67a803685fb20543ee85b11ed1078e36681e2850f4234158941a83c71b2440a865d0ca20bcc04384ed01860bf456285eb0766343442c828708fe122c22b81e90bea356c22b881512fa078a17ec81505e6021c27680c305fa009c070811506f61f7415e82bf26e6172a17ec6c9102a19441798087018611fc245845703d217d417e8d5b8a3616bc3b0c5b3208d0bf606180870ca21b2422b81e90ec21b440108213102a197417984ed0b9a111434d897d27220bf414381e3806e039c0f1800e85fb4ebc6ad8821103a4e846e3839705f9371e4fc8c1d143d34d6532938f145d084e04382131a6a179497942138d9a084a69ac6d304252e262de82b1046234d2109c0870bca173406184450d36084c23184550fe63fbc40a8dc683d320540f485648807080420142139712205422a8212971311545c480870bca118c902853f05e6030c222869b0fe61d8436b8dc719ce411c074800f057a08141bc83831bd24df4522899912b24c5499650478b96078c7b482bf26e5371e90282091b8e1f6c31a935d1ed12e2622a8087240a13b406187f324560adc1bd837901d22e226d9d22b04122adc0d08db29b8f2054902870903d316cc0f44db3852a48ac1214bf7909a2fda1b6c2af27090bce1b685fb05e62fbe755883e85e70db41794a8f952642fa33fcb4d0fd10db61b680870b562fbc54745a79b8e20d21b6c08701861fcc27685ad1b6616ac2d3836d08ce19fc5ddc2bf17750db62d685ab240a07a60f1942b1ed1078e15e82050701021e0618087001600342a28433086e07a41b681e30b82170c9c487d70da6115c36c86c12676411c0189118a2730cdc9b1504781d64d5c823802120590db6406883910661724584935306da411a88cc457149e00343f186c1038a446499c506f8fc644626e8c5190f21078e0438433086e078c0f48dd120dd437e1bc8259082d41be2fd86c120cd0a1e9158287004d0a3e147841a83c720440f14dd18da607a604384330a8a111434d81e921b61704406906f010e10cc2a281e90b82203486d84450d361b2422a8a71149a1fa4527899912b229246e88a44a0171f5c19382e09ffb0a5c7fe436ba79a37449e841e9810e10cc2a2800b06d607a440685c916124d620f4c087088a1a6c0f48811201641be22b84550d05402e0f4881106d617ec04386bd1d6a1a6c222881108ae1af436b93df08aa114c673937f02ea395a7b5c7cb0fae46aa0f4c087086615142e4836b086e078c8f88b090bf6030c22b900b03d237566fe8a0683d3002c6ea81030042411c2fd800d03d2067c89c8f6a83d3214c0f4500b8186021c1b58433086e078c22b85450b92002c6ea810300422c2482391f10bf60034222869b20161af436b819f23f24c1a805c69b20161af436b832527bd3ff619684149ed74ffc62b93fc9d6b4d9441f4b6193de06044ec4ab596c21eca1b5c087156a0daa69ad08d06f12d860f08378956b205421b854527751a161d3828784020a1a1b5c36b010e10cc21b881503c649821b5c087086610dc40a81e305e71af49e4426d840209b412141e38a8a2c247fe8b51006d021e04381e30fe620543b080c3156a0dac56485c127122b6434283c9091a15b46cd90590f9a0bca342c6511b3519fe32887de86d71fcc40a81e3010e2ad433f8e790b920db434292d90bf60dac8334ab58cfe021c0f187f3102a030c55a938916c20af490c4ab5902a) (ReplayFast.packedGroup 6 0x3b4c4c08c5927a246a44ea5261941e3164510521994161dc45064d598da2016c406881510221b2417a465b80fa3ed2109d21924c1016e368865900b6196c39d86270cce1b241098d5926b60eec930c19b158a03426acc73b1ab208f456290c6a43308f439d862703263dc425c91cc8cb71b4490c805b24c2196c109933ca4c348641098a110d923acc9f3521980b64864930865b855e0c941dd82df0cb6066c946cac51071498690c82af0d923acc109805b0cb21a6c75a89810bf64fe49e7861924c21c345ac874f0cb61d442f583c321fe4224172830d065204149e285c30fe2128c69a8998a4c31b2490c805b1ab23dc42f490c6a4a3280c62c8a14a45f3c4450a52198da2084c9ad4d5990b23432109c05b04262d641da85eb01c21b2439d8eb3107e26042fd83d11ab22d128d5c5db0bb22202564c5cb02123de202dc05b14992a065a4896f191e355a47dc58f1501016e36891ab11f62b2436486590d36016c8fcd0510fd147be04c800ea0a3160c5388a811b7d09c6157866705c61f34314862b2725016e8288a4f1cde189c15786590d36210441f83d907b617ec52584d50e1a09c4333819b0326473425c8027001e037c2a3805aa0a3267c4b489990d363acc4c0906707b20f6c8288a6113d247bc5335051a0ce0f6c1ec8eb30d3647e482884d593322d244cf8987103a1e6486e84d5155947e6759899f12d2266434d89e514ba298c8f7c88f165215dc7b982ab131946ae5648a06a353282c3b39401141a06ac30c8711165232ac3738f3d1ff610ac267891d0951468632d873d2111465630d8672950314fc5404ffba1ba14044c28967165123ee56486d126b506f67ed8ffb037a4eda17ac69b266600ec9fe93ff0e223acc50589d513d6186418b8a8b1ece20fc4cc899f10822d244b481271aae32ac3b984d511f5016e2e28ccf00f2045402d82f505c132e62a38cb8a1ff14fc04291949ff705ac7ed4f8f871a0a8c1ad4de9862e0c844dd4c8f871e0e441a88e851c79196632c81e295931a6c109870d0cb61b24564873d1ef21cfc0708ffb056e43043688de9191e0e0c87f8a5f14d229b44f38f8f144543fe9be8feb933e261c4cc8b49103e29844f48a251fd629aa6f4c0e10b9a04542f3837b14e20f4487f937d25fa29a453689e7144637a47c750ff93322d2440e8ea4a18348ac2dd4ffb81c20ac48469327191f0dfc7fd86f90bf617243ee8c8e9ff73b942e187dd1fdf1be41bf4ac98d92084c32d864f0e1a1a6c5648fef004613942788a4d21620ac47fd853f25bd3fee7fd93849fdf0ac43ac908d0b7a423c0108235065216a41bc808905de14fc6674ac9959229327dbc5fb1da52b26109865915921b2415b83df1e0e1d6401184f109ca42c47f7870d24c242c41ef82b70d3617043e792531f6e05b47fdc38314e21fa44cc8b49103e293a7dbc30b06060cbc9b14f07874e08d41bc4d3592de1b9a564c6c904261b44386869b268a37fc3f589991692293c3c9d2d513e516ee15b929685e7481460a4213810e084c17986270cce11fc2dd879304e207a456280d1076a009c25c90b1276907a6313823d277207a406847938c4e1b2c3d3898b1a2d16ee9d888328a370ecc56242f385e61b2410992ef158a0ecc7598c270fb6146c8fb45b787d648ba179c6d10426021c33386c905e6064456292ee85e7199c23f898b033a08f468685a910b2003c4c5819d047a16a42a28a9d05e60f8e1f183e1006d16a615f90c088ff454c0cd8ac485e7067411e898b193509c62a282708427084c31386c905e63fec23f933f027600da23fcffb1c9a13042dd85b70b5212e469c92f928650bce10986270d920bcc2a28547276a12fc2df9253042234e468b933f0f250bce04386c904263edc313827108fe4ed417984b9097e08440c88d171dca009c3c9933f20a511fe15f80e91ab62b242e593b9267e12e425f80271a6a00da179c087001e09c6260844323de145c72642138d9209c4109926105623acc3ec884107a2356c8fb42138d92498413880870cce064c0cd82b10d921a6c87f8a6914da299438882130f9e151c179421394da46440078f072322003c15885cd08fe16cc40e8443135e11a44b38212a1ff3acc61390fea32b48142b85191856203a423f8ac8a1ff064c92981930562356c0cd90ff0b8a17040708027096a003a87fc69b0b9a481487f911994e21fa287fc9991692293c525881d20a31c4452442718da209c2823c5451e0f17142e080e1096a009a729c5cd09461702138c6c9270609c43ec87db23ee49846adc0e915923da41bd85cb240a045427185f89a3b18a40074ae3870646a2138c6c92706356c34d80870d92394c0ce82bd02a600244c58eb3069e0de41c08383020e3fbc7838a5f13ce29a45368a651aae1c4430c89af1a3a2b8c4b3827704e207f410990671082233c79e4f0787063c1a7f7c53f240a15c4828856a9e0f293c34d8a710fd226645a48a4b1aae2922729c98b1d6608f46138c9a953b2a740074d5b810e199a6a6c33b256534d609b811300b530d63ee8380967f414c2fc4ab58f06083c68b495fa67e353249ed1a1033921ce25f878123dd0a3e1f0828e8fe70e7445a47b39ed248123b0c77b0ce5197613083008beb1dc449e45a7897600da28dc0e906f5122e012919488ff172c271908d0807320c1bf82630429))) (q (ReplayFast.packedGroup 6 0x2adc1bd8209033e1a5c1724e6b9f4a220a4bac4dd0c8923ee4cc8d6b0d36267c4b4914112b2239c5a48b2d11f625d2710c209004d371e4d1887513322d241cd910b104135ae5a489590e523ef490348fb8c2226644ac8717133e25a48a08b49165a20f447d86729ab320445628ee49a5712e42794c8d89b620725b0c39f21f5078e34d8445191a078a573c23122a92b8e78b85851f6214b409280430af200bc7b9890105520f7255dd0fd2005007600e8a4891f7140447d497596ee23ee3038585152e21843c7c5db1f46208238bc44d0e52191200ec01d148d016e27e88f6803b016c024869b05ea00744ee436b8ee21fac5918999133e25a45948ee10a020f54093802f118a06b42bb815f127d06a615687dd0fae0daa00ecce703520c7400e855592ee286200ecd37003a25944cc87170fd100761608ce70b2e25645a4801d0fd2293c3c788e719c230f426c85550e5f040476f47178aea2ca200ec99f12d2007461642ad92b22d2488b41a98ee20b042cb87eb164620fc4cc899f12d200765948ee10a0225bc0d481ab0ee23cf415688cf18b215dc00e893e855b049c280896f035600bc48083dd0aee1c5c49f401d855a00740fe8e208e2f0aac1ab8e5d08562b7a156c91d119e0ab217ac0491489016e0248ce70f2e1a6c02d881905ea294c52d89f913c63e540c083170e1a1fac043899912b2238c324871709b628bc2258531143e213c397821b1cd62b1450683ab10751cbe18b872f12ea25e4444806d1d922aec168453183020c5c3f5899912b219242258f9509b6267c4b488712062268c43a88e30a621de457183d711f52b8e18b888d12ea1cbc00c920b054e40aa47dd0c90e5e25d44bc888d111204741ca83f48a63060418b87eb13322564324844b133e25a44389031062e1fac4cf8969111e19cc33a8999107e210428081271e7a39742988ff085eb0bd45234717901a17947da883900ba42da26ac39505a90bd602d897705e90d565948501185a1fac4cc895911c61e346208ee1024e094c7a2802f1d12450a17ac77100b6012434d883f0bf60bd429f85e51a162d143d680870ad63ed42c78e0c85eb4df44cf8969185a3b841298771107e2ca4280899912de238c4ac8dff19ce165c1aa82f513a627b44f78f3d111e0f4c62088cf123a14c449f82ad855a000c25486e70dde1c6412642f584a6049c280878d05ea2764446802f18822204462806d204e06b217ac78d04a614046e98f9503020bd21aacce709a9016e024869b00b60fbc1aa8a6114b2299c4f4936713fe0c5c3f5883f1646267c0d5896911f62ca21aac05b07de012434d83550e2e2922488c7eb133e25a441f867310823cf42118911089d1c5e67387170a96339c3b88ae315ce25944cc8b291a561fa2573c959169225bc98990bf19c230f457384d9045204047a7801f12292b8e3b889df13ea0c5c3f5883f133e25a4594877311f73b8428081271ba623fa1aacce706aa294c4fc89e3145e0c5c7ca81810fd61cac394899912b24c4c2258fb1054a0a9c6b58ab286ab339c1aa871793c227dc9888a5086ab339c3b887170fae1f2c40a88fb12b22d244b7835509a923ee4b28999185a1fac77081a7061a33221aac715262642fc6708c3d0dd22d848cb83550a9e263238bc77119ce135438b899922311c5e38a8959169225bc98990bf19c230f45b083830dd2153c0fb893f05420b1c1aa89eb07be0de226ac77113be27d451583171e223ec42968585107e267c4cb82a7162e181c4b48c2d165211ac72e426d830242fa02dc04919ce1a6c2cb826d26fa26644cf895912de25a402d8a6114b2299c9e88a2513d23c9c9b389ff185a2ca49e5834f07aa1e347ca850105eb3cf43248717119e2474211824d09522b7a02dc69b00924df44cf89691332238c5a4895904da37fc02d8a5314b6287c4fc89e31b8e45041eb8f471f7e0e5c0c082d501fe218475d8a9680b70bd434d804926fa26645a4805b0ee220fc26a881527e513562fd853f148a0dae4b78b4919c2394c57342f58d3601249be899911c62d244ac8dff05ea016c3b8836b18b24e5450d89d711d227b21b5c0490d364df44cc8b491bfe256447182f500b609b41b584d5102a4f348cb90be86d72d244ac82a1056e26349e0836b0a9e280a26ac69b009237fc9be899912b22d2447182f500b61dc44b7826d07a2339c9ee8a45187a1c5457142f599ce294c50f89f913c628bc6e39313072e06042ac82d480b727dc50e910914a1012652686d10cb2016c3e987d7101a2054364881105ea35641928feb0f96012447d920510a6196c4c083d116860c0c04f9265201101266ac805b101a2054364881105ea1a6c32c87cb0fae47e41928eb3133e25a44c0906707a2049c5a18303011e069ca0083d924c201245308a5b0e221352024c99f07b2049c4b489991692268c55e86750cf2299c51787c30f8a186c30e8f3d173613543928048a4c329746168a62a3534a3c1824feb804a499a6acc05b1ab21b2436886590d36205440688111d6649842cb929111f646a450089d7144a287450f89bf0e2218641908feb0fd546a68d487eb252f0c7418f89b8a523205440688111d6649849488a01144a287450f8a150e2218647888feb9d6626647f5896f0dd20d444c05291901a20544088597282246a675992611332267c5a4896f12d2) (q (ReplayFast.packedGroup 6 0x20dc1d892fba812292297cc83926c201fc55452ed8bd22b147b892eb832a4fc296fceb314ba28844e68a63063e0dae1b5883ea39320348e49078a59f0dac69b52af8b9a46ca923c5450a8e491a948c21102e54a060248a45003a4d3a933c63502e549864b18a4aa3f32e3453551b794d628947818a12a36b042c08682e0a367163c85351af9cd24abc42e4e078e6e381a6ffc19f02d205946ff5197906e1eb441c5155857a0dfa8a6c3d11091098e131837a98d70a8c44a45c78b8231ac2e3514384020de2895c74d077a20ea890d12b1331154e4ac88e30aa624fa885c0090111007636b801c849b0934618510985962f6a883c0cb26e943ee50382a313e542de07d827ea0b30ae48a64e679cce27aa818d22b154d40ae165855e95271e345498f46992f1ce464b50098a7e15aa801c3ad032a0ac416f4ff1a2b2281a7f5cf4711013efe31a88731f7e00da7ecc811001a18cc9404fbf8f0644827deca07194e27ca7a7c189040e090a79ac6330982263a764d3ad1405381e25c909084ab204412a4d5b857e356c8d980369bff20446d984b90e1136ce15891b5004d325e1d68293041206541214c2399262a4c5504c179022305a5d9c635057a2eca60bd091156e12e49154acd857e356a55dc9af044e25de1ea8aba8f531de423686728a630fac01b401d803a293217ac8e71526408200ec049003a291212ad2051fb1007600e82550a6214fc40882f50bca2d3c39a808710722b8c2b58fb50b1e38341a69059168a3df4004804b0c1a372c8db8363838a0c0217ac01d04aa14c434d836305ea1c3439c8d7111f600ec3d489e114c227dc5058f5b12ee28723d4c8fb00761c3434d8611159a25dc3d44acd93d63e544ea4977902203841d485ba91f7481429f90ff010a4db217aca4713ba1a6c024801d04aa14c41b1808711f60bd470387ea85eb00ec29887a91332238c41f88430ebe0f444f98a0703020c5c9158aa705ea0a845668fb491f71a6c04387a923f2293c4218b87133225646b588e707a223ec5038e3d01e20c9479a8027135a08c40c78ab9001d1ea64ee87a926fa37fc41f89990ef21dec50c884307ae2a5c52788e3169225646b588e710c20e6c4f98821030203fc16a47a990860f443d48dd49203321c50347a9856242345534363803a09542988363148d14c639b84b90a4e117c2f184f286c7007412a85fb0a7e204434d83630e72481417986970a622b1c4cf8c228a6318440f18fb486c727740438049003a095434d853122261fa43f5830d062e28641b19051235d0d8e91583630ebe1e9c3d4884107a2105a298c0870c22012400e82550d36267c4cb89691e4e14c41f78977182e20f444786730a02049c017890107ba15dc44a82ab1ee5305e9ad88410ebe267c4b48f27133217ec64b85cd240a086c5278b77169235ac4108a07072221843038a9692ef48ac1b1875f10820f4415b8aa686c748ac2fd881112ee0bd47ec829504123a3c9af42f5a456204490282f51b660a541b145319432021c00e82550a62305c735c83d27e5305e18e8b7b10821d7c60b803b2666089c4f54c178bf6325c2e68c16992f204460a90db0cb63ed49f29334982f26645278b491223232c5034531863a1a6c4cf89691e4e18444cc89591692265c00e82550a9614c41e8883d0ce615dc44a82a1154e42345278d6b122238040c089f28a63007412a85fb102221043af85310b9a48141048d170fb60bd41c18821149d25de2fd8811211a0ac417a8531a1b6441c60b8fd885eb204490282091d921c1212aca4704aa012400e82f50e6a021c7358531108625dc1e88c97279914c64ee8735010e1a6c298455589ee19ca298ce6b0a6215547a74ec98b660dfa2aacc871406210c1e88c968a6314c42aa4e6b8e6a12e429385e909e514c642186110e6a206436e87970a6239aa710c52709e5325e15b8c3b954e49349674ae39ee220e217ac04905ea2912553c8111d910bd64ee8a290d3644645538321062e0c3417a861104aa012400e8811133225645a481e3107e210c3af83d115c6008c01287370972149c96584f30f9a1f6c31a86330b9a067c61d8a2513fe27440078099168530ee4108c3b13e52b8e12a8aa7062e0bd400e869b132e210c1e8899f12d23c9c3088999179e28644f988fb14e214b478b8579140e24fc092804305523dca553c2f50c22095434d87eb107e265c3bc877b179e2b8a3dec5db192d0bd612a8049003a1a6c51483ef10aa444c3cb883f05ea1d7c01287370972149c97d87bd04b21c1247dcaf510220ac47108aa685eb0fbc308899912b21b7442182f511ce23ea571cae310853b261bd8e2186f2038471042f587de267c4b48f270c22266436e8b8710860bd447dcec90a6227fa17acb491ad62aea12ac01d05ea095452389dd0d363ef447d87ea9f7b0c742aa48fb91f628a27a7c977142923ee34d87350f2e23ec2aa899912b2262430889a310ea206436e8531219239ae73589f291f71cd43cb85550d3618444cc895910321b7429889f311f6113432284dd271d23ee7358b7711f539ae40883d107a6281c1589153249a2b1247dc69b133e25a47938999134621d45968a710c0e39aa12ac8fb148d092612a88410492094c0e748fb93ba1a6c88c82f5149e23ec51449958c662652793c1ab0ef64472764c81107a24f44158908d06f2) (ReplayFast.packedGroup 6 0x4a4c40e882123261c7c1c38a2086ab0d5413e4ed38672062c1734cdd86723372726c32d1d860c0a724c2910829384651a8c2513fd2b362a38acc90e7189c4394db5820e0f2a6a1c4e30b9534c66b888729a570e1c5a488f121c20d6c3868e489313161451a47b38e3226222d6c5ad0f65349e2358862998b281c5228a490e2a31268708a18932b012c04f4921868a107248fc02121fd24463e882e091f715144ca476b9222286227cc0811a6113de4b489870ed64474123879a88cf1c84440902705a239a4321855e86d701945584049a3e23ed200ec049003a29121aac92111b5078e55485eb101a01665618836803b2934523869b0092007436d928111f6078c02c83550e1a20340e384671d6627cc52584f70a7e0dac62785830ada13e480444f7998a3acc0e3836b9332267c1b58959130e25a400d8af70f361e644aa8b9502f6091c27b851f124a22fc0d644f99c1a4ae2233c69b250223ec0f180590e1a2aa407889f326220dac6da8c4e86d71d9c4cc899f12b2261c4b48af7240e1e644aa818309a613dc75c43558b9a1794562874319ce0dac523405983c623ec940880d0092007436d81c70d36165c043805919ce3acc693835514ba27dc4e48a5b06321c3c3f590611ece318c41f899908ce134c27c817b12de14ac84a893f11ee1094153891e86ab20344f98a4b06aa3ed47068fb718290d561aa8c49198b4ea46274c499d6626644cf896f130e292438790950f32128c28e84f326510d5642c8cc506aa350c1aa8999133e2cb4471896912aa2e5462483191fd23ce46958bb708963b4c7e789809a871fac8fe8319137d0d5675992df14620fbc1aa4d27803a01640f188fb25021a6c2e685e5148e292c4f98d2714510dae75981c713e60dac1f78a2906aa349e69392591389349e4cf896912aa349c4e24355939a298c18c9259133e20fc4b4835486d70dac6a18c4f23fa349669289be9a87267c4b4895518920c646938d2b942a4b3c5174d27983e15dc7694d258b1628a2624c9bf13960c4c9674059810e4a044068049003a31246928023004a12e469585211c9a1f343ec92ef00b1349600e928118924ca440690c69893078c47d92810d3617342f28db50fd226645148b2d13e630944e24c39841216a20f1c1e314992c1609c860c89273e7401b41e383c6291a233c99912de425462b84a31891078e024801d0db6119c1a280150d364c44582870d03c6160c24687e9133e261c4b48eef1a49078e024801d0db6119c9888493160a1c343088345002a30e49768c4f14e2402422f81e30eae255c148823f15f64012582c4932622012400e86db08ce0d1400a869b010e2c142c187e9133e261c4b48b95034e349c6924b05803a012436d93110926021c00a869b187240245824d278e1e292261cc4932622012400e86db2502005434d85e5160b29c452487e90e1e4bb2249d3110092007436d928108ce0d1400a88fb0d362c142c184930b1e12343f4899f130e25a45ca81a71a4a1c3461c8b310bd234aa61cc69b0fd2267c4b48b95034e26643088c3921a534963b38d251a4d30e61a2880d158a1d0c1488f4f03d6350c55c8a29001e27cc2d4852d1c32281a582c049003a4a04233880d160a0eac59883bd077e38442f484b9010e13cc2908e4d0f9a1f6402c4b05a622012400e86db2502119c1a28015160a1c3455492ed0292313c064808114e12c1658290d325012c169888049003a1b6c9408467068a005447d869b0bca17a45628743052229c43f48999133e25644b48b95160a069c8c6852903d614346a1870488cf119c5264bfd8b1e15aa233ca47003a012436d88fb08ce339c0e389f314321a6c18992cf14910dae7598a5d144227ec531831306d5119e940801d08ce297c5348a23187221645fe8ac322312ff63b38bfca23320349128e0f8bd220ca61cc01d2502203442c8c39155217ac41b4c39a502203441a446791f64a0434d8597223245c41c1931118721c343a08aa90e862b0c0888d3108ce383a698c53f22a1119e024801d0db6005447d869b08ce48bc3b380150d36267c4c389690f362e541998d309873007442c911918724a02707ca1d13ee28b49fc8a0b06260a8c3f58ad3133201b447188f118b2210c5bbcb771c1d4c4600e8a4aa60f17eca065171a2324a04406801d22e1119e0ba81a3001a119c5238d278c224c1c693522fa62247f491753119e2227ba976c7670d3626644cf8959130e25a43cc851d160b1a6c308876703c62c12693c6110ece2bdc4ab895915f6260c3398d270f3144669408049003a1b6c34d85e5158a4bb498883b304720ccc00a81eb149639bc88c8a1d18b2282a88cc1a7172a25a44cf9118a623007494088590bd635ba976c01d2502216456285eb047a35ba47dc8fb14992ff662c8a1091f74a04024801d0db61a6c97688fb17f94c1e2c18be697fb339c1dd880d260e20e468793f10e1a05d40ca8be7004e13bc82848fba5024bb41dd8049003a1b6c19c880d0d364c4498988390e1a2aa43a188fb14e24c540ba82df0fba2ff298ac7e9133225646d9caf7148d2ff61dd82df05ce0acc40683bb10721d0455487431b0601e45fe91f09b0703846c18db2a6270ce41dd85e5158a17ac0ca93aaa6230eec4069307055e4be2983c5e9158a4bf60ca8e56a5db4a04024801d0db621648e4880d25da)))) (q (q (ReplayFast.packedGroup 6 0x19443274829905236a2823c815208d4d4e40a8acca4af14bc92b52b78f2e4d4a62fc7e518bd41e64059078880f0ebc2034c05a56e3012233c72308cd360e6c180269ab703a46ad504d8b1e41329afc6ad1eb54be696e93c6a437486c07752ef901e4bba327c6250c9d13de34e84f6a1bf202c97c483187c2437a201c2b1080520a64188828a3eb00948fa4e4d8d3e45026b3c2b11acd16b61f38e4c8b5716ac2d642139022084a54ed25315393c9e3508f2692bf204c4af40c3902a030a5c4c02517114d662b4941ea6a304ec9a8532f8a8a4cba965c81125951dce30c87729dcb204c7724b7585462dd2723cc051c8d13e62f384f89873204c61c53538cd63aca2b2c8130ac9070e3f281c2a69f0a8c9df5345a70e43a2978c2b325e14436405910c98bf18c462f51b98c4a46e2960c32d258147ae34f87eea3af13c48f54b539016475a203c2af16a5100620384009bcb18d46f2512b909e44aa88cc62b223140262f290089ed70f947b5405b899a016a2d4c8150b512fee4068bfa956f204c55b4d39902634e2969c7d925a54c661929318a1b31f9486c52b7901a4ada934c2b324d1492e3f1924a819b00d40665153901e454a47bc4cd11ed3c963128f24a2f704a49fb504b8866412a29ec2410a793a9e1a2917a9c1f1cec75348738e6621ca5e6c03d03fd1ed63da8bcd1d42383c9f0533b94964ce650393378ece316450c51d3901a189c39d82130cc53d2e3f18f4aa27f164c40387cf0b82463489f4bcd9c1e2f343da884d268250249e751b1a59e2d128b5c4e50ead457e287849e9e970cdc5e94e0f8f6a212c9948d0da1364d6a585c84b101a34343a28833158a08e411e87c1091233aa564c80d1c1e1d145ec480989ca19823daca4f16161ed4564880915031f8c8af833d0fc6416c77a8eb3149629245038a470c320abc3f1833d26823aec1e88a8116863d2c4b28f19034e066455e86a513b9422e0cc93f0989714e46254ef59022189c6674d4f8326422a404c1bd16161ed4564833d161a20243e686590eaa353a760c4ed0cc12b265278b0b0fc6457c4f98a070f6a2c2c1988edb0fc600ec9238a291dea20443138ac90fbe26dc7604ef5948e292c296838d0546292430c8f7f1aad2e765ce8c249d53164c8d84e8b89121f026dac46b16fd2d760358587125e23945ae8ea905a91ed652787b5148d2d465a890450e111ed60de87b51b6a164c1a18ef49b6b1ed43f1832b055e416c8638db50fa63a2a6dacdb50b893a2e82d916b199d1ed60de8a0700761ed442b87e321311ed658581bd00763a2c2c9834b002a2f4440387cd0f9e1f2c8e98733159221cc3318479032e127c3d587b51a2e3a8c8bc4e8b9452271487d939514323a2c4f953358686264a754c1751d51053e3148660822f045c096814ea6630d2c4c953158fc647161958802a27f0f2424b84390a1e11e2745c3d31d1536d62e5848b09c647748e285f896174bcc6da830d1616291c5278a451452281c50c861107a614b419589f321f622641134e8b862201ac128c251044d36d65238a450c222c2c50c8a4f140e28a42968db513e643ec44c89af27e63aec64392d521fa40843bd8607227d36d67458a47161636d2863d2cf05c20b8c6f390c69b6b06f43f188070b26416c6da916b9022474a6dac2af0b8a1f7c96792ad05c250740ca8db4a0b70abc2a3854520b648bc67b4b0b86621f8c0de8b0a901321440de8b0d067a1f3c3e588090b8a1704998931522d54cc69678911262b2bd425c84e50a4e12c43db87c104be1e52967c04d020a02228b5c91101764d5c09984189d17122c5e6885123ba17340de8a47149e2914514876b0c2226bc4978e8b21f61f8c19588070b062b3a749c34b100d2b3e15087c7159e0b825e6c1bd179a0cac19a935a9c3713c427487c08cb30ee40898910837b007436681bc84e31b3c32c880d0fc60cac98a85470a8a003c157819322d649a4138807f16b106f600e86d9037a4d6a5d8c5931c3506f600e86d9037920b6994880d17ee213419e8e9307762ec491f8ac517ae013e11f91db009e0b7a0dec1bd003a4b3c41692faa65b256c57b51c99b3e2922416c2af065620345fb884d176213c4844823f158906f600e92cf23921fec75091c92652203415792810fb2151c2a281bd001e1d04554882d21120b840b1807f20b54ca6406884b25762b1491b53158d9e0cac3278ccea59f4b3c523404f809e02228a8d15106014c4e3b38a6aa62300cc9b5465389e21d72305c62b0c15193e329864f04e14b3e00e86cd259d4bb6159916a850b189c40886590fc60cac1578ccf2342151c14252dfa5ce269a0dec2af0fc620440de8aff1e9604dc99f83eca59f4b3c5274c4582ea3112967d2cf24c1459640887e325020cac5eb85470a8a4594917905aa4c3498452252cf8da60072949cb9f05a94a063f191f0a4b323743e4522f82c6003a8f8c32b1b920abca0e87df1fea18cc97351d3a7a629220d4c7e30ee20abc0d48965185a3b840d383d11e9545c62c28a3097bb16145ee8fa89c1f1d3c70751518b82474c2e5436b80da0daa88cc7510322199a87fc5130989434e0cc932281d700cc00584bb01d6172a863c23d020e009a4bac4d912e92b2686d848b159140161188ab89593130486d8ac91fb1375e30c8dd69f9f2b0411983ca9f6f04b409b80c69ddf) (q (ReplayFast.packedGroup 6 0x423440a802701c2100a555c7471929072636387e70f6a0ac440a832b0fc6353c45b87d90c52072455581990336195c00b8ff5203a47dc2019191211a3764293849a9557423c3a3846119d50726363832b1a9e22dc31487e305622aac0cc81c91fe92aae363832b1a9e0bec4b5c075001d22de3f188151b3626dc9aa42718fce1ed40d5827110e7215c93942858fce1ed40d582710562205414246cf8d9e0d048f3447f8562423484782e1033601fc01342858c4e0cac3f18ef5136e43cc82d82850d8e353c00742858fc6215c1428bd484e31ac41d882b1102a0cac1388d4f05be11fc5ac80e11acd1ac640a86270e7611fc26ac667010e198a0f4c5b306f906ae52384d50fce1ed40d581e90ebe20543b38e710ee23ac45258a490e6621cc3318ab50e021c0c01b823101ce365c9658547057e399c6b98139273916fe3f18cc683d32b240f48eb2835706ac50c41e98e76189c40a86cd1c1e198422b846103d2489494641ab835626bc4c28a2909aa27cc3f387b5102a211c41f88411d7617ec1e883d5152e1f8c15b86b1149e2b3460e8aa121fa173426e870d10c2086c38e90471492003c66390910b7e34e2358c8470fce1ed475d884107aa223449283d11592292c35889dd0d4a31bc13d879d09ae3f02358c7e326620cd433981b7056e1f8c1829059102a491c700901d198e47dc962867b9ed20852339c7e3056e0c0a0d5ca1913e606ac4b3893b145214b426a87e70f6a1ac435289dd0ce611ac30d867b034e1f8c6348aab19c51ac6514896709aa091435889dd111e18e48b7830f11ca24bc4e292f9184a136470e8451054e24547288e87003d1ac64b382450ce71f9c3da892f0a5a18e48b78e01138a4be43078c251132136415282a71c3909162359194839302648fb41ab93e606ac51484d5048a19cc34d896711ca24bc1cb89dd061e45bc4e2806b184a3ce45ae8c1b05aa17642ed8627054a05f40e48a49110a349c5bf4245835628a426a87e70f6a0914339ca4b1592293a122c7e3066a22dc2c983350fc622dc2c18397038e24ec472892f0c721f9c4e292f91c020c446128f39183618a431585cd054a1ac4007896b21d221742fd8efa835727cc1228a2909aa292c4ee86c715920c3c527839722de259c49d88e5125e14b496e89c51d7601ac612903516ba0b542ec85db0c1e05f4430867503562a5a122c9f309aa45bc51484d50d9e259c49d88e5125e14b43f387b525ba292c5648a4f138a0e5c81a8311184a3ce460d8b5d0b9a1f1415286290c5619cc33a8f73001e069c1229345013a31a2700c8151c0120965a488249c03366c19a92469557160c96e834b132113564f984d5148923268a6830489ab135450c46ff8db21f9c3da8815002a0d2c2c9919d227d13565239183145214b437f8e930fce1ed434e8767242a277413d8f5f0e421c8c26a89850f3a211c9a08ebb0a3e0f5455544d583020c3c308895b1192239444c8f4d1c020754153844b10ba22047e184d4a42b1d9c40a86d9107e4d042fd83d10fc60adc84c8335100e0c142c99247203a0dec4178b4498d31f8c15b8c68a3071bfc5254f5f9ebe324a750c2730f35146e40a88330a3620d2749c6ff25e535162c986d91d25301e26080c295cb122c32946ff8fce1ed440a86ff109641ec2f485eb244a2e8441a46ff93e6293c6038a29148a00d401987e70f6a291c50c83970fc60adc90f85cd268a460c37f8a490ee21c5461e8ae5135e128c4ad8c9313ba17ec19a85cd102a3a842e18d4501c205347549246a307205425f878121e62bbc0074c078fce1ed440a8c070c1a372c09a813902761f8c15b830523060c2a603c9f3149e28a452287e70f6a291c40a8a19072e1f8c15b8c07149243cc90f85cd21d2003c10885b707022ecc0739214a503210c41f83d10ebe2eca90fc7e3183a26bc4978c25138a0cdc5e94c07856e20543b88715187a487c4d781f712b6324c42089dd07a20e040738c06a1e718cc8794bd38da62f4a930c3371dfb164c77e4ea18b9a29242e0877109462b92733c8150062039c2e285cb09c6368c24585f906fe044c6ad8d97098a003410a4d9789824eca6a9c79d0e42147a540d2e1143520b636993148f6b1ed452646238c4e188a3dacd971cce291c6a9882d22661ed42fd91f915024982416cbfb1d4220b26a9c7b50bf627ac6a98b8d13f549ce36693149ccf281c6cb92731cce4c1c3da4b3986822ce2855cef5250131ee5968b49127e31ec5674e678f6a17ec85593291ccd42ae6e58cfb0bf627cc5ad8139006e142c28c8a4f16b641bc15787e3065614b404786d3100e160c2c9857b1e3224e40b18b49038a31240eb90aaa4e728543da85fb190d3bf63f18efc9f9749cc9404d979f9629326a9c6d3007621441a382971b2e183409d8d529f97291c9b0937f1f9542663f19098a6ff4dfc2fd8b8d14954dfe9bf8a069f930d242c98fc8a6ff0b049b6513390a244ca9b6c8511a77426c01d412f8b26005436c8df90c1a04e40978d3aa1331b6484c4fcba6da4d82585c84b21352b2642586c716163f2c564537d89d614a29b6ca070bf637f29b5c291032e3a9a8cec49f233a12825d1c52717454d9e036855ca6cb1c8c0c18af6a6c31ed4526507f8a5e41fa7c1cb9b1f05360e4088d829ab720546ad504d802a413290dc7e328391946004921a8c9f) (ReplayFast.packedGroup 6 0x3a456690e91ed22b120d8c1e3006a00cc0d88815025e1f84360847517e614347e182fd26a62a7400689471806476254ed25323162a7217ecfc305fa04ba7e1c1e3025e11d440a90e90b4e2eec10c800e8b4f00d401985450b4e170210cc7e10382317c4a983030a2644e20f1c12f03c64d4c7a081e326a606c440a812f0fc2086457286c11a3a3cc42398bbb001e1f7c0df85b11f9a1e4268ecdff186b409401b421983c64d4c42b8815025e1f8468e86c110063cc42398bbb001e1f7c0df879125a630d473380e106f20b5c10c4f318d2a1a3c13487909d271f8436181b90d2934769a9812f1bfe436c0078c3b97661e2c01b41e3825e078c31786310c5a2b642f48d1c95b304bc318862f263d078e40a812f03c62b625a2ca310ec628ba56ccc3b0362205409787e121d22b643608b450fba151400781bf0f22399c96983790766425c0d241bf902a1a440df816b27c5356636087e120d207044a983030f220cdc7fb4d1d92fa003a61dcd8d025d2d1640a87df0b822d1468e8bba95b3205456c87dd18761d0425c8839285a170a56cc8150fbe356456c87431071363619a8da49a3b10e40738ab58d2a3d8434741b1825e1ad431287e103624d4c55a830903823a4a55ac12f0fc206c442b8d8d26a61ad43128d1d20d200c46ff879091f711cc22b88fa836304bc35a8625102a1f840d88033006a0c247e084752452143455a82fd23b243a42308e93244a05b255ac625156a06d47984fc18a26143c34742fd902a078e56282fd277506c609786b50c4a1f840d88fc10d62078a7e0c6b50c4a1f847e08ac51c020bf422b8bbb24813f0640a880901c22d640f4d38d0cc1078e40a81e30e76383c7e0882f131607a438441b18c4a205455a8fc11012039c070803716b206c43308d2127113f0639d80d127161982404c5c319d213844044f5f866a2fea7a9d2cf06fd387670e89d0976b20545da4b9d973a2072780c3b1106d3bd630c86e89d631a9463741b1806200d4929818d03613a4e9b88a9c975b1f8c5d64bb5857e2ed2738c23f034530d640a8e67186a1712733d0e904160804823800e9a3b1f8c40a93531a3a027c9974e519412282c507896314252afe7008abf0cc138764e489cd12c6271a540ca81143934766908d1d1b35381e08e83f49c03199411f86609bff301c07393531a72003a603c0310066301a6ecc06b05a51d7601180210eb9365e27887589a470d1c4288d22905321344148daa9b070a346bfc1b703e53486315916884c7098c1bf4cf78f821edc12f82988a37212c28d907b0bd62e82671c71513f1329640f8c8194921c54522442d857a10b2634c49f093a139c294408d8226023260dc3351a41305e2e5919b0b8910de24e843723012fee15b83e9230d2f5e3878d1297a720e42799224956b17ac5628b591afd24c611e81a48f03097c0f941e383c6146a37fcf01104106ae4288b1a825f06ac899812e887b498c41441ab83564bcc09787e70f6a21345fb8dab158a08ec95e4287897e4c3a0d5c12f1db6291c0d587e70f6a292c15b812f17f6293c52487e70f6a20543f183df06620c0c0d38d370bf62b348fb8d9b0a8a003c0d9816d13ba0e0c3528d57194a4c5a0d5c12f0fce06ac3da41c98692264a0d5c627102a1f8c1ef82b7066243cc4db8303001e05b460b83a91ef106a60cc9032825f06ac09793290f020a1c0e48a47065629145248a4f13ba1a8449881a8850f06ac0e48781025e0d0436a87e30fce1ed41588bd31c02320467b818b032a003c55a8453087a149c24d81db20de3d4c57f412f83924bcc09781ab0fce1ed41d8878105620cac16f8165212e0f445ea412f839206ac3f387b5102a04bc42b828705620cac3f18ff5134e2f5c78c901d15ce0b741bf428790ae1f8c59c412f83921e0409787e70f6a06ac15886ff19020ec440a828701c2506c5739383212d2f568e48a4a825f1e040e486ff0c6e1f9c3da81ab07620ac440a834120660b840ca8ac50806411c09792ce8dff1f9c3da81ab07621e0415888150dfe151c07485a92482100c6b38231106a1fd416f46ff8fce1ed40d5878103921bfc5ea42878562100c1bf802500422b9c1434bd58562205419587e31b363fd42a292de8dff1f9c3da83b1056220541a0903305c206545628ab50806454c27784e501ce4b3c27586ff0b82306c00746ff8b721bfa3c0c7e70f6a06ac6348bd50562205431a821119c64b243c0803701ce0dfc703908c97ab06ac0e487e70f6a20545ea87cd0fb247c45ea81ab18d2072431987d90f9a1f9c3da8815001e360c1f48fca9b07349c90b83410c660ac401b9345097e360c81992ad0a7a4b9c382836516b5360e6938037102a03a43ec84bf0b96142c90b86d5068218cc1588d830b520b8437b92e70f76075c57f4d839a4e00dc40a80e9097e172c2859345242e1b5429e93bd0f760d940eb906e9a4f0fac04e8b5a98f314b463c4ce38f06083c9644c6983921f9c3da81ab18d21f343ec86330c6a30e442b8b3922c930e61d88ce31872003a671cac522a61d046c14c698fce1ed40d581c917aa4bcc1088009056220541d8909725e20dfc0708aa928364ee46ff4bd58fce1ed45ea81aa9837376c3064bd5902a0ac43f189b721e6003a142c02300421d62138c6270562064c94841c983560a140e48270959300840cd8af2956b))) (q (q (ReplayFast.packedGroup 6 0x1f4c9c3c47325694e163eb87d31a2a06ec8be537f86320a9c02f82d0a6e3256485f817b0f1a2d243098ce1187a25d4163839f127e221429d8ede9977189465d51ff8d9a16348f140c9810a0d0c2c891ff0191097e745866104be12243db4e8b9d1619829b0c3bb109a20d261fc7e1187d377e6ef860ca6b30ac4170908f010a46fa609cc130f4220e29a9c7d10fb630a27eec39704f63f741f953458c4e3de4333819b032647342718026a00b20349ac4fd9a00a3f62998c585142933be39c8cef0f714cbe0cd8662a6531ae47b253179f4e147a987c9d7064226fa7d9c7251f654c1e0c984d49243051c49052e189021a4a96cc6c318cd4b4e7618aa508e64762965d3272835237646e857ca593039c60b51ab8e921eea7c1c6250d661a3a329c48b0ca63f625cdcb9b23563e0a962c2090e094af630986a9209d4aa606a835ea54f18c44d3528d8326494a939c231042949c63cd87991f4e4152823c2af208d498e0dd92a8a08f026c82347138e2609dc3cd51878c6206d41844f159b7629a48c38a549b7736ec78a89e6a37718948dd5247948e1a8c525523d95e6065c013521fa31a4a9a55ac6b50c4a2ad21e6c417083a48ac57a8241021a0f3290aca0118d627b2474c38511d1399e3628e66a3e7292452289f319622772771c8371dc620ca632cc65145147c600580e4a33b484c3f5519b8a4a1eea072c0e5006d3ed67da85ca9e67163c79951958eaa32da130c26106f1464619980151b05461e35689e4a30714f48f951818da248f28b4ca6113ee3e7c50551658d6e18947004fb58a1e10e460b4bdf868a2f7a5fec53f17fa3ed2842c19321092cbe59787eaa27f299c3098a58a27311cc221512d99fa20e2839c6c503d93ed629f85c51c1a3ed2823c329060940c6149819503e9064631581910cc53fde5ac8027107208f43314ad5989e2b549034fd7852607d411f87ba9f9b0cfc8f34ee39a1e3b8a7e5ca5913fe3e544f440e581ca305a7e1c6251f8231fc3308285157d3e1653586a914b13db6148841503b2090a7b0ca6b13d231bc5124ee589ca20e2666c14719993a4e5328a570e2a29b2733c1b90d250eb615885bd075a08c41bf4dff887236f26d1c62f0fbd36867b68c689ab7407418549b9861e26e26acc627238134763558c188f0300dc7b0878098071b345884bb58f1641ca59fc1bb066a45f468a4a9f9f8210e455a45b9a4e2269a28dc78b0e15142e1a18cca837f13a429441b1902a04bc0d881bf0c5e18c4316850b01ce04ec15f450b825e16e435d81ab0b72146c09786bb037e18b4318862f0fb606c440a860d1b96003c28a850b0a3203a49a286930cf6122c0dd8299040614f43dd45b9825e1b040d88a9f025e06fc312862d0c6218bc0d885b9006a142c28c800f268a300c59f45b98b722e2c10c86928b7316e401b8693001e09845da45b99ba209945da800e837f06c42fd812f0fc216e435d88b71a3a04ec7eb87dd037e494a15fc031001e0afc33d4d43981200da68ec12f0b721aec3f0897d03612efe1178214837f2efc0df497d8c1a22de28a85190d1d16e64be81b1102a04bc3f08fd70fba16e445b8d1d006204ec1c08d3902d61e447c24d1d8fc200dc10583810d822a6a33dc67b070133a612f825b0d2130ee13082650d2125f609787e10362146428a912c8b53070418441e184121ce438141b1902a04bc0f0851b03621f64318862d1e8203a4874897d0b96122c01a84b10b5125f640a80e912fa43a25f0c68d0f752ece0118da08b5317e410a81150b5107860f0881503621f6409786310c5e003c07485cb0a1e144c8c6862521d2300c3608b3f8d2606ec8ec41b183c206c41e8812f0d8204bc01a80330fc22cf45f94ad9840a0dfa4becd4312f92a76360812e95372ad45c58af10d21251e1318d5a843309ac3c841e18b6e06c60d8851b26a604bc35d87e11e822f8409786bb0356146c09786bb102a1f840f082bd181206fc01b877f01ce3da41bd838102d60864011811519d1086683783ce83c3146c9a9812f0d7620543f08219001e15144a381e10872030c2e5878701c21a442fc825b09e213a43dd4947902a17042e280e7156a169e21c800e84334d4c40a8d1d1ae2003c07092531675078628d848b025e1aec40a87e10d2a1a3c00787871ec2151410a80e71052368c1be41b1902a04bc0d8821926a6251c3f081e10b4e2a7454d8ad90d820c2256cc00d180605b40da922b09d22b3623a91d89537251c0979253001e462c23b8a9a953b00d424587e10d6a0c2454e8d970cc619840b184ed042a2cfa54ec789176638fc23b800e928f3d0409745a783c204bc2d389470d820af409788150fc206fc3c88265070216c496c49478b4e04bc0d8821926a6003c36087e108e63cc2414c2b115d1169e0f0812f036208642d38ae51a39169e10c88151a3a1cf47bc903101c2414c3ee86f90b950866414884d16ad078640a812f21d22b640f085a7001e2eec23a82188d0b144c2878c5e83c304bc0f0854521d21a1400787dd1ab11a160f081b105fa43a40978dff18764d520f0c1b121d2205409785c10b8a039c4a3803703c22eec96c800e83c3399c17e88150fc2411c21c83a71e623a4c1bc86b503c21d4c3424947836243a486d8ee5074e2adc00742fd909a36aa0f1c2bd25b106c640a812f03621f6c3178631001e) (ReplayFast.packedGroup 6 0xdb622f857285ff18b4145c6c3167d079e622855e83bb3f0426241d790d624642968e8d0af20254001846e81cb18945c990d907ce2bc205fc47308ae126a05dc02716b23252045c015068a4aac04b8297257e3a9c0da8037028e02ec05f8021047e08c411e81971eda107c7db8137109e163c060808b00a24744072868d09023f5a072c00b0bf204ec1e8849b0f56075c6ee8e750fa6039470b41d787a21f2c9a88e16817f005404b8297068a4afc75381b50176051c01381a3017e48bc23984570936075c490841f026e044406041d78f5e32ea05fc34500e64e2a05dc023004a149c0d184610eaa2f8424d4097812e49ec5e8840d0b1e025c17f83bb017e123424280bb25d6009a05dc3bb068a02ec5fa8ed320820ad400781dd09c63b9205dcf9d00ea104400780bb07760d140eb41dd8fb61f7422141d786da079c0ee841512660f9c3e687cf16e200da05fc2ff07762f44206858f012e0d1400a84e705220a2c013845300ea104400783fb055e02fc0eb83e70601114e1dd8097068a00545fa8d411da60ad40a3845289cf0bfc98c8bd11d4e06540138345002a07cc17f83bb081a01d405d922f1222139c1fd445387f6003a21bc61117cd0fee229803708e2413217fc40d0b26160c1a282ff08d20fec86992f3052e45e40d38a4d086e1a0e52284938d3e291a21bc7e9133e25a45228b97148d0fee20682ff090211f42428593068a005403a80bb09260fec21b818b05ba003c238803709ce07cc14b885307ce1062273c1d7171510de3418ea687f706646a7866518fa003a17fc2ff00ea0fec3688ea887f7103417f80bb00ea2f442c785930b060d1400a84e70d0607cc753816305ba10dc4298c4c85ff10342c785930b06025c1a290d31a82139c17f8b43055e0fec1704bd1812e0d1403f81491a812e2e1f38ccc8d070a5c97944e78dae00742734493812e00541a280c10516244416e8ea6886f0d1400a9031004e0054293849b08a6003a206c09717be10340a38492881b35545c58683002a0d1404b80c500ea020c02e8bdf081a2f44097801d14e235fc21b8291004e148425884a1088a13b42309081239629cc62a852b17b510de6aa8097002a0d140628083025e007403a840d03e63a9c0b1800f033206549298471086e4ad40134d55881a00543628475093e1484013819505223a9a5e8cbad0d06025c00a8345018a01d40418d551afe2f44754d1f7055e3f326bfc345002a0a5c29281f31d4e127c0b18471001d355636886d717a12e2e3418015171637e43688c0f8dae1b149794b8b812e2f7c0a3860c8d0700541a28097018a01d4041840d0822003c5ef81470d0611c42494683802a0d1404b80c500ea020c2068411001e0eec34192fd004d1a0e229849d09321b5c290918d26fa13a43414b0789e217ca206c34500fe02ce0a48d88815f29a452f8abd14c9025e20680b3068a005404c82af181e355403f80af012e0eec208836d25ce06540f38027082a114c9478471160d025e1578c0f012e103436c801d0dae1b4434d808f171535561578c0f012e103436c801d0dae1b4498c8bd0981f02cc1a28083240615bc66e84ed23652f4653884e6971729c462a91cb1bf61fa46398f168d0720e43e987d50885139e5268a4b149e29148c7886c8823062c15983bb25d1103604d80b3068a0054206868309ce00dc23880990821139e1a28015171510360598345002a01d403f80af09ce4b9c206849d08e200dc5c5c28b1afd139e0068410881b4b9c2298af5004e0a445c5409781660d1400a86c5234e4aac04b803708ea1a0c24f849d01064b9c2868457086e2e4a04bc6c5068a00548d380b3012e04dc0a3800f1b1211cc03f849f093a139c57a8e49004d02ce1a280150b06164c059858f081a1b148d38d55181e00cc8a5838307762bd47548bd0981f00541a2840d0d8a4aac05982ff006e11d49618af5181e0b9c0eb86950fb63372961c40d0d8a00547549086a55706e414581f297a3025c0078f4108e64ad424d85450a4e2f428a5c0b3081a1b1417f8345002a469c05c82e7122200dc04b8137001e3d0420a847303ae1a52843c475209b148424d4ea9881a1b141a28015234e114c8f74d55a586118465a4bd197a2355452c8a6b210e29b26aad18f148a292c4368a4c97a326645a48a4f231e2082206c3450166434c2068bd105ce0eec9794bd1816610340cc931925e5103605c80b3068a005414b86d722f23a9c0b1819917162bd41dc840d0a4e31f40078637271635c490b87ba881b062c0cc80b30132003c5e88453081a4bca5e8c0b32631103600a86d70a4e103424d4b8b83e60be420a4911806a00c414581f317161052341c345002a362424f849d0292139c209caf52556009a206c2ff068a005420681f3055e33d404c81b7006e11c4208440d88d2023c34184131d521032341c08f05fe319c206c2af052e0d145fa8fcd14e6472c7dc8c5521ea10348a54411801e0f260c581b303e10bfe1a280150f9a1f3c3e8891105c633740c582ff03e60a2c20680c1013600dc04c800f08e24ad217fc345002a0f2417f80c087930d143e882e303ae062c48883b9076e0e9466e8bf50f9a479c00a814708222f4417f904d0fca06dc3e587cd006e14841e4849b0a2e355497943c9888a0f2427791cd0f8229cc341538b812e051c6a053898faa)) (q (ReplayFast.packedGroup 6 0x34048a94741861a26fc666831913d9012690280488beb20fc12b88428b7f1b445d244038bfa17d211ac6270e76202c8e141a989da2f620a7cd010ac648b203ac65b0e8216fc335865b029e002415883b1101e30e403a8263046a189c6cd80090352071402a8afe80eb196c61c8ed300ea0ec415881a9002e053c06e804d16b20b848a987fb0ffa17cc27484ed094108d615883b1101e0dfc2018021004a08d42f991528e83387c49b45bf8e8216fc61cc14f1da60ac41d8854300fa3264170819b0ffa26b6680856c8b7f203c1d882b100ea053c3a0800906560b7c170819b259e01442df84028e83196c0a780750762203c49b83d10e81196e0a7800b001206c429f8f9d21d242c432d8c391cf124de0a7800905620ec44078951009a2e248164741856224dc19582e10e823d5249bc2b100fa1fd619582e08e830ac45b28a3b06560be493d82df05c22b9c7a9414f9da6212c03a82b10762203c3a081b1029e0cac16f82e1259e0dfc6418ae707a23d540dd87f516ca28ea3facdfb126e2d9451f46559a3628c20a7ced305620ec40a782e10ffa19520a7c14f22a61d4439d83b10e8201d440792cf08060cac976465580ea0ec415881a9002e053c8a98ed3101e0b847f387fb0fea064c32f8655001e1f7c21d849c8e83053c8a98ed307621d045ac874f010a4d647f387fd0cbe15ca3a0ce5d029e454c769884b05620ec47b6858d0e82009c3ab8085042240b23a0ced300ea13bc27590090e82005c4d687fb09413db60a7915305620ec4407909706fe04cc19582e126b2417c2778ee58b1a402272ec14f22a60ec40128e5c829f3b4c03a82b10762203c4158f9d241a053c680823122c5053e96581650462003c0a781131dca0b8431487fb0fea4354330414f801e022401382e1205a13b43fd814e9da70ec440788371eda3b4c7cec5e503613db61d8880f106a20dc2788e17056200247728d6f004e359c02691f49dcb0084089902c9da70ec44078835106e13c470b82b1241a08d468080272596044c0b2902c80eb0ac41d8834305c201fc16f9083036201d47548231004e1f8c0b2800f1bf6203c7698ae71ebe08543198aa921be12dc380875f1dca45346414ee5a072411c0764ea985620ec44078ea89da71f8c15883b106860b8403a807f210606c416f880f08fe06a40c9819b16b2003c8a9862908b6138c33086b51fea026c0768c8304060f445878700935b0ac41d8880f05be0b844d68ae7010a3aa691890968e830ac41d8880f06824bc492282e126b201f404287411ace03b40188133042a425a72ec32b26b1385e15883b1101e20d441b8b1316b21d4408493270326100a6e1c80b26c1351e6a38a2a84db1ab41364d998bb21c6c40e4b879016201233ccb870ef2140433c4d7f8f8a0a9415388631cba40bc4484ad78e76189c56b4d618d72189434a4d558b46134440e4d419292137444085dd045643ba694c5350bfa382c2bc842b0955349e18982268283050413f4b3d967a1a4a68fc22f03dd330e362801c9833330c6948c18922316344884d1b8bfa2e325a9c02104122d4a402c84f1b310df61be880499c30d04133437d900e1b5442b437786fa1f5c1bb4ccd855e479a63ec2af067a41bc5a181c1188930fe225907f107d2d361578d4c92f72d343f544538a8211742b8853d0ccd104619c900280df2d24596852f1fca20742ad822d01fa136c4408869003e228448a897b187e01bc164841108a624fa61fc003007e3e5c2284411965a156c26d8e33082221725f1c003007a495c78f876b89fa12aa2dcc32b04cd169e01085f684cf30fc63e86bb0fc22c3413385b91ac2395466685fb0fc2160c50c8a4f0ed6281c4d7892f1bf6319402e8c590ebe142c1578be320b6431c170823d23ba2f442e189a7254e00242d34ccd98fa39540d88dfa98fb099c61f8e550d761f846b085830b722c345278a1914520abc6438a0718fa33344d7892f12763194746805d011e49ec4d34ccd84ce291435d87e10b722074670870d14924094316877f20d6349c5f94c95a41200da63ec631038245f433945b9865639542dc45a78d221a3c0e085a68b73142c1958c3f091a06c415786bb0fc217341338b0d218e416c5e88bf50d7617343f0832b055e30fc24681b1161a431c82d8bd104ce17142e187d310223f0463e8307038216e400581dd004a508a63ec2af0656099c35d87e1188a350c0e0813720dd31164d3804b0b712fd6157832b1b9633ec8378b5b03824b7c0058dc297a34e1492d85c50b9214445824ab58a5a28a251cca3914861c5451e426784ce1aec1958d4e84cf189435d8267001641a455a82670f422f425efc52d1a3d2ad635d931484cf18943f0800f04ce0ad43ef85471bf601545b68b5a84cf003c3ea8267156a02745ef4ab58c4a1aec5648d1a84cf189435d87e1156a099c3488309250d2ad63f08f830f0a2ad2133c00f06561a3431282b50d761f845f9826703852f861d7837697bf0ad406b937a97a3189435d8d3297173da48c2837a95b30af456c4b81a48a009a5b8c72122212bc60cd8026926715bc25087d90a861eac8348f74924305d416a491190a22e02310ca4b171a291a273c7cb107112368c78a4e890b238c49f8bc905aa0a9c42e83951101114e7c8861f0e5910465e482a50e5a188449f4251872e0942206c53d2485) (ReplayFast.packedGroup 6 0x48dc585935a823f212c84d811f04be1d340f28ba1109638d42dc83310532097412c905326b5079642587e310060cd4101811f8fc6097c39a81e519ce102442588010b061d346808ac50b9a1c3470a89f3148a2f7c52389dd1bf6324c4ab8afb179e242c44a8f27054a0a9c2bc857b1ee640d408f85a11385080e12f87350e9a14f45d081090fc6212c401820308122004089810f1a022b140f2874b034a37ec30484890f0e11cc240847d0f7e300494486870d1a085c09e92d302e6027604e800e8f0f3e1c3c38ddd0d2636f43ec8c611e7d1e1e3d1928923b204f485982f10d2912261e882eb161e4b843df4203856e0dec1f5837f04060bac94481710d21102642591c484bf1f8c12f42e98bfa28ea12fc409109620cc41a81151006200412f802704721f042c684811c8604bc34a82e90fbe31749294409909620cc41a81150f9a1f64400825f004e3dc411c87c10f7236542c690b50902390c0978e7525121e1c7a08ee723e1097e4258803022a009470d85ed09d2102467b85f119e20f120f2c84b0d8e1d14244825f0f9a1f4c4018833106a045411c8409004e13b42748ceb03ca33da12fc7450d8e212c33081a90f96097c40041a9835220ca12fc4890d8e1d14331884b0f96200c0f2833104bd12263a286c710961f042448c0b17b21f2c745880089131d14363884b0f821f343e98801106620d470d8115004e122411e8cea98df09a412d87b884bf3a2c12f86628d571aac3878c6f130a256c31c86dd038e47ca555c6c91555495e3dd840f0f6d49164f1871513bd490e22e86669e0f13c429e8f06853700ec4ea4099856e105414d8021045e0ddc1bc87cb102a33d492f809901d90a6e15b829b24ca096418187cb06f148c684f89d48cef187449f815f0ced2f5650383d317a9316e4f289d518b6278a8fbc62d2151111e4058446a3030acc8fb4e138aca2d4c289904a960f20dc58388349b870f0c8c04659909a0eec7098dc31ade1d0c32c4e2580fe38925e1c80b178536e636693350f9a1f4490088dd078636e2721c8331c8620d20ecc1d91ac148be315819c84bf097c11b8298995b18946564b7996f21fc2916c07f06520b8257cce1710161cec83c8b1315f204549a2520d80f2003a900c751265d34862a48d20a3f32bc416f450d817e11cc294850d1c7d47de3eb82b1056a4dcc8e64db98686497259cc419083e097414d465982260cf432c8b391b7141ce56d84ed15ad237636680ba8a2b145409c80368f9323743e44e7183761afc68a925b026e45f4944863103761afc3499209006e0a346c19073090639c43dd51f586664a6a6acc58d1ab141a682585130e05409e80c82d1204e0b5415383951f01121618781810d4218444ac88e31926192480c82d109b6112c3e384849843002462e90690a2e1e42233c58b184226644718b2d00d60c64354872323ea2f6c5db87c708cd47d60358319204e190c9bf82d502023e02784cf09103947a63f086c5066a1da642b88028aab1a743b485550f3138d63f08e348893217c2248860a3cb0ac41bf51dd8faa1f648e8c7030a261c228e5c7030e16139426150ef872e43ba8e1c56d236313b42b74fe190260fa47f043498692257282dc32b20b6334403a921b17ea46c284cc033006a0fb22f8c1b10be242644258dfb146e0adc3108d8505fe3aaa8c2c1bf2145306e3f18c1aa303343c41a443da456213421e51638bce04ba783c37b1e0e0424013407b80f6003a61bc3ab186d455686d931ea29b47e4530512f8656353c0cc914b0fc60abc89750e3a1c642e28a5c7e3055e0cac7fa8031026e071483751118c4a2ffc8f28662a1d346d40a54b3b8a8a2cea86fc8130422455286ac77b07b22102863cd17097a1c123c0d27500621e02841c5430a82003c3ec908188c6460268fc1891a3e4c6a24bc47308aa125a83fc589139941ae35b93c50b06397c9514b5f8cc619840cd8b5e9cbf150c2a0800f0326397a82fc7631395415e4e6858b1461413611f819e9f6f1ae47db50398fba415a818c7d105bd3f5e34883090f213ede31291e69f3b0acc9d241b9867206e466e84ef09ca13c47eb8f9d07763edc16f5003909a2d1a7cec1b919ba13bc2788fd7196a0ce47ce81b5031618c40b990030ea61bd481887cf0d8a1a42818c56b0d8a07c4817c4870d25400e35f829703d93f5e03e85430ae13e760dc8cdd09de13947ce4fcda51e49fa7dbc18b1f3b003c31785412271337619c8def15ea2e020dcc2b3056a003c22a82b505661f6c00787dd1f3a06e43628cdd196a1d4c14b87d1056a0acc3ed800f0fba0ce457a847322721a3c54f87a11f6d06e63628cdd0fa20ad415987db001e1f5c3ee8339169e115465a8fcd0eae08fc0dc4fcd8fba1f6c7ce41b98eae0a440f681b908e644e43478fc10f213ede20f812d0799337666e82b30fa21f7403e862d001e115423991390de61a3a7cec4e5227133767ce91e919b93e763ee85430a8248049684cdd855e33726f1c77f0c5a008c01287370f76137c6f14f6d9022036c2e44de38e02378c38287cb1d463b4a233c10108cd3d563f281bb0d7e3b4a7a9ca330ba22902795c4751bb93b4e3168f2a9bc718b44098de29af7106420e8d7b27d9397652286ab13b938ae403924f1bf1387e117829a99331b248e04c3982f6000481382cd01fa38aa49bc3272006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a257c52d0b0a21dc78942878fc60d4a074c0e91ef21cf415b85fb01c22044421928107a212bc5538115050d12be0708811056e3f8401b8d7307d604541c086f91eda42c49aa40e99ef203840748d3921be04542e184bf0b6d03a64088f7901c22cec5dd873f0e764554074800f0a7a044c2a3894681d3455440a9253097e172c08480e9004e12bc0074a9b8a5a161458b4a918b0a14b465e8f129513163c8f14921907219a41c18920950700dc3c48bf280fb044c68085e500fa08c4754454f8f8620742a7864493a71ab4548484b8f9a1f6c183816f1fe91e4612e926a8eaf020c17d47519026366a34bc659247d1a2640785b507662b0c72545b5906e17bc6b745a99de2215a244c08f2001104e3f090f686972eac1664341844e0e5c6c042bb82762a6a15ac53f240a15ac2b692b908be1a5a0eec0831f15068e2c68cda81d731fc283801522bd037e025858d153902c676e864c813f1f6c66b8f4081134a243494057902a4b22025c12f0096014e1a58cca809704bc3f080531a46013c02581b1148a293c66289af1492184c514852d21f62262029c12f009e47a402b834700a6151c004804b025e1b0c02781bb05764a640f6901d0346122c5e84057868e04bc02b840501121f6c68a408980a604bc36182bb167d015e5ab812e80a7014c0978f410d861f842398a8880a704bc7a086c30fc2003c8c381b50d221e4410c8031013e254a025c12f0d861f8467084890682012c7a08053116e3cc42438473234e003a029c04b00a604bc361834100ae170c93b80b10a8a4e142e54053825e338436187e11096014c01180890161015e025812f19c21b0c3f092cf0162014c097804b259e02c42a28f41009e015c2da918b227102c67ce8a83001d015e09786c3068215149c285c080a712d4425404b825e014c00482b500ae40b4025927a80af013c0978ce10fc21b0c633885707fa49fa029c341025e1f843618c6719c2013c012819500a60ad48198af510ad014e01080250112104c42b404f8162013c562805300ae1d5c1e080df032a0d0481982e7056a49da06fc0b1025e1b0402980170162013c56280570eae0f0406f85a9023e04bc3f081b1101a0abc3ef8f4124362fd48e792cf0d12487c2e54057809e17a42f58ac5023e02c409787e10362203435a86250ea219840c892530fbe274c9298057086203ac7984057a4a6077400780570b95274e45b8f3108623b0a3abc757023e02c4525812f23920f4419a8d1510132a94761475793a616a6029804f0bd22b145fb884d166208ec198850f883e105c096903a81bf1f742a28547268e4b2a027c04f00a702c476b812e809f02c42d4880d025e013c3ab80df00163e7402944898fc22caa029c547001600240d8832b0912311402986c317a112265ad8aff26a22eba06fc4890b52013c2a380b1025e06c4406850f0b922c242e0805700a6037c4044a9d866a3f42404c7e10d822a7c3068cfb226238aa287c5a9016206c43ab804f0016047c097880d101243fc262850f26ee1b0c4bec1bb0d252026272912c8eaf013c058812f0fc220343ab4489809e02c409787e1101a12243abc625136d12264068833106e090402785471a1616a408f80b1025e1f840d88ee322d61d5c96c8b0909de13ac24445a9809e151c058812f101a2fdc42688371a162cc456d84ef09d62c245ab8489959a1832027c0b1025e1b04027884d1635013e058812f1e82013c3f081b1101a122435a85a916b24d247fb88390cc61f7c9468cfc8b5302c409784890d6a3d0402787e112fa16a4058804f091204bc4be86b50fc23d044069363153a202406d8a9b12a52a76027811f016204bc7a0848912fa1ad46e58c2092fb1ad47a087e1101a494c584897d0b81122608f80b1025e3d0402781b1101a2a745858d0f1072041c2e185c90a8a372c0078dd109124dda585c0b10362047c54e812f1e82013c9bb811f016204bc36181b126921f8440687df153e494c8c381b50f22018a54ec04f023e02c409787e103622034587808926922a745418b0a961f008c6878ae29617003c2a28da2953f00c46e585c6953b2034058905b025d013e08f80b1025e1f840d8880d009e20e45fb8a9d1096008c25a8cfd0112003c7ce8a9f15070d045414a9f823e02c409787e1153a212c406804f107206c45fb905b19f92a760588a9c809f047c058812f0fc22034272884b0d861ad43ab8d0f048220dc3fd804f109a274e08f80b103624dda425c84b1bfe3cfc0ee484b8a261e4487f80311e822a7a32dc111047a0b741e240b181623b948028e768163179417e8a191492212c2c6880d0bca0bf432d853f0ad605dc95c80e101ce38340a680b10fc60cdc4038491018d02c632d880d0bca14fc2b592b901c22c2c4e9876301624a8452240b182ee196c2f2880d0a7e15ac95c8e0d01621f8c40386d913b9274e3b189f50d562eb44e94b0b88ca2d649134a8186fe098c10a49b984be34043a8907c9097047c52547c1a31e43923dfcd2300751e1e5408a2485171f743ec828a8e4f1c9c1cc8f8c8d0f1a1c4df89b913751a1e34383150622275a343c9ed0636274a244c1b500c510265228a490e1e292a12fc80f2445047e369811e842f2e0c20f4203947614bc51641e593b614bc4ec411f9096047c3e588030656047c425880f1a19047e425811f20f6) (q (ReplayFast.packedGroup 6 0x1fa26accd0b105a3f2496b4ce3949e20b468592d7248a35646714d7b945e1c545154d59862e3f247494d0d855e46a2201c5350805342e416830d25ae34344f48d0b14493436416830d25ae49146868d0b14353436922882d061a4b5c38a8a1f1a170c7477e8e92905b20b49228d0b06364c0c4168d0b248a0c84749913325ad338e67189f4905b27a44e883211d260c544ff92d706362894428882c9a17272c38a89c69a0f1af429287b699fb33f4098876899fb4fec098800a99e31f3471d4ceb90162d3a670d17d0605336e3f48b4b16c1335e7698cef1d45332e3019122993f01ac3e04c898d821f8464f8c88997b01241848fd90cc50c26316830899731d7c6c24c9386560abc3f081c106062bfc646c1371a5931ee6e493da98cf16346444c61868e39520cec1630339229e40482fe8157157c45380aa96d718145b54c498c4e1b345d24c0388c64df42948ba50cd200949174c01a3fe300a5fbcccd21a6353c2dac62927b510362da840d20f10df619a837c97eb0cac0d143498b260d225f1c591100d2f860bd855317912f664ba912897a3179497f450583761f94404830a84971414125888c976b3e74172402b8a5e16842cf8be301a600ac2554bafa442064c06e4bab8bb62e0e034892c96ef070404e4b759e2626645a485d9191a2a425afd0fd1b3222044bb8fc510812d5e6b58e4d11050e4e391839303063d5c5574b4d87ae341a59fc76f16570f544204b1b86262c3e5438b4b15452c2e35c80e521d501be596806f1fc52b1618b86ad1d0219249718e65045a418a553c2a700ca0b422a9c7c30f8e154a224c9090c8e19140bd8448954b11542b54a9f8c5e18c49734a9d9ef22d7a546c7d50fa6115c89c4a11833611846a640d7813a035c9cf4a05865a4e124dbc1c1128f03743ef48fb9d122dda34bc11f0d2d1fde76192a48aab18442aa44038c32100a3dac30f1fb90dc635283708f233e7496f4781862243ba15fc0e3057d1a7634e93648a8b0acc2a24543855e48b221ec43d05f90dd61588be081df0dd45dd40ed856e3f8206ec54101d9003e06e800e81af035c00740e381c6003a039c073001d01de03b800e80a3014400740ed8a86003a026c04d001d015602a800e807300e4007400b801603b2004c00901dd1da600480ec8e8331ec4cc473f93b617444ec46f995161fac35389e48c431cec0248a430e6629ac68d8a608b5b005454645a980921ccc2a3cdfb0c4101e62a3807887ff20fca0693808207043408190de80f31cec024873300f2298452193131b0901e603c89f30fc60124399870d0c4e45bc36683ff148e16a484f89e5139a28fc2d6806b062a174485c90e3135e160c49788e5132215841988445144219940ba90ee8b5301242d445ad8a5614bc3a88a048b531d9c80743ffa2de1f8c03c873d0e661c345188a2d07fe27643b388130d4a3fcc50a8331218240745b34547a2de1b342c68463002e3dd46ac4545832605ca143cda71b8a003a03cc2af0fc61cec39f8f790e7a1ccc19591a121120a1c57a8d4d05c201e4897428786561da2074c41f0f221062024c73f1ef203a402982870a8a04bc8b1853f123e0214024865f0ada1f443fb82e28a8b0a1c02988110c4e1f8435a8cb90a8a0cf46a786f88a8b014c14386b50e761ccc1e6c85726290a1e02988110c4e0abc1438cd10fca151c2a2800f032607040b986f523710a1e39d8a4f003a014c31383cd055e1ccc074873f1ef21cf438682870b5226645a485ad0c17312450345ad8e663de407480530c4e0a1c386873b0e7a1cfc00e82af079a16a44cc8b49103e0e0c4298325236a4d041e884188b531fb43f4830d128e1abc8f386a313c1012640886270a7e01246d3860a850f0a1c3da43cd94e2118c828428788c6247a029c627050e014c29f873f01d20124184c8110fca26dc44e800e80a70c24526873b050e03a43868053140e27cc52790fb138a28a48ac838d00d626bc5ba88e5061a0c546ec915713ba05d486c84871e75014e18482870e761ccc0748053267a16a4748405386120a1c39d87330e7a1cfc83681c70cd6189c02988fb002a1f941999173176a2a0c2d69274861327cc39d8a4f01d2281c386873b0fce0a1c39f873d0c4e00ec8368309278a3e7c18987e503761d045da8a8311f616b2184c7e714e20a1c3f3873b00761cf439f906d0e1a1ccc4298f790c4e3e7c186830902920f32184c7e5172606ec00a83090f010f3631387e501ca06ec96091f515050a1e39d873301d2204439f8f790e7a1c341438a1114961f9c38683cd278a2a744f987e7278a29fc4cc8b491fe2293a54ec9c913ee0c648b443cd948e2a7435187e710a64ce459383d1079a0d149ad43cd8e1a05241e6841904de0e0c7c64a9d8d461f9c429870d26264ccc9a6899f130e1e6c8db884104de0d141e883cc94231f9c4299205149628449998a61171a3a942fd83d1153e4f42508ca0713e614fc8ac89af16f6291c7658a7e850f1ccc07488110e7e189c5088a69025e14fc02487e3050e26dc0074a11942203a43da4a118e761ccc07488110e7e3de49028a9d10a6284452f933d0ece3164511883f108217ec1e88a9f982a0cb40818d7a953b14fc654460b8c16003a4a3c30d128e33344f24947863a0c845108b4d139921de6a7920d05c1012629f88110982117402446f991f6) (ReplayFast.packedGroup 6 0xcf405287e11de20abc5a3801718862fbc2fd8c9318fa32bc622928f07fa4b3c57f847505be445490f848b0b85029609780a482370cf4801884d0d2d01e61fc837100a60ffc03c812f0d9a0abc19e91110336046c65d8acd09d61d621b8c37107f301e462140a59bf6419a03cc05300f20dc402980a500f3189c366833d1a9e0fe403c86630cc2066c230845723022bd4721802687f31b34157833d2222066c8ab811b19762b34240937d0f1238fa08dc6cd067a353c230845715ea2e2c01340a580a61b3405287e11de20cc49ad881316ce36e480e873d2181029636680791b72204c9ad4053a2de21cc34383ff0d9a014c75580a503620fe408d89fb13e233044fc43f9948629ac6608a668237046c6c28a3e8237046c50b8cc1143d046e08d83f9145e330451343f9872e0fe44d7841f1b0a270a20fc92f16ba3094312870687f30e5ca128fe514790296755841e80a721cc1ff86cd0c4e029409781b100a632f465d925318ba11f464440a590e602945038d0b213e408c4f840a587fe189c3f1916f10e61b343a882b7102615246dc8e590e1a16a47bc844508ae003c01c805501da2a0c08c83eb07020dec37a8383021a38fc09e84690bf62f7c34380a507f227fc4dd89f10b0e174471a43f997be20fc2fa892a814b28c450a8a3513b2270413d881f135e26d449d88750af2160405283f8925724ac40f89af12762d744e685810eda0252495c9d10b0e24ac6fa4db98c4e36e4331487387fe21ca669c62700924c1c49942db8c4e0b6c9068f790cc5237623084a08a1b334c38043ff8d9a0ffc28688dd101e310c73bc6271c1e1cec6dcc98b0cc241a43844c439d56403a46ec3ff26b514361b883ff8d9a01d41ff91d3009d0ffe03a86cd0a1a1f3431290031bf60ffa286c6cd240223741e18c430d9a480446e80231b72005c0c98e770a1a1f8c157832b229646f47fa4e778d9a48040c988dd07862e2e90687b495d3189c4058e0f0e762d44330904b08c2115c01a9045176524ce097881124a62ba2298c813056e24cc2508e0d0a4a2e2c07685309ce711a424e4e6790262eec3ef4e4ba29231125c2c33d07ce2e148de8e4a970b0abc3f1833d060e3fd48a481630b1a310c1fe8b849c9734b43c842e381060b8a721d20d2731390603b856c96ef1f8c4098751056e371406e8211176647745bb405186560abc6498050980304cc3b44bb38e061c2428984c296ef2ecc4edc5b706f1107ea058a06880347fc60084010392215a200cc011daa215c19e8347002e276a0a5c84d067a0eec20b841f025a10040a54acd86621f848ec8acd08e64a3c76181c306060c145bb80369c7711a42c04e359dda506449c4e2b8c4a3d9270ad3db05c1381e3ed86310c5e4f6c9534dff867a39526e8c62f0c624f6a5f1cb67203a16ea1a1c33717c5079e2348d5e83bb256459681e70c9103261a185910192077266ac8110fc60adc879853f10221f8c3a8889d22aa4d7407685c91efa00dc9a88cd49b931ad47204dbd8efe1c0a6d3c763212929de1ce8a771ead368e3ee856a981b1b146064cb38d4e263465940e9877603a416f4c0387aa39ca5e6cccb111a3f1479144539c1a2e2a171c2e303363cdc2b782e108ba3e72171c2e308a60b9a540c07100022f324edc4630d9a1634250849d0a12300a3facc3b235a1eea3dac2af0fe9114e3ed84531f391d2668083c10e9116d631585b48e9317bc6808b5903361d2417287db24863e723a4cd01033617bc5ac85690cce44642da473f902a0e02352c6310fbd0dc601d81b1140d079633286690fa618ac31487550e920ea40078a8082370e5c08d81e51aad046e3cb839707de28bc51e89e30e7e3f9418787b504f61a944d889b5130e21d486b811b256e3ac43ce8b3f1e5a1c9455641e5936225cc4d487110c320dc46eb89db03ca12942538b3f112a332c15382a515311cfe39f85d1147e0dc451e4d9994d63f1c5334d7b8bae22121b8c71106e109ae13591d49acb1c7c870405195d2269c81c805124de424a6acc5d11195342e84f89ec99c718b415b87511026409406e909104221a142db8037258e254a2ffc7e31221024e29a85ff012615ea037c5d100dd323e19f81dc96870f5c7034a3986523dda4bec077018920b638e8d371dc23d1459447958bae35923a0c6bf12f9120e0d888150a7e305a12ec1bb2412202435e8d1524b604dc01b928904ba360c73384830f751c563dc8d950f29122609785b90362012c9ad4405a5ae0c344168d0b19c60abc24487e519ea4a242028b4303860c0c01b81c123de18bc7954405a5ae12244168d0b19c60abc3f28cf525121c349478d071a16338c24487e5251e4b5c41682af19ea4a2438684050d7a466a244ca4f1b4e3564749921319ce338c1608d0b07de1fa44cc899f132e2cb44b78969179e12246bd852d153636046cc881b1f464e3c38a84db14a62944980920f191e3b82244ca4f1b4e356474992130fd2265c5e7830d105a342c6718741055e1d5c7bb8383076e368c88a853f060e122451c4da7861a20b46858a4f19c6356474992130e820abc2c28d7b0eae3ddc1db9115261a0c0a3a0c2af0f9e1d047bb808307062bd46d185832385368e3f4899916924abc410474199ce35ec2c2852d1e221d044cc881b1b332d2465247158e2a1cac5ab8a5a9b03181c88147418e82))) (q (ReplayFast.packedGroup 6 0x3aec523411991c60a8c1c682d311e22d248ac822106be00f40658e230242010402f882101fe1c340fd805d19ca0c3440c8119062e0c6449f89dd00e2183c44d88a901aa165c24686cb02b6198c330818d08ba3b0c9cf91ef138904660e48119146505866e98322823307ec5a491590e1a017c0e4871d11ea2992020c05f11c60a8c1c682d31692208407f91590e1a07ec67281c911e2154402081190e3a0884711835f0242167406a88ad113e01c418c831514ca28cc52089e70c4e00745d241198082154429580ff0b9a137402e8869114201c418c8e391465017e47182a3071a0b4c5a4882101fe456426e81fb19ca07244788c8100be1544020816100e20c6418a8a5713ce3d1c7aa8a5f02320d7471e87791b0a3b7a08cc869115e28cc29585cd0196167406a8a41023220442e28f7d0c1905865a4838d1042456426e88f10546226c45088a910d20884711835f07b6167406a405f91c60a8c1c682d31692208407f915909ba33940e4893f02c20c6402f8a571f223faa0b0c2a3127e2d248ac8c810dba238c1c682d3104203fc26e81fb19ca03dc0e488f103be295c83283170442388c4ee8f5506be294401e861d0c36219443388af1142234c0b085a99fca01c20efcb49071a208407f915909ba23c41518f47179221a444488af1142234c54081ff0ba2077a0fdc0f71495056e3ec87cf0fba03740c681fb25c903de0e488f111c62d241c6881905460b041a7879722b220846ab8b1f0e1a137438f85a90a9603dc2eb815b19ca0b4c43488891142234c5408319062a4a7452b86df13cd056e07b88f116920e346ab8b1f1042456426e85d71112234c31f859d117a0a8c49f8dd302b503de1609177116e21145a491590e3e0e344108b1f1aae23c407b48cd8c4e135245bc34f058220645a481c90f2e4564386871f0b524a7452b933d0dbf189c2df45a9969207244688a33173623344548b610b520e34410915911e2238c1518dd3116e1b7c16948d18b522d248ac871f163e0e346ab882111e221146e980f7916e03dc9a7863f02ae3f7c46848b79692456438f838d1042137458f8d5711e20a8c4348889053622bc45e88d3127e061c31f804702ae4f520efcb4916c20e34410915911e20a8c2a88065127e035409081de908b2d241c6882122b2137458f8d5711e2238c1518ce505a60c6407f8869111222bc45088d315021b7e2a88065127e077c0b0c3d907b6058495441df9f1e2ee40ef81608b532d241c681c91042456426e8b1f1aae23c447182a30b2e3f942eb8f5310d2222444288a111a6374c15d8ce505a60c6454042bb96920e3441085d722b2137447882a3057616a210ec21d1f1d18fe1c682a306ba4d3c127821c8b530a6c49f4429931a297a167c6cb1da10aee2ce853b02ae4d3a14dc22b2506056a12dc8b7057507ee0fb816b19920d6a0efc02901a907260e4924b213d07264718b49071a0a8c16081fb025e1f840ef8a2904b6291431291590e1a13540ba82d303922b4212dc1df1692410c52588511692410c525863903f604bc1c6825b0c5a329212dc1fb025e2d24821825b0c721f841c6834f22b23294386877f1022335c68b425b8d76292a0efc1df143107ee5a48819091a329a0efc8f116920a8c55083d3183a1c347c78bb903ee0b3c0fd8639190216a40ef825b145a04bc3088429144d096e0fd88e3133a0b041a7829b16923adc151853f183a173416788e3071a1b543f1858d100e15b41868d4a83bf0f4c1f788190fc21aec316877f1da639d469590c7004a378c12d829903be395424645a996920e342a58fe5146e04bc408862d1b7907ee5a48c1d15420b3c3cb88f107a62ee407b84dd1f1e0a8c711838d111225e4440872d03f61b7c3708c4b11310b3e5a48c1d11e20f4c5dc80f7154213747c782a31c46238c1c682cf007a22244428881117a234c44f88a914962a8c2d48ce5062201c46ac855101aa00a40b0893e8b53055c0c38c1d01ee0b041a781c727fe509410e80290ede03542cd8844859f0b3c169830f02ae292c4448aa30b510df63f1859106f910a62ce893e82b718fc0ad4427884e10a24bfc5d712f524ee22a91350add24ae199901c92130e1c4bd401d8d7e0072439c2af264921363f48b210f3d1d663308e010eb120b635b801c8ea32ebc3a4914e8e0f20ec83b86f5810a2d62206c80b08191a5e30b8659855222522d4c8bd030d016640980591065161e4348885115e218c2128fba8b03494c08a81111eda13049cf441f8fca070ca0a830487ff01dc2b743f9801a18d45d943cd901a179441c43718e3620b2174c23d0222009a101cec322c1052e0c68197004e417417940e9814a03a436083cc81d301e409782e9149620fc62a87631cfa1d9c101870713c228ec528871f029603a2174c12f05d23bda1a4c72912fe1c5a174c079025e3c8417485fd12c6290a074c9630e3e1c1c40e40a580f20294360812f01d24bca0a5cf091352242c2d0871f103a26bc497883f108617d43b68121152e24740a584cd089612aa0a5cd1d0ac200f448440e9867a0eec42686590d2e0d240a580e90fae370c58340e9877603a416f90e9023700c493540a58fc601e419e88070b2602941578b8520de392c5ad40a5814a01e4316833d100e164c08d875f0d1e11f42408acc823720fc3168dfb10220142052c0790236) (q (ReplayFast.packedGroup 6 0x15c2125c24b11012ee60958414938717ec2e18dfa8d870cd436193848a130ae44e1449d88c61274250850921963dd48e04bb7967a12aa4bcc91b11011cc644489790e6102f62318ed519521b347ba8573210602f2410c6d10bde2d64410414f829e03725dac62923de212a2d3c0250b4d233602488cc8d4b0acc3524ba9855e28e25c5c62d0e150b8e04182e324d20372385c7890e150dce1b99142970b15cc2b78d01223203725bcc083067e480c8d94b5d8c5e44e25adc5ed0e96117c71042cf8fba0b3a5a3cba11076340414a850e967b247454b456588ca1592590c75f147d02f605e8016961311a47c14b078d9636b2578caf11cad2bfe29e857095d31f6491980dc959b06643688ed095831b247684aa38b1e15ca4efc7e713be36ec5bc4a278c6a1c224b9c4ef0cbe395a0e5c6a30396259e3b38ffb107d072e35187671546315c0e5897312de26c44c1881d1e921e620e5c6a3144e2c9c093889111862a5c3b38dd71dea2b044d789b112ce2dec4c38c2d0fd61e6c0ae81cb03592b0640f881d0202087c267886095471a8c5138767124a20fc44681271dc1289e30c87671b3e2d8c1278a272805135631284d495031d7c74c8eaa948718a4315896a94831d7c7598a3f8fca498a422c035065a4a3c5de45aba10638e22c0c199064e211484745658e8e19a207bc18b01ed09062c080570a7e205460384c10c662c2490282090aca09047c9458180ae00340738031102a0adc1f5867a85b31f443ed84731bb90afe9098ca08277320440e405781ce015c40a82f317760fac7b4405780ae2eec29f8815027604e42d585811611015e29f8815177600cc02b813b0b562c24262802301ce1cfc15f816b257235cc09c85710ad628fc16c8300947f163c8b34581902a039c1bd8f69097234e42c08026947b08449334a3b8e3a1c6c4404a27a84e260a50bc7d10f9e429c9828083236247824ffc2dd05b207d24fccd51145926ce3668e4691bf27844ef896313c90d2675d85fd0ba236144218d370bea332c4358923069231e47768e35187e24e21a4c6110bfa1744337846b069212ac784859f0e56237c4d9897693e31dfc68b41fb82d205940fd83f893870c1c64683029377424c97349b5874a43e2495c6a714b923d67ce896b05c123b612c8e1e91d73cbc52248bb8b0a22ea468cf130fd622f64ec86af146122ee7d1920e83933e743ee858f039122de7ce87dd0393020c0e448779f3a21da44fc7e519ea219e944926c90cb0ce42a886cb03322bd4422c7471ae920b656082111f9d208676881971a0120163ec87e18c5618a41ff4779855e06ec93f832724f645f454f82e08dc3084410480e301b212dc01346df912a2ea2358c3bb10690bfe15b82fe8d331c7c52246818bb2381231fc3ab1009186e3a4857108ca11747b88bb48b531aa43878f668b3b420c53a4431852e10c22a8c6d103320b7c3ed8be91f3912363628475167910c61a2917888530eac3e587d11b563c1c41a438b801e009a1afc30312560c2a1adc3270da22fda191c19904390c560dd92091f990c3e4048b0a85a71b4466642cfa2b6062c06e42bb852206cc9d3429b9d8611546d14221856e487210ec2af07764c92109c7330c46080e316877f0e06345c38287cb09c212f473a41ff9c1e2ba4358821283f7138c38441df8fca1a420e4c4550add061e316928b0d3105865b1827c82b7000418b8f1a82430abc84e41199f3a337207bc339112d03563138049105a2e9202fc7e10b72215c96c4047840610e43d084310d010106283904a803b11142b94001a13e04645a4838d003a208447181c700020e2c014c313143100065a49159071a208426e8041045623c41518869053622bc000401d81ee01040ba81c916920e3441081fb0052175c6e989dd052e28dc00e8ea680532d248ac838d10421374020822b11e20a8c43488af213e071c14d8001927e017c014800102ae0d6c1af83db01a900a60208b4922b208ac1c6882109ba22244698885117621a445788f10546061c61e81ff008e03540148121043903de02080f70392238c5a4838d0546056c53489cd1ba64564410805f06323eac6b1822b09ba3b7a0add09f038e056c02f8a3682b7072408c909f16920e348ac870d008205d4596801d02b619a422281df059e28a20adc59702322d241c6915900822cb40b08a450c86056c0efcbb71389056e0ad89c082c3152c08c8597138a056e5a49159071a208426e80410456238c15183191ac63b7a08cc1c91499017e0208b4922b208ac1c6882109ba0aec6bd404191c60a8c1c682d319ca03dc4788b4922b2208426e80ff00be18e4020811910d2419445788a102b60c6449f86e106b60d7c090803d0b5203520adc2a30392010407b8b49071a20848ac84dd11c60b4c02f863901fe046483284290e1a05840ad89cf00d614cc5194161839203dc5a4838d1042456426e88e305460b4c02f863901fe0464832870d03f6339418683d3061e3b844f3825d14bd056e0508b49071a20848ac84dd11c60a8c16980ff02322184475816119c9046647182a3071a0b4c5a4882101fe456467288f10442388c1af8121007a04642e88dd901aa22b4476815b07a605820adc8e305460e341698b49104203fc478915904420d7c01e8e23024204642e880d511561c740fd8ce5062e27745248f551bee) (ReplayFast.packedGroup 6 0x9c06381b30206291c36284a10a3a149c27584df1496424438f86a9140e0ccc00081f313063a0a081c59d148a00543f38611025a45d429084b3198613cc6e08a370e1a145c29a8aef020504b6308866b001a00543f384791e66370436b8cc3231a4df45258a3721221c7c29a8103a1f63dfc68840c781ba15aa05bc0410b061f9c53889dd0116167452282e313e636fc22f80270102031c0968015016e0ccc06240b7994e04fc0a480b7020628649b48313161e292c5039179000209bc5c8412d810202c2075c33323de0c1a063c7e71b7e29c4020845f004e02042c189dd011606cc058c0dd0ad901062c187e714e22774045859d1b7e005417189f30b0a031c52780410fa61f543eb856d0ad6115403b81890162081c0d98ae08163086c52289dd0fce32040d98d1f00af330c0758a36808327740638a4f004a086c2c187e714e2022c2ce8a451b7e005417189f30b0a015c51b853500822924640861301d604b40a68a4b1cda1aa4222889320c20b1416180b0829b005414990ae825b16746408a49004a291400a812d052616745228a470d3e29249b8896513321fac1869179034e3abc88e412d948e1a7c3098a4b1cda1114449906105863142075ca490c26277434d86d70d8a292c5238add26e225944c18999193a4caca0191fd08d2091c13e8c19220a2352020c0c70b061f9c538808b0b3a303c02b80250fce36fc00a8a710b0603ac25e8f330082127a075c0c70b061f9c538808b0b3a36fc00a812d01ba03ac0f5412d8b061f9c538808b154a160c3f38dbf002a29c404580c7025a07ac03b814c83d7008401281890c6a4fac4c78d71047639b46348da10d1a07ba0a6c5830fce29c4045856c825b167400a917508aa3904075c0210c6a081c9f5870b1ae24bca02bc02501161f9c6df801514e2160c29f8cc301d6015c6fc8d9c80af160c3f38a711b7e022c0128cc301d6031c29f859d05c62c64260812d25e60a4c39c8ecd00ee06247a78fbf1d4e015c1e3412d8a7e0c22075c53f01d62c642628c7f08723cca075c01522ea37e407585c0818f160c3f38a71011636fc00a80c70a7e330c406900902ee115403b812d01d62c646fc85c0825b20340108025155218d41038e8f10662f4469889f10f56428a063ca37018e2864096880f0263408c503412d8fce0b8c4f980c714320c4c2c18a71011616745228dbf026204b45244131804200942238aa9070608cc91283f921f6037459b856d08aa01da096c7e705c627cc1898a370a6a29c401080250b06184c0968a4b150e41844cc8445127e15ac87d87d90f9e0374912820518e104b6012874d107237ec9128900818f28dc045802122560ef4525844719822922045c7e71b7e0ccc2e687e71b7e005417189f314e2160c17d808b240a34040138a37149e117c274853509421a6c36886d70d8a29145258a470c22266c38f881d233226bc162932c8117031c2c187e714e236fc17d808b025a291c0988cc3146e346c5254131802a25f48c2412d85220054606408b818e1f9c6df80150b061b5c0968ce5011504b606387e71b7e1b5c9b58a45002a238411f823102ea10c40d382910b0629c417d8a470d3e04b452785a7026211542b482ba8263291c52280151e6645d42348479172e25944ac8af715723202096cceb109e31bc38a40c78b061f9c5388dbf05f6005417189f314320c4c7c5805d0ac615a445b81eb018e0534096813103ea1b5c4708f33032e08c40c4823d148a0ddc1ff90fb140e11cc1c28a470d3e2b4a0fac033004a292c73685290d361b4436284990fd6291452384691dd6267a0f5c7e71b7e00542c18a7105f63e2c2b488b7004a017417189f314320c4c2e683cd11c2292c736869b0da21b1466187eb148a291c51b8cfd0b4e26644cf86110a6a25a449f81eb054243ec11c890319ad07ae0fa81eb0d8a069c5ca8a4691c31b5c14981f4879b023c3f382e313e60c4c6df8a7102ea065c118823f047a29145478a4f079a33f447082d10542335c87d48e1879a28dc29a88e111c62f3c4cc8a8714961b5c7998dfb1c752a3e18983972526307245bc7e705c627cc50c83130b9a29c42c18d01004e293c274839718ea25ea17dc081021e3622171c7e71b7e29c42c182e313ba005419f8097191e2de2171c7e714e236fc0418583116e071c7a88a3905f6332417189a7070605d43ea853f148a1ab45d985730b9a14f40a781fb149e32045248a8f10452ece3f38a711b7e071c664853f0b063d441718a450d5a15043ea87d901060bec5738175116e28e41c1844508be3dc452780b10e1a2ecc6404d17802a0cfc647ce25191d342e44488da99cb11d4292849e965f1ab40c08b2e826304a409880c699af203c1bf4cc98b06429c7a882e3116e020c7bb82fb134e15bc08a818f08be009a15dc333018a3e2c15d91ee99530054199897d006e06dc65e802708be1284274856a8b5b026c2d6497d802a0ccc654802722ea115465e81b323de25f265ec1f1046e07ca654c45f0a421282653c3331b1132361cc91271b1d20b631a882c97eb1f8c5fa4c7d90ae319a63cc76d152d30f615b8075101e1f8c3168ce3128e1d0c0e0821122352ed6927849c927b18ac3128bb4887b262c49e42fd85fa36a427883df0879301e1588fae97ef044c1e182e097df224446181ac97d32cc40684bbda2ce)))) (q (q (ReplayFast.packedGroup 6 0x3cc51b808116b214cc68d8a46803b1f9c5388007148a118c02b8a4b0082071c94f82e313e60c5c6df8583149e056c3f58a0713322d24471801d00e217342b18cab2546292406a854680e3020402e84631d8a29d403b87d90f9e1f5429f80710e1a199c0ba898b05aa0e0c63840719542207c50c8383065e0f7c0b68220803b1fac4cc8b490ae615bc2e687d90faa14fc06e8ca119561c3452481fb0ccd001e02b8a4b0082071c94f87e705c627cc18b8a710b06060403880070116293c38f899b016e19342e6805d0039022e02081c705c64d6c3f382e313e6010418b863911d626640038a710b0602dc02e8177146e3bcc30780571496071c03891f30fce29c42c18177146e37ec6c292810ebe03745a989ac800f015c5258041038e0b8c31c87e714e227cc18b807103024a7c2c285830f8a1f1c87d86470c921c3438f8721088a293c0039009084a28dc4758999121a37ec58192ee80e32da452540578fce0b8c4f980411b7e1614538858300ae108422a854100e20314522856f00ba022a003c7c5054a0a9c32480072289022e0c086ad062e23ac05b89990f8a0a9415389591f2a192442e84db1cc101c63f38a7100ae150422a85831b621c3402082e313e61d546b88a4525ea292202bc79700821f9c17189f31b7e02842c28a710b06015c0458c11149e04fc08187551ae229140388a4882073044278853d0e1a173418b80210102179c0848a370a6a040c503838d104626bc4728899059a2bac3078175148a118c7f64103838e2eec0a68a450eb6437c081414d88c61b242b787d90faa19944c5837e827f1f9c538805701163044527853d0e1a173417189f300820c5c6df8583054243ec09f8ca108c61b243aa86a7151204246d88a470faa03740e08d090b6e0dea045c0570b9a1f9c17189f300820c5c6df8a710b06022c15087c521f6031452286ad030204fc2f7812d01ba0ffc4758445218504fe02087e705c627cc52281810d5a1e5c18b8dbf0142293c4bd8ca111d60e7c1ce83970e52267c444886110e2236c43d8ebe825b17b468085e5101e48943288ad8818b118c4028cb68117015c3cb80410fce0b8c4f98dbf014216145388583018a022c524812d149e01c4522846317e232da038c61304da255c4b08895166a14e4038412d862e179451b8535025a15bc3ec8cb7148a184c44a89971e5d04b62228463148a1ab40c086130dbd022e02b80410fce0b8c4f98dbf14e2160c0968d010bca33ac0458a371432037429a83ff088a118c52286ad030204fc30786de827f28dc7098130825b015c02087e705c627cc6df858514e2160c527812d01ba040c52284630fc23262081c0390f2e0c5c050810300e30604356831705a20b3407e839d072e01c444d88a11f22236443f886900221ca40e888c70c8d04b618b8635196e29140c08103059a2bac1c18a0721be2adc84881090b663002081c8e313323cba062c7e705c627cc0208dbf14e201740408077018a02dc522408b8bda34042f2880b040e0fe202bc7e71b7e29c402b808b00ed03163159194816f0c5c597408b8fce0b8c4f98041062e071c6df8a710b060a6c0458a470d4e1fac4cc8959020602dc3ec862b0189040e3e78a75018b15ac6488a44816f1f9c2c18a7105361f9c17189f300820c5c6df81c70116291c35387eb133e25a453880810076281c05b83d1280e069c6168a491ae237949408cb70ebe15d45cc8a44816f3b844208a490ebe3792045c7e50382501c90485b726b5015e3f382e313e6010418b81c71b7e29c42c18573020611142318a450d5a060402b86110c26291c524877f0d7a23ac4cc89590c9a1c34101829b0fca227c73a847b0fe9015e02087e705c627cc18b8a710b0615cc2318a45088a06043568649158e267c79740418b061f9c5388dbf13ba022c05b805708be0104013859d148a2924222808101660b8c4f98a190626031c22a86130189040e3ec856c818b1b5c2ce8a45002a0ccc14d80c51ce247bc52381b30d3e07c43f581752185031e8308a4a80af160c3f38a7113ba022c2ce8a45016e29240208dbf002a0b8c4f985730102009c0818a4b00ae28641898a8713322d24a128a4f2012330451b40578b061f9c53889dd011616745228dbf002a01042b98081004e040c52586a91b4602dc52482e313e616140638a4f19024dc4549896500ae0054799917508d24a3c64e90eb148d040e36b85270941031e3f38a7113ba022c2c190090ad61f543f38a71169e310c05bc5830fce29c44ee808b1b7e005405b8a4f018e040c804856b1eea1b5c2a341038b061f9c53889dd0116167452280c7148e184405b8a4f1016010417189f31b7e111422f8027010215b429580dd0166286418981b302061b5c5258a8723f626645038959244a311c90340b3868a02ca081c7e71b7e02dc5278a710082117c01380810b062774045859d148a031c405801505c627cc50c831302061cd441c810d194d040e2228a470c221a7c5258da1150e00d44cc829d12b24e5c0f740c78fce29c405b8a4f0082160c4ee808b05c636fc362862d018e117c013808109f215b43e780dd036a1a443af900e818f18b4362880b002a15cc2b584a1010203740138447155206d426f909110662d441e2840f03dd02de02085830fce29c44ee808b0b3a29146df801505c627cc05b85730102) (q (ReplayFast.packedGroup 6 0x15b411c856e84ab1bfc15380d2848f065c768423989da17dc0848aca846717d447f4077856e090440a853f0fc610b490b8cd51b8a458c03b9204840f332c796888c8407311468641fb8bfa184457d8bcf121615fc79387a9206a167c2358bb683eb18c4317896b254d07ce13c872683e32f9480041ef8bfa242c58b81770b4222ac06941eba15a156a0f1cd37139506ae01e80f501a5017e2a88cb508c22bd2025c04b0356152c03c88191496306c42b830f03d5012e0d5881900961b04979404b8356206497981ab1496291438f854b0096463c0f18593138a017c5ce89f280bf06ac5258a450e3e152c025918f03c6164c2c18819055e4c541958c93103a26bc4978c6500ba1ed44d3927f07fa017a0f1c1ab10323222025c1ab1032152c02541ab8da63d2c0f78a4703c63a742a5812f146e2ad402486d3138a4b740d58a19190e327c50389f30562204c1a48b65250229141e886270e661b3c7ed906e83df07bc76b92da83df44cc50c81f1146e152c55a80490f2e16e44f98c9f03dd07c62a580490362281c8998dfc83df152c51b87c116ca01bc41f806507ae0f5449c8ebd012a40020f5c7971cde078e024883e83b3217c6fb884881d318444b289830f523c9c41f88410c0623fc4468d1304f624946a9404b8362012c074935a83a324e45968c6d187e15720dec0e306f5062622685cf18d905de66585f5152d056e0d98a3c809704bc453804a80ef35c41048076829b3f14440414b889e192209fc16f04c20712089c7e30345041e1988edb061e395403c40bd8b1a02f2079d0d31fe903be0b181c481cb3c3c20c40df8c5210cc33040b38566439a045c7471d8102060138af502264102024c8190092022c05980811bf6037c4f980790fc604bc35a8fc30c4a06c471586cf196a0a147ce845b0bf24d2206fc08b1bf606c43f18081025e1ad402480b310323f0c02385fb0662037c36181bb051603948a840df811637ec0d880c3a13e281a040c0810167022c02480471bf604bc0d885b9140e122442887e316aa00ea045c0470fc6244440c84010103012406f8a4480931f8c2fd8dfb1022022c29f80c30092233431380811fb22d443ef8a0709723e740a5803a8117011c6fd812f0362281c04585b926d9022e0238dfb025e022c1878078811717ec6fd81b1016604bc40c808b26b60a2c18440b38bf6011c6fd81b110221f8c40c833d01de3e7466980b307722bd425c80f30b8e00cc9f78d0c81e717ec0238dfb103203bc7ce8cd301662bd425c812f0c5a24cc3f188110fbe0cf40d88ae51b262d44384903919ea0832077c12f0c5a06c4408808b1676436c02486b523121982061ca45018637ec40887e30a7e03bc31687df055e291402380c301de31849ad40ef940e37ec02387e3148e06f44b18a4b161a1efa061cdfb008e1f8c2fd81b104aa14fc10480c3148e258c4888a4a818720443168e6709821c2c28d80c281bf292c4b18a470e3e37ec02385fb1492037c4ee80ef140e20540d8853f01e627cc6588957158e25b44d88da71ca62072079c33d1c0e20a2077ca4b12c6291c6fd80df103200ec0748dff008d02ce02388190bf602cc5228a4b12c6291c02380df014902ce09785b903620cf4316808b1f3a0b7c499818b0149022e32990da810f233c54b4047808e37ea031c10719f9014e032806d1565011e0438a0700a6206442b804701162924031803b025e14fc40887e32155022e50c8087140e0f4c9848047010e281c029881910ae018e2dc803a808f28640438a0707a6014c40c88570fc61b54925812f05161b0c7aa81bb01be022c03180470d29022e5248ee1148e189406f408780a6206442b87e30bf606c4120808b056e021c3d39289068602cc0778335261a0c12077c5fb0fc62864029881910ae06c404580870f4e0d0c0598241251214fc40a8d9b13ba005c42587fd065603cc4f940b3836214fc1208815203a46f42e585130905021e0d8853f102a366c029881910ae090405980ef0ff21fec3d680870d7615bc42592611329040e8de92e681df014c40c88570fc628640d8808b0166277429f88150bf60d0c00b80ef0ffa0cac4f982b5004224ec07981e319ca4d7460b40f3948e12745228c81184503be3f181b10686014c40c8857011602cc29f88151b36201c077816f0a1103be15b853f102a17ec0778fb5182a172c179856708823da49cf83d105f21a4c98540ef856e40749ae862f1fe902ce92581b0811714fc12088150bf6095490b842d0e72082479a80778e0a4d7425f80ed006d014e3f180771bf6014c0598a0680a7014c03b93151a75014e02986dd1d5603bc9f94053949203bc5038a191bf63164737808b0092372426a8b1500a6104a045c0ef1bf6022c50c8a07103231643af8e6f0c5a01dc3f1869118ce43844d488ef07a60e1c08180f30382494a079cdfb102217ec74f80f282072b942458ea3150103ce6fd881106ba0a848fb40ef80ee1f8c6fd80b3962206c2045c0770fc61c3452587110e3e2924522862710062004331866100a71f8c6fd8c49025e014c23e81d881031f8c0d8853f01de331a03bc0770da620643608dfb25e610040d840779bf61b040de4057810202ca020ca4d14961aa4522401d865a20240dd9294800f160c3f38a711b7e015c5258007148a118c00e8041170901c689087ea8083) (ReplayFast.packedGroup 6 0x189c39d87fb0d6a3f6c1838055087e10d456b429d8a3a20642f88533036213dc02c8bad0ff2203c15b87e30a760a745e18d210c42189c6998054853b14743f18d450a7640742f88533036213dc02c8bad0ff20bf44078075023e3d7c19a82b726820f4482c924d06f60a7488792251586123c24a84b317a600dc25b809c8a7714743f18533023e0cd415b9343060912ce407883907664894824910f0a4212cc2478bd28a6706c451b8b6f1b1914a679681768a3b293c0258a288a27292c50c8a4513e6292495089dc89f3013c27bcdfb09d7047c83342ff85fe30f2274c5b509150b6668082d889bf0c4c7cd44d58eca3a82267c2af060e45247fa448b8ae2186c232865f15c5122631a8f6e873b3dcc153839c88471a7c3088313241609840c182a7107a431442f84231731120e0d6815d000a30c222dc2af1ee2150c5c0444186520abc7b8854323f110e62da86571e8503ce31586250f9a290c8f7832901e510ce35781d4885b1f0c3208bda883308ac4cc88e3132e3a1c44087310c2205ec734889488270a9c431440f84a623fa1ffc3a505620b941708339033d0206555808110750fe61dd8b8687cb0c941578302825b17bc09643c187824baa1e6c125024e3c5a1e3cb5f073222d21e2c5851f5240642af84d90896220443182a71d0d0b6606e8aa505b1091e3688246877b050c7ea439d8a7224fa1aaca8b1332256434e899f12d2261c4b786a319621c3c83086e70f36155427b835511ed0e2e19782b7083d0dd635387730c321ea47708d37024e23fa066c20f04121b8401b84b3019a0e2a1a9c6e90dd6187c26784fd12f212a21a2d2cf0b75017e19c805e85e32a6c6c082ea825711c45b94031864a0abc947841521d204ac0188d0d06021f9407740b183160b7405842eb9d8e22345cd42b99a5e3ff214dc6110f522d5a137c09704d3163c68b8b7880af163c02b826904de0054654897d0fb21504634801d08f109be2c786d704dd09a60a385ac84cb1b440cc829b1999096e07e83a083b7203c1bc8381076a33f2031c2b704ca09a4076837900c60c2a0cec5850bb20c4c54887ed09b620944cc4167932e2f3c4cf89871d7a437467f8f6681831fb44cb8b1716ea220a039c34500e6030206ac2bd252102fe05f80d5077a1adc3128ba50fca202451f86f10fbd02fe06a835d08c61adc3129165174a0ae48eb85ab017e4b9c0b38504828b0ddc1bd87cb0289059e35b8625077a470423180d5196a45945d282b923ae16ac1ae80bf00f62afc2c78e0d13862db205fc19d0d6e18941de91c10b1e118c06a8cb5174a459415c91d70b5638341ae9139226a02fc0b38d030a2608641bb419d81aa1adc3128ba508c6459415c91d70b560d741de81db0f96067431282f10d6e076c3e5825b077a47042c7846301aa32d45d291650572475c2d58e0d157e02ec2e1881683b70354312880905d502fe06a86b708c62ffc23980bf03b61a4a178c0d510120bc406a86b70c4a2e9423191650572475c2d5835d077a1f2c1a9819d80460a1403d880d033a44e21a9c6b70c4a0ef48e0858f08c6035465a8ba522ca0ae48eb85ab1e3a1412178c62505d70ef485442b98fca0ae431280d5077a20243ef42b98d6e18945d280d50eaa059c1de84630e8a3c941ae91650f96051483a82b905d60bc4239807b0b56179c40b42f181aa1adc2318bff0c4a2e947c18d610f46362a175c7cb0fae20540ce913900f6003c9cf813706ed0ae69449228833b3f042634167822214f42d5410b8bf637ec40a920517f9035635b862508c6035415782b91cb103563f286b70c4a2e9406a87330eaa1d141de846322ca0e743ef810b1cb2021448f8571102e04240a2837505d60fac94491ba828b30ec10a410b8fca1adc3128ba501aa1d541de91c10b1e16342318bff03260704604834d2376482401b928f028a1e843d2903d15fe106a06ac6b70c4a0ef48e0858f002e1634231916517fe2e9405f80d50e9e1cec5ac8d010ae2021403d82e90216059c3f2839d06a630841a6882719d20f9420d40d58d6e18941de91c10b1e005c05f846317fe2e9406a82af0326067454e83c5010a15c429e810905c24e7c17881de817f0ef423186b70c4a2e9405f91390a0e4df20cec6b708c62ffc0c983bd22ca18945d291d7050a15c455f913927b5035635b8625077a47042c7801708c645945ff8ba5033a39644c5800d02ce03548eb82851779035635b8625077a47042c68463174a03541e286910d261f2c23a91ca878b1bc43c487df26fa1a2c24d43bd8f9e420c23191650d6e2ffc72f819d227646e21cec6b70c4a1f94670846322ca1adc5ff8625174a06ec0e0819d01ba33448e0858f002e0e7404293db270e009a1cecaff20810be617c917c86bb18ac84042d981ba15ac2b6845f00f6009a08cc2970efe378c66e82d902310d2e3088b970ec22fba161c5d50585095660e8b9f072e0d2c57e82d50f8e0a942d0859f107e03d427f825486930abc8fb40c58b1e031217dc4650ea10bce1868ccd05c74a5c98742c3928a26bc6aa42bba03a0dda109c62504261dfc3fa42b38736501214dca4325590a4601788da851715c402e892084df25f48c8803680ff01fc5218af284db162c7bd42618d3e4324111843684ab30744d4890b10860f5c2fa839702ee2244455853b0b4206ac12a423988a6))) (q (ReplayFast.packedGroup 6 0x99619f8264819b0844066412d857a04b21b3c62b0a890d3682b8170868f18949944343a48e035219ed33103790cde7c2813e866b262409f4331a53e0352195d24903410c26908813e85ff29e409142fd94f6047a14ec0150d8a0a7216cc5c3146d00a601489f2856b1b1414e8d8319290a7e2e58a36853b06ec4048c0d197a3fe468a42678fb639c2062c0c508c6163c8418db10ea900ce0198ed8808300cc020425580663c52067c033019d090e019906a815f00cc057424180664bda11cc0330fed07d601992ee83b700cc6df41c580660d320dfc03313cd06f60198a22836300cc42c41a3806616520d0c03314c905c60198a6882df00cc42941518066215209fc03314d904f60198a70825f00cc5424123806628ca08fc03313f9045601989ce822700cc52f41078066295a074c0330db503960198a7281ab00cc52640458b3e168c0918044819300cc5368a1314b223a44f440bd888a44da052cbbb0379023638180cd0e0101a62c5855b0aba01a47c040878b1e127203cc1bb0fca20243128ce080ef1d24383404b81ca1072024c95911c63d643c68f39185e05ec5594033806601dc02486cd0fc6041c76d8b1d025e293c51b804b0caa28b203bc03300f201dc02480792266029203cc08700921f8c36c8d23163a01e2043c04906623ffc28e4079949e012c62a4033809200cc03c8e55068e0cf49ad407980921f8c488858d066201243f1899112ba4bca03ac7db03e9014640591f680930124195808700ed01263f18049011a292a024c033140e28641e98079010e277405087e30f2e367c5248c5910864d043af8dfb0c5a01244838e4513e61b0472a8691055e452449940498066281c50c83d3108601245278dfb101a021c4ee8075148a367c5248797268218b42fd8079014223944ce89f31dd2014203ac033140e28641e98075017a4d02046c11f149e012c0d18a2880eb021c0198a0700ea02345254075a2ae021c3cb8074817b047c527804b022628a2046c2670075021e043811f149e012c9258a28810f021c01993e0810f00cc5038087149e01246fe40878066281c50c83d3023e292c45391c880f31f8c4e28d4500ee27142858033140e01e408f8a4b266e291a03cc079138a293c025837d145101e64e28a4f009628a43f18337068601e434d89c50fc61b4c4c98a4b0d3203a203cc7e30686164401980c901061d5c3da91df179501de019935a80eb163403c405582ca49ca027c08703f9011e29a92590af500ce3f182b70066011c40a853f009e371466a8309198e179403b92f2809f01549278047056e205401987e30a7e1f7c2c6804f0c4a1b3424e404f809e011c02a8033066e205403a82b70fc614fc3ef817102de356c39f404f808e013c52783d10092210a03ac05506560cdc019858d008e14fc40a82b5004224ec92782b70fc61f7c120863726ba1b047b483e905da00dc9cf8f7d0ad245d202ac055008e013c15b881500661f8c29f87df0b1a395415a802503460f7c110922b027d016608a83ce808f011c5278033023e023402c82ff188501660238a4f00b2023401982b705fa01d408f924b0b1a068416c84f90766203c3a1820904860dcc14f408d808e293c40780330fc60adc02c89470c4a3b542c686cd176901660238a4f00660adc0968059017e02f202cc0332496016401982b7008e293c09682fd00ea047c0468eab0a2502360318931034a008422340638c6a035202cc047149e00cc15b87e3038205bc9208eff250213ac52740478066011c1988ed5008e00cc2ff8059207d011e02c881900c64bcc02c808d008e393a046c033027a117c046881900661f8c0d1858d0da60cdc9278531100104f6019808d103204f45bb87d910261f8c15b86d30346492c2c68343249e08e41f583e9242e00dc292849f0f7612f49628298827b35c401988130fc60adc6e280472502210c4a3800f07a21bdc1c0408d90322fd40194063903200cc200805900661b1c76a858d1769016601980bf006638a401982b70fc6023435d805910263b4c31689b680b328dc02c80630f2626a448589af11ca256c01987e3011a1aec1a1924b0d0e0d3c023883f13e629144ee8a19138a29241cb81811e7214d45b287750c261ddc12a864b00ce05dc70585d5084a47b2074c9f3148a27747ad8a1881c70adc40991f6811b00cc40c8c7c80c748ec019405980661c346718c8080ab492c019c51d0066047c75581b1201d00ce0d882fd00ea047c14e8a37069e0cd401980551e96292c50c8a4513e628a472e89dd148e39bc568848501d1015601981b105fa203c51b82b70fc647dc316854900b2182476b8cb9101e0adc8d2868f17e611cc071805506f604f41da815080b318b401987e307d60fa454140338d8206c414e8a37006618d402c87fb10962dbc0ed405980b206c43f1829d00661f6431a863300ea0cd45d8808d00c6023c2e692dd17be28dc6fd8a45145207442bd406380b2203c15b939f02122aa46b785f306ce0dbc56d830b0e0a018c0e24033823e0a740d8880f056e1f8c3ef854900663fd43fd80592686203c15b830b1fb60714554820f20a500ce0d88549023e015421d8435087e076c19b87ff249e1fec8de849900b200cc0df41db853a06c415b81db0ce6083c0e2443f823e4d0a19ac80f00ea0a740d882b70fc634844d98e771786) (q (ReplayFast.packedGroup 6 0x291209ac513004a008c2238aa90c5a0eac09a46a188aa2d7234ac4bf0ae915fe60383a506ee15fc285468d8c4e18d488f44a98dda1ba43ba84a883db1b5c0f6468b9f3a48e49ed46878fb618d43198e148ce71f7491c80dc8cb713e425c87088a1b03841068de50aa9083627c84c10c661c020dac4b90a1904d628784b9239a15ec2ba81350419036e09a80db026615d4724865a831b06340da80628cd3409431684f906de1c0425f84c109720f8c01b922b014919963b78c788a1f18b43c4850e8cbf196c38041e189f21c040f0865b8972009a1b9c6450c9a185c114867c841b00dc106837284fb1dbc13e4659898215ea32bc51d0ac5143e25f870085231c94430416185220582272c4b90ae90efe1df80ba87fb03842bd435d858202fc1f7823b01aa0bf40ed803b0fda267c4b48a491d6621048338a471496049c30c86a3157a1ea420742fd862e277211dc0d506ba08ec41085ab05fa118c368866502ea380453e805d017e021c0ed89f30fda266447182d10546419c0858a0686bb021c368846305fa29f406a89f306230c644e242fd847620842d59083010e0d743e687d30fb618a4274807b25ce2d64419883905fa139408f8115062206f41fe90ba89cb0c3401483fd06090bf611d87d310420d742d5862900f62d6441c83830da2118c3348175210613a402e808703b6035462989f2847702fc04390830cb208ec2d58e0d05fa1f4c75990670bf636142b142fd817e021c32c823b0b56383436884630b7e1d6427289c320cd08ee368908305fa470432b80bf0cb203542e6808708c6001c11d87ed048e143a32bc30d06ba18a484182fd1d9e4b9c3ed87cd017e4e0c18242fd8b9a196405f808708c6160c06a823b048e143c17e87ec8a1f26645a49067149e042c7de42fd8fd20bf432b8a468477173406a816f0e1a365c29e823b0cb61fb4014830d0a1d196e4cc8b4926dd1966368908308c62b3453e87db0b6a15c48c18d968caf0c6453f89cc810f1b4405f8015010d19561f1837a8ca717f4833428d8d960a343dc46518a1615542b1464f8d661894320c7e510cd11fe194847e8bef26bc2fb463f8cb246ba31bc5f51799158601e85608c4320e432d85708c3f2aac56492b281170ac440783b122a6098c04581090b01141e22b80bb00e7052403944c58fca06ec7eb40df8d9617fc28584c501c2155431480df0cc2122c2768574898b1b2c2b1829f0a8a14c406f84c521fe009c28382932355186e285825f106a14c491246098c5235e2301c46108ae2bd443b8af0832338b4359819102ca350c01380d906ed17fe3158cec809f093c027445d8c52117433045f1901e132c2f88e8488731b2c21c45e78bce158a2fcc51b277517de4bb8ee0887306645e284390cd1178e2a285e28be748947e942fb85f611022f8c1f7244a0de22f7c7d3196d145e2ad84451bc111e65838017064a18a42da864f0242495c24d851708f117ae29388dc8bd30c946f78af108ca15c42da8cb68bcf146c7068e388bcb128c2ba416d87be0de41108831082e05b45df45e38a62009a131d1e504c601522e5c3b1212e254496782e105ca0c9c57345c9952e24743098adf186200142158b2916fe1a845f745c78a2620d441985311661171642786b08b87117c7b845c1837a281c1e981a11dc2044a2dcc575273615ea2d9c58f16f916c633d8dcb0ac516be15b83b1147116b669b81128b4f17344178ace8b3b18c431782af065247bc92d80748b2f1c7c50d8107252e277a2cac387103606f4510886d14350fa61cc886084bb198433386d1131501d6312807480f31af415785930fca0c1c181920905da04dc312862f153e00dc3c882e107d2097403c874b1bcd164e3f286310382338226bc7e913322cb47d343c38f36135c3ce4079864e3d5403c825d23b6009c3ad83c30ef10a0e00381bc83a317f40e8416182c20a0a275c2a5187101163e3804484271acc109409987be026217cc33709d502361b7808c85ef2ebc17c42ed85da0bda0e5c711039503ce31480f28b23203c4dc458d8b2e205a2c0c5970be500262cb80088aff165c3b4400b8b2e002a263c597098d130e2cb84c28993165c264457b8b9228da2bac5c1146d158e2e28a368aab4d7451b4551a0ba28da25dc4bb146d15262f18a368a8f179c51b45458bd628da2a0c5b3146d036e06d8a3681c3038451b40e781ce28da29fc5b1146d14ee2d78a368a67179451b44b5896a28da298c5e9146d12fe25f8a36896312c451b44c1898228da25cc4b9146d14769298a368a3714fc51b4513901a28da285c815146d13e64088a368057174401541d18a6a0742109c7330425079631181e481330cbc04c44f78ec61aaa275d13f1c4d046636b8118830f1f940c343938d7a227a189c313072512f62c58baa827f3f2c09f408d90260232245c6cb24790be63a4848a85ef0bdc17c44378d3e10da259c33b142d03ae76180ea893f1b242c040d79d86035a24ec62d1505126609e8c64875b00941d6445ba69a04fa15ec32908b503ce7ce80f282b70af40ad438ba51e0e2a24ac6bd19c9123e4058f88803b1b1400e42d3864e0b4a244c8130c7d121615b89da887f0c94686443b8f0a341a1e4c327079110d63f291a4883b1e147954401864e33321e7c6d126d50df636b919086e718b428d41e1902607821b7c8130911) (ReplayFast.packedGroup 6 0x28c452a824113f6161430981c700521fb47d8899913460a9c14e8b2d11c621d44e68df500d6112c813901908260b1c55888d7028114961d882b1101e3f9c16f833f01d1059e0b38aac8a1b0c3411144e98fba196476144c9a4e2415439184c79d721e72261c78b0f1200dc07382d909721bcc2f944a78a3e41543cf44a590162aa432f43b58a260ed221ec52f0c0238f4215c5d317050ed628e8cce8517351c51589ef0c2600a43f58c631332267c0c1817b12de261c098cc571b3e1d8c86e8127026103a688592cf1acd030e28e86508013002406a4071856e4b1c185400d8c4e1cec1b78b5301ba3404313873b1fa60e0c91284650ae2017403840099432003400480c30e8a03a42318cb715821f4c3ec862110424d6a074c0e9001a030c3a280090052203c1da8463196e1b2456087d90fb618ac00387ed1332238c145882116de10f2209c2a508250ed6074800d01861d1400480290a66146c7e98383244a11942b8856b00ba160c6298175158103a600489f2818703a4004800d036230142c8823b018627ec4fb8f0313d503a605f800c807305ec862400d8012003406a851b1dfe03743ee87cf0052001c07487ed0076265c5e788431c060f440d99016801b0354006803906b34f645b24039801200a400387ed133200344788038825b130435040398a66144c0048dd50bf627cc50c8a070ac60f4c883400d80723bfc06e928100120d3c01c8eff01d206842d680390a360374096800d0f9e1f6440781c106b2107435e84c90d222d6c9128c1281d3146c06e81530a5600a400387ed1332265c4868bcf162e17d4421883f1b02357c7018a9711220ecc42f8917008611bc338893e8073035407480090052203c00387ed1332265c01c8b648767000c2158e0a8073361412b883d179e243450c8a4513e6332c29a8d5f17922c5c44889170072038c5238611073900e623482570ebe0d3c5248eaf1d3a4eec62f846f0c5e00e42538e0a81d30ecc15b8b6d094a14cc407800901d248941da845f0b6615c470691670b6103a6299880f01d203841bd44a58a66203c34481b10e6a3f4c23e9224876714cc40780090bf6158c07080e90766489422f810a89472dec54344978c6612dc380447d897215ec206c50d01ce485a14ec33305390d662fe8d8525023aaa1abc62527750bee8e884c284630bec2b84131809e2bb2004ca19046200241d88130846300247b8845f0bda0ec4289851b0ae216e425c84b527b61aec97d414f85560d5c56f84a7094a2a62019c3d3141d002601980d506b21d24004880b055e053c8fb8d0125d646744cc890d081a20ac29985cd036214d42fe8d850b3e1d7c2518705091e08c43e686b486b3002440588390e6a06c4206416997da193203bc685171500265d481691a0214cc2e6800900ee035401981db0fda265c5e78d850ebe357c1ac86c3098e11a43e987cb1bba1b021accb6509ce29249e686131332265c4868b651b0a20f429a85a1112a0d645034169801213a40ed849702d21f4c3ea87cb101e15b42b8847d098e32e46ee41698012076c24b84e900ee035401988371072304c8cb870d0f5e1d3415782e505c20c9c826911502d2149422281df0bdd149600b857109361f3c77f84690d223574639919c89d301dc0d8883710761f543eb8d0f0ae20b9422f91be892f002403b80d50a26146c41b883901d215b42b881b10e1a1eb43d0845508fa3e74172817505f603842a8818b02c61a4c673921317ce495217dc57b1cf2158a074c83705f620e2004c0d50066076c03b80090a6634042f6814f0ad2159c975801701d2125c3f681db132e2f3c26386bd1ce6357a24bc0d500ee00242e685331a024bac0ed85ed029e15a42b3801701d200cc407812d27b6139c3f8869b092e484a273c999121a032e29a8b650bfa0f442d080cb190503a61578e6d01d21f946e887df101e1b0203bc07709d206c2004c0850b8614945d0883909ce144c00484c79d6a39ac5b240098faa1f4c04286bd083a1de400b84c70d424f6c00481c1138634f2263c4c92712131a292c1b1106e1b042894497892e1a8429284c68b87203c2e191528d8f1f1c2d146c3901e2dbc5c446c18d82287c6608a208d8317f45b28c87279e330450746bb8fca1a9217bc6f505ed17be5228ad5148d13a63a285ef09d11ad66e28c7b05c913a63a28749175e2b8c17b84e91072008c01282dd1bd9170e41b82fb974206c2019c03305f616ba2e0c2af1a2a496c6e886c505d916be4e2831f14310bee17d85ed0a13020c1b643c1863a27721b6c45f15450c6e51090cf14350bee01982af061a3dc45d482e105be0214013819505c500ce0de82fb006504163e7810485f70bec08a831b037e434c0cc908b0b6a02146f58f70806706f401981bf063604543ab80831752163c11e8f711a020db2019c1bd055e0c341e08d010b5e1f3c3e587e50a12021401380330b8606c43a58b5b126e12e42e045c3906e2b6c1d885b88b5f0c340de83c11a022de415781050a120214013807d27b600cc25a851316b616e40d88f008a130b842e18570820b0374167807d83661422019c2af1b0a2d941e883d3140e203c1d885af1906425c17082df203a0414573807d24f6111c01942c592b62dec44c8647058a1faa358c12722011aae0e0850880e31984333869b02ea01c2063ca49018e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e3f280091452013c4cc8997127e2f3c1508c87169a210c7468eed140e0f44047804308d20c1404a87410142172c0e2406d934a01b2091cc41058903c60dd807880db29245228613001228640038ab50c0a181c0368a471d5e1a7c6278b25209e26644cf895912de25a49958ee118b22e3c0af8f3d0b922fbc46787b303f901b65228613001228a403680f1005243ec7d840f180da4f645038a451082181c3028007001228a450c804f0ebe1ddc7e28891024604bc078899913462cb443a8fa48247286418f831d138a27742ce901a81e325243098009145220640978fb113460aac154887510c6048c2258f711522132c2ef406d8c0e18140048ab5000e29143098a291432013c40c80f1036200a44f9812f1f6226644d182a1054a2cb4471896f10ea01b415286070c0a1ddc7e2883d112222c412f41b18a2648dc95d85e281e3181c3028009156a29143098a291432206407881b1005227cc0978fb113320a841528b2d11c625bc036c84107a20f542f88887112222344a68413078a112c03685df152106c60048ab5000e2914514851305620ec40d88999165a24fc42083d1190603842e585c30652169a0d8c00703622862078c6070c0a002455a80070c2628a450c87771f8a20f444888b101e200a44f9812f1f6226644d182a5165a238c43a825f878a3e9403582c9077903c60038a19076203c44838b7b0363444c3f489dd0d361de2078c3b100122ad40038613145228640278819024603c42e186bd03621fa48278999165a3e9418685a682472ad40038a291432048c34d81b18d5a1de44ee41239292184c3f4904f133225645968c411102177c38c8acf0a1a191a083c80b0a621392027c0d514322064004804f0dba041c0d880291452292c5238e6f024627ca0d8c1b1009e068408382359cde36120d0d0790a8a14c48e34107809e202c0d881070e762be45898235106627cc35c909f140e41cc9124107949600245148a19009e291412f8999133e265c5968987020e21049ec884107a20adc926883f0bf60f5c354862d000e361454d81a101e2129401385310985097e5228a291432321488989c5053a2772083ca4b00122864027876f0eda1d7c52286a9145218b43358007156a1fa45a6899710d622345e789191252097c5b8840b089611bc7d68eed13ba0c74083425f8d521fa44cf898713322cb43168fad13ba4c5c66f404f809e035211fc13d14fd013e02781ef97aa2862027c34f0362001c18d823f0a5e013c12f8e170b9a07ba027c31b047e14bc003834f03620d542e6804f05ca07be01487ed13e63a6c496899716ca286403683d703dd0b9640783b11069013e1aa8d0f09e2013a11fc1b1047e097c30d854516b108fe40781b106aa15142989225106a013e1aa85cd06360024386804f004e08fc912800905620b94844852500ba0c3412a8bdc86ab00241aa91530812013a1aac0090e1a343c02783b10b850c6e0048a2886272564596893f2056192a163c891152e2434471895917921a7c26f842306960ecc20941d9854e3e048158648829f0c7479440478d3e1dc42fe840308da11ac0a791eb061a2324047804705520aac0ec414f9332265c4b7893f0d2e21241ec83db029d0b163c68880851714bc2e9936685130e1447d4279a046280a091c6a3024509ce1d8908a822b14bc78985fd171a26644cb84af121a2a6c5a68843167e0452120c58b087906fe093840e837b0fdc89283f4834313243909270830b18b43f286c50376202467041078cca22e4302876f111a20f478889a310ea267c4c38999165a25642c28fa516e20904446892516e2129c22684d7020e19320b8c80b155212940128ae2820f191430b810682cf0f0c26341418a5a21046c0840e824716143f6899f12d209144cb8847130e26644718b2d0a5a2a6c59f8a971122104c8278e870c3a49c442f8aa71c66137420c411f82be06b208ac86b07662e9a089c2a3209d041e4268cdf04f20612067c44b153102be3098aae815717f431b404f869e02ac67380e5009e06f40d081710246041c08f84f7034214b40b88eab0226259c6c28847167e2a5c0178891123a23140678965015e2fbc2418f4d12e1033e4ac893f1b9e112c209404f9d660394673804f051616147888999133e238c4c389690f36033c50d8a5314a227d426a88471b3e2c9433a8029073a0fc47f440cf9d6636146738167143e2874014835513d9013e75980e519ce298c5188a55264229744fd85851d7600a41628fb1086e20fc4b882a50306181c77a804f1dc102ae1a78141037a06840b881231d56041c067811f09ee06fc055829d25b902ae0df852d02e206f46cf8b3f16d6211c1e8888d1b4a141414e827310f20c3404781150896004c03580aa84e719ac6cf8b3f16d60f444488505122e104c047846f0f9105060a08273142a287c50d833d13da14b495e831b0c261aa41528183058a25c44c2813084e705040b38a5314563a544fa858500521fb44cf89971342261c54d88a5108e367c59f889107a221f41398255051109ce0e3829d138e1414009806b1c61059e35482c7051616142968f111332267c59689870f361e6442382731f4e00a40b3428b851628ba163cb451d5a00a4120c6a91e2226644ac88e306262cb4296876f0eda2f845a68665112222341e2806d00ca11220a0ca2114c6) (q (ReplayFast.packedGroup 6 0x36e19282af019a4a3c01881c324d503363168ae723a201dc82640518092002498c821d031601441dd92eb101605d45238007086e2e3438685fb0bfa20e428e80df0a664b3a034c00907be30da028d27f24f60f9c0814049809229145248eab081227cc35486131f2a27740288a0721f6001c86792bd02f614dc29c885f16d637dc420405180120f7c15b9029186e001c52381f70fd235f477a4049948a1aa4024800913e6031c503803b00a204f4354832f0fd226640c28a470c222ad470c40518d5227cc0638a070076002419780070fd226644cf899712d22f3c5b58051148e18444aa8b8d0aee3862028c80b00121f9431680690a66146c09a940f00a2227459884c109d215d48bd80db1bbd01a629a8d851abe01a43af846926a5031e00482b7015e001c3f485fd0a6a265c5c68bcf162e01a4523404980922912057c00907560f7c4a582b7156e493461b820f019a041a024c049018e4b7435487e9133e261c4cc896f11c6256452489c513e628a405783190245031e02492dd0d521fa44cc80c70261041e40580e701c2155428e80371552009c31987010a32041a098c6a900da27144f98a2913ba01ac0c080b70aa61f140c18c1e818f0024024832d038e4b7435487e9133e25a44cc89c513e628a418c8be1030a291c7378611164e2c8c5c687a904a6049c5f74049948a04c40ca86a9149227147558409140e27cc0c490fb06322a1c06385a91332109c269804903430d446cf41958262271450389f300760c646e98a871332238c61781a1032a291a0d0ca871d8e267c4b4899912b21aa434e8611164e2e543d48e3d07b62fbc3909146832b00241968184826300241ef82b7186e07dc4a58e0d0262062652489c51d5627cc5768319094625c2098c2b70012252c1ef83ab156e493406e8d01088e15c422a800e82473a2409140af8d522924755840913e61e3457680af02ae04c20c1c4671f2905c604988fe82bf130414f412d8d2a158c0738036824b146c09640d78fa22eec2398c2880db37a44ee406987de17f46c08b650bea0f4447f90eb213d014e2fe8a311b0a2d9425788f304ae140c092877c809f14d44e9404380a60b4431d842c80470abc1938fb680130354004813d00862064004804f0e6a008c034806d0c4e00a43f68999165a28a429785170086189c4cc88f100d2013c39a880b0b9a034406b883f10861d7c9ec848f0e064894270825c81af173403489f31432008c021804f0b36035c50393d926e9035e068862715564892036c0290fda26644718b2d143228a44f98a45199614bc5e480d71d3615742ad836b089630ac43188ad0bfa01b206bc9f3143200a43f6899911e2035c1e993750b36321a06bca2900521fb44cc8b2d031227cc145852f1432332c4d18875133e25a447189590f2e17f42fa884301ae291c796852910c20b1c0c190190ab22b1206bc997107e17d436e87970cd6057a034c0d51432002409e8069063a010c02789dd1782008c004804f008601a418e8a290a5e0c7c18689dd148a27147aa82bd148e1a7c3088c4f1332265c0ee8bcf088a1b5c00a852703ce126a034c009027a008c1ac80230fda013c021873510160ec48a985cd09cd008e021804f004607a4034935b03d2189c39a880b0d9617fc70786610a3a2aac5a8819708ae122c25f85450aa220e406f82e901ae1832034c6c903fd008e06a8a19009e010c0f493d906360024522813d0012013c02181e9140e07f45238735189e210c4cc88e311e231640118029051227ca011cc590ebe083476188430bf6068401185450a6220bc0138069061a0c7416f819513b901a662789a310ea2664596869f0c2209840348ab5209d01a615582a900d1008e4058ae30046041c3ec817080d31f1c2e685a700d20ca44e241fd8e6a202c3bf862d1eaa1c0401d84b9069214ec57141e98e6a202c20681e90a6212e423e90910a3907a607682b71016489486f837b06fe14741f58209006e009c25f854507f9037e40581070ac6151401340718b9a24b2021c0d5001204f402193d916ca01c2036c52f165a01b2021c04300e2022e7578d84808701c418d852f101e013c021874500120d843598625195a022c22280290fda2664596855b0b9a07a2038c009027a292403880df0c320c6c02181fd054228720fec7c30c1e144c02787450fca0d8465681fd02ea111401487ed13322cb4471855b0b9a20e41c18f5713e501c606f8619009e010c523851300e20d820b2c5311071037e18d8043009e0594139802914320a8472787ed1332267c4b485fb13e6291c06f8ee1171e049c7d889dd054a1a9c1ce8b2884e72864021831b02ca09cc150d3d7261109ce18d804f00861d1413991530b9a1514298847f004e0b8c0cd87ed1fce266402e8b2d1f510596289804f0fca0d8431281fd02ea00a43f68999132e238c03881650a5a485212fc75f161105964f98c2b140d01c631286b30fca4eec28e81c102ca31740ef864f1a0a01c206fc74501be1b2c2ff851c83fb064c1da404380860352091c95902461e34596861317c239a449f82a71f02157c16592e281e3184c38c80f080db24342ae81ab1e3d010e0368e4f008628620bfc5930a39057e54d877c81e305fc323404380da20fc0368a451492184c3af87750eee2914004804f000e2ad40219113025e277418680f10051) (ReplayFast.packedGroup 6 0x2d247a3804f0f8a010a024ca45027a036c02489f300520bf418680af148e184455a8066815f099c00e40499452291409e87ed1332238c5a48b2d13e602bc06887ed13322d244f980db00924b52068c9f301a204f43f68999165a2d2447180af81b63d1c05780430926013e02787ec815f1fb44cc87c50f8e124c05740d1827a27cc3f68999165a2d2447180d101b63d1c7d880438f86185c02140db8012293a021c6150d02010a068c7ed13322d244f987c50f8e0a8c15282a701a2036c7a38b611f020c4c024c0491901036e0049029142503464f98df100121fb44cc87c70f8a02bc52740c78aae15347bf8c1c81772ca46168ee104a63dca057c959165a2d245f0893f1e8e2d840ec40958b1213ac62540819ee60d2a01cc5370a7200e2038c39f12f603fc5694039803e220448a885d089e00e2033c69f0fd2267c4b489971c9a1ea44cc8b491e8e2f3c471904f179236041538f7316ae15f41a5809503020c5c033406b81c235c420640698b0a14b482782a7054a3c444cc839d012a3ee2027c99917c21fa44cc8b491e8e256466d8717110239a482782a71f0244248624047808e1fa2024c049009e17440e840518fda265c5e78d810181013e3f2877f0c5a01240f38ddc80931f9427c877f0c5a1af46ee8ed308e60704761851d23ed011e0378998801b40845a68a9b16bd002606a800d00920abc004832500a21f4c10e83bb109e011c3a2819b0101011e0068009109e01240d882af064a013c028880f0f961f4c1fc804700120c94157806b0d7a0e4c20e85930405011e29a8ce7000e29145038a49008e291a028c04f0012213c0d890cd0b8a2fdc2788580809f00241dd884f21ea37bc5a3404981aa0034027800700d20024427874500a2012403589dd13e643ec52483170a6a32cc5238e3706c21acc3128cad145205d422281a90fae0e4c97c89c5126a2cd464540698012213c035880b162644348398b3080a33524004404f8012003442780af009e0eac1ef894b056e01a42148051065e4074697830b051e106c0b582950429013e03880af01aa01ac0038a4513ba29244f990fb062e013a057c009001a1224035935a80e30124006406b8012003403587450d9641c442782971b2a0cb494780bb082e1f4c6058b3080d70034038806b148d01c6004832d052e1afc50280ba80d7003402486d70cd601ac00680af00120cb406a8297109e01c41dd82af189a46d405d8ba11ed61c52038c66b00e102ee004884f01762cc43a58e1b106502ee004884f042d02be004832d07560f7c5f5406b80d60032038c00719ce14d46c293012432468c34f8112801b003406a406b80120a5c36b884f17462cc45c340518012203c1d5816c8093002442785130b8e1d345d085e317f100360048049001a01441dd9319043a11040c9819b0e9e25ac03581230a260592035c74f1016034424b8cb90bc5014652580bb001201c4028804900d6292418780af148e43ec30c823f13322ad449f40bb80a20124057935a80d70034024873b0c4e01ac05d407180a20034024851b0a661b8a028c051001a0124038803b140e0024197893d07560adc04c80690292262c5ac81f50cce11842c040bb807627cc19880c7140d01c6024807114823612038c00d00921cec313806b80120f3c36880150bfe1984283845723dd014609180510092202c39d86271b0a1d7c381898b00e1014602480510475003652580490012003403583232632087419292cf0326066c05d85130a3a178c668857b0ac614445828dcb251e0d8a05dc009001a01ac98c92cf1296012410e819b032601741928323055e02ec96e8a49138a3aac51489dd0662281c297832104da24b441f899f0b9e261c38982411b3d02ee00483bb10161cec31380d1239a2fdc271858080d7012405d803b00d6281c057c00912960adc03480e101ce2d640fa85e30a8214fc1008205006e1554238860880d702ec01d8a0706620adc03481f7001a4b7405d806d0fda26644b7803b015e2924755810300d6315c2cc870d0dd502ee057800d0092002418780bb149227144f98a29148e43ec18c86191f6102ee3688009065a0eac1ef894b056e01a469788451c9234fc10a80bb036603646968f04815f012408380af26b6189c00486d11c1e065c06d410780921cec006810700da00ec03541078092189c39d880b00121b447078661032e118422b83bf01760344084810f129621145a8904505f5040e4e289f31f4228a2006c049001200341dd82af06464c6410e8325020e37bc0c987cb15e24f6c05f8ff5025646f408d8030801b003402481030011048e7558d84801b0124004880b0e76189c028810700e2262c006865b0a662fa2038c4631cfd0036024880b020e014403689f3213e3614503875f001901ae96e89c513e628a4503806b0a5e01c40fa41078e9200241dd82f71071040e1ae89f281b7178c1df80d080a3189c39d85be8093292c5228009009208740288175000e433c52440518092036c0288a4481b7202c004821d26320abc1dd854317522aa422380db15ce040c0c78a2709c63532081cae712d6067c31980250e12160426040cd819a037e947841e81b7025c004405190160024024821d0776014406d8009043a05d498c805d077627145238e6f13ba18441908c63150e1c344cc8839165a173424c8d850a65))) (q (ReplayFast.packedGroup 6 0x249d141b1801244fa0d7c0091ec106ae0048fc28353002419b41a580120a120cac009262506260048c548307002419a4181801238420bdc00908b505de0048de682e30024999416f80120c220b6c00914cd05ae004816e82a300240a84169801228920b2c00913a105860048a34829b0024535414b801229820a4c009079504fe0048a58826b00243a94131801227a2095c009142500665a48c1d15421374000890d11c6265c4d18b7b179e21d46938ebb169a2e3c54b888d123a25044a188b10e5a0064893822b0bba050c9bf85891a5102563f5883f194226642cc8d348073291406d809513e600e402140678a16152439b847c8073152c308869f000e00e403387c700e1049e2fd829e824b12fc14f40958036291a01cc7eb133235ac3088b491e8e265c5e7899f12d2238c14d8881110a00e404a893f233e11ac209411d8d3e1fac4cf8969228226646b5861112b22d2409189a310ea049408e83d71b8e342c0de41258d3e18443d49141053600bc1cd88db216e25ea091c72b103e08a432340fd8d3e1fac4cf8969133203e41c8897e81f32d2466c869f0c221ea46b58b571c7a404201cc6110072019a07ac2071102038e1cd897e811b05c45b240498f8e0aac6c08f7310d62a5c6af892310be12b4217401b948a010c4f9801b011a036c071899b150e26644cf899712b22d244c38bcf0e3e207c1cf8b1f0d522c6c0e3854b000e1c7c02492cd0f863c343cf8b6b1b021dbc0b040e3948a27cc00d80db011a1c7c021854b01c5016e0048a590f2e299c17c8d991b4e315c6cf824f09fa016c0938b3c80f7142c03d408d803627cc021854b01b6023452240d78e4a175465040af8bfa26645a48795163e207c5b5829102ed023635487eb13322d2458f8795133e261c4ac923516361c7c4cd85d51112218444288db124e244c28f8d191e1a1e7c0c0827c8037006c525407b8a1e30d200dc00901ea02bc00d89f30086036c0a8851b000e1fb44cc8001140e142c07c862d0efe035c03d870d1ae2363c2a383fd01c20e0c7f7407b824a1dfc316850b0a3610ec0f0808d06de151c2b1807b1b2103e600387ed13322d2464092d481eb0024057801b01f2296452a934b007a002452c815101e903e600480af003627cc021854b01f2095453589e514421fac0c0839726be26644bd872b0e52238c0958ede81f300240578043003627cc2a5815101b6038c07ac70d190218b427c877f0d7a03263818cef0f72096414c40af819227cc07a804f000e02bc3f640f5801203240278a6a815f266400080ae81932914525803b003627cc021854b01b60324071cdf1000e1fb44cc8b49103e20747a3895901c63a044ee40e389b21cba064c70d19021dfc3348a068037291401f80db003627cc4cc899716f62d240008bcf0192038c7a38795141e2884550822719961ca41e883d510c2369454b83330c0220fc281907f1abd038e5a48f470f2a2f3c0718aa1103a0a0c2ea80f50a6a36145b286b1029903d633580e315420a0c05b40e39eaa3202064c0db13e62664000801b009e02ba05bcbcf0a6a17f46c28b171b0217d43be40a5814a00da00dc01b148900f60038d8e803727cc021801b007a37c4335854b13ba32842eb87eb133225642ea8b491e8e2214489888911b62314550899f10e204c201ec009003627cc021854b061227a49e5813f0fd605a43e187c5227e266405b895911c624347ac80fd01c600f451284df110a244c68c403d801227a41f780c90079038e26c84cd0bfa167a064c00906121fac4cf887113d2010c10d8389044a069450981a700c60374071403d81fa222447c8dd30745006e4f980430a9604d400d8df1007900fe00387ec807b1ca4395866b0fd626644d18b7b1692238c486800110ea1e5444488611102236c45988a9007a0e5c1138ccb07aa2a5c300883f09fe00fc13f81431e72034c29a85a4807f060463b82cd03561f1c2d2403d8e561ca43f5899916921e5444289131112236c462899f10e2256409889d68037002409a89f30086152c535830913d24f2c51287eb019226644cf89a3069e2564471890d10e221d400d80f5007d006e00d84db09ba134432490a50f86185c30a8fbb0b4622b401e886281eb00243f28a2513d20c24386821b0e32432480a81a514ce0f440d380630c5a1dfc4099037214208e201fc7eb1996268c43a8999121a238c4ac812302920e548318c77059a192401f80f501f21f1c15286c707ea168421283d50c022a620a4cccb1cca22047e28b2b1799048e0958122826b37c41f789f30cd6010c2a587eb1332267c4ac8b4910e2036c3ca872b0e52222444288c511b6244c4ee81318302092414081cf035e001430b814a825703fc08082d48247253c2f0411b93361c7c54389991692207c08092351e16175408d83a111022cfc665888c82372a1c4cf89871332256435482770dca1e7a024c1010c8e25d41148ede8087035402480430227002497940439452291402489f300860344014404381b601244f9813d00861aa4525410f92ee21843d484fb0cf2230430e8f630359042628580e30a3a2adc10880770b6d041e41f812711fa0f74016c02d16c6059a068c30d05fa0c643f2801d101206ec0c286310c5e43ac07583d1139a417c42040afa052283a024c04901a9013e19680ae80871fb44cc8b2d11c6) (q (ReplayFast.packedGroup 6 0x265c5bd8a3122e22a6c1138b430bb6021e55d83d5010d00660008029001e283c8b8801881a3000450c40c5800200a401c80bf0085030e51891710285021e646822b111a1e04868404381aa036c021808713e502e613d8f5d02cd021e00780010052001c9a080db010e00e452393d91496286468d8b8d152a146c28585fb0b9a179a043c08701b627cc00380010052003c3f689a310ea267c4c38a4714960d0c50c8e6f13ba3aec77c827b152a0acc0b34087800200a401c808701b6010e4f980010052010c51440b5874e35b2049c5fb018d000600080d480af0f6c808404b8bf6030a01dcbcf139a2d9429a85fd01262c5c119402d8f1e014200dc76b0055000606d89f30002003c068802c800327cc016800f0036001c3f6899900020314198804b002e02fc01d8056814b142c31285f880af189405f86b700ae068c0708e7a8097003c016816b0036001c3f680a5065e1f9435b8057056e0f7c5b3838b0386164c8f7804b08ae02e405a90871cd903168148a06814b00b4187801a80e742e45144071a46a035c441406d8ece041a027c6071cc500b601680da807728a42e88102805b27cc01d8311001e00ec1f7804f03b600643f68999133e2d244c38969163e4d047378a47068620fc302860711fe094c01686750f8a01c2027c00f149500ee06d804f1c12003c027803b07de27cc7378a4714960d0c4ee883f0df22c9c3038999133e181447f8b49130e25a458f82451afe01c4016404f93e6036c00783ef009e01b41a780071cde291c525834314fe2e344cc899f0c0e18145a48987010e2c7c9a08a2911fe336c016406d801e001c02b83430fd1013e00781128087003c00387ed13322d245b0899f130e39bc5258343156a2c7c0168050801f003c021802901a9010e06a800f0086013c17e806d0fca0c3401d89eb056e088492f81c123de18bc1c9404f861e013a021c0d513e6003c18c89c501b6003c17e837d005210c40d98043079e01cc10a8015018a1b2c05282b707be022c28583790cf648ac07383fb0aa902965238a0714922ad45148ebb071a18647708c6b13522d843f981271c7901ce06d82fd018a291c17e86cb07de001c3cb8073069e28a40f280a512723cb46c28b650ef60f3447f41e581c2188a039c7330c4e0bf421881b30d960a5c7538015079e001c75180570fd2281c15180731b0a2d94336866f145220f4451407389f2196c5a88027098247bc0394057933200045034043801e0bf418c80290086271436b805683c30e4480941979b0a097c6af417d8c4a2e4c86c83331a0a36920aec61913322d244b7881d0dce166469b41438ba22a520a0c4db07324192097c7550d96122c3138714824f176438d882282172a6c55d40e18a16118422b922b21820824070931d0aa9031e5a4896f103a1b9c2e685e480d31e0c7cc40659402282c0a789d480330004599400f81aa003c4f980db1432019400c8a290ba204f454a406581b627cc0078a19072e006409e8a290fda2a546c78999132e268c5bd85db11c621d41138b4307aa2ad454d80c1111a32344588d410285003e3cb89f301b6003c00c8a29027a04bc052899880b328ec85e8880801f036c4f98207001e006409e87ed1332000450383df056e142c359862506ae14742c98953065e407455590c08033081c05f800f81aa006402c800f040e18e43cb8a29148e27cc06d8a1913ba0e5c0a786a712f626644cf89a30bb2176c5a488e312d221d496a8b8f16860dc4832817d14ee1e043d4806880b303540e3800f0032016452389f31452036c50c8397027a1fb454a8d8f1332267c4d18b7b0bb2176c5a4896f12d221d46938b8f16860f440328eaf1492393c30c87f314762d7c7a288bf09fa2dfc377815d0359019606d8a2913e6286454a85d10a161fb44cb8bcf1332238c5a485db0bb217341cb8d8f040e18e43cb86dd00d6419469c80ed14ee08ac28e812d156a3ec455385fb0af20a947b94059838e291c4f98a2901b64f6450390fb14320944000834100ca24144cc822310b6031c3f64019801e081c3cb83ef00320d3c514813d0fda26644cf8997169225a45e78a4713e6036c55a8b6116ea2a6c05280591d5e29243f9898d028222146da841280b3189c3998058814b2cb42e88c2500dd01661ef82b7102601ac02c83811a721d7c37e851d024e20fa02cc06b1a72204c381870103c2083410784bf0752029201fc50b00d60a7c26084bf1776195200cc00f13e6036c5038001133204f43f6400f81aa00fc007854b040e18e43cb80070fda26644cf8969148e27cc06d8a1913ba2e3c5a680190d4e18643b88b29111e0e7201fc207001e00ec1f780070fda267c4b484630d92188c5238a4906ea2772007c9f3000e1fb44cc800f040e036c50c8b4900022a84503870d056e03142318151196e091c3e9810b107e210c3af83d1051a07fc69f80590b55003e4f980db040e1b2c01f82b7001e118c0f281970216393a007c6cb1026189c39986230bfe1174232848b001e430201fca070002266401f41bf9dc234dc0df8c2c842f00dc23b818684130f7c64d420780720352004c0090b190816004914c840300247284059801201620ffc00908a507f6004875c83ef002441641f5801212ca0f4c0090809079e00491de83bb0024a1441d9801239f20e8c0091c39073e0048786837b) (ReplayFast.packedGroup 6 0xc9c03c410b800228344ea8a090d5a0ab2083cb4b00e502ee00080bb02a2004c35e87e5000e1fb44cc8b490c161c340838cc50c4a008c6568ac919ee11ec9f9875f1f05041e3f286bd0c5a1dfc7aa8e75086a1ee43db82990a4e08bc86340e180021f9435e862d0efe3d547698e75086a0704239928501ba4f6c240847b0add02ee00980e100020abc06992dd0fda26645a480ff161602ea07fc00101fe034c0d186bd055e0c942c987e51902207c1c18103002e125410141038ef2000207fc0010d7a0abc19285930fca18b473a841d0c8211cc04e843e81c3004c00080bf0d7a001c070838315ea363c293870d19021dfc92b40e18002034c35e82af064a164c3f280bf0ef2027c439841d0063067c11b803081a70004157859d07250346518917100dd01f6000832700f903263f58b4b1b6d02ce00084630106163c767857301ba2ba429e80b2818714bc0f540ad940e292c50c8d651489024634c8a4a810f034405d407fa5620002032c0471381012609183a08027036c52380010092032406180130c72019403f838707a62c9c0488daf0d4e0bfc4f285d104ca0d34437407f941e1a8c59380d703e60f5407a4065940228847858a8a80af09d411581d480930324061804927f22d92024c0c90186004c02480651432021c02b87eb0fda053c34d80e100020664869807f25b9021e0008013018603240328a191406034c2e881992116434c365838300fe02b44374065800201240648013160e03fc0328057029e277202bc3d31332268c0438b4910ea43844658f2d00ae435486484dd1105019606480c32432283403289d5133e057435389690e3a1c6c3b980f481ff030c50c404980021e5c06180130c721b745e080ff1432034c024814f1e262762024c3d31332268c0438b4910ea438402488ca81a703240618a0300ca27542e8852f13322dec353897b19422cb41cc839b1e5a332c5c780f5110e0b0c26d88af0ac2034a07fce5b002503260648a4681fb000434d86a70d4610044f240c98186032499d40e18df63162064c0c302a2004c5238001000e1fb44cc8b490c164fcc386875f0ee2292431384f917821b24064409187a60242061c0db01c208d400080e102d6004c192802115e203ec31384f91ef2030c25c8701210a49a49888dcd09da4d5c16c40fb948e292c0e58a4881c3004c068800110ca02ea068c001055e0c946f78af108ca1d540678cb70a4e11e2057c0af01771b2406781a3002e17ac00080cf002e1b241928af515e2395c43b862908ae12848ba80bb0cc1033e00083250d920abc079861e815f000419282af0a3602ba062c92b13c900860008325055e00841dc91b521162ce2061c0250c4e13e47bc84b9239902ee3d88030815f37bc3aa8af10a9217a2036c0a910c201b2056c58b137902a63b390ec8027036c0098a4481232c9c3f589091332268c0438b4910ea43847708049a192137483240138026291a021c7eb1212010c4cc8087169233648708b650e523b7a009c0130d3e1fac308899f12d226644ac8b490246281c02780490535021e1e98dc6809328649ec8dc680731a5c34f861112d21ea41558d8117b2435405d80cf0091004e06d8a45148e281c009869f0fd626645968b4912b21844091899f12d23934016c13d14522ad401640138d3e1fac4cc895901fa35ac3088b490246267c4b4803919021c344d088a5000203f428d84f90c221a7c3d48e4d064a001c0278b5711220e4443e897b0b9a03fc07d80af000246cc4e280a9015a023c0488013060233c40e38086815f13e41e8928f108617ec34a4087834e3f6c67c81531ee5012e0078fe504b63f8a021c3870fd624244cc89a31b8e17645a4887519b2321c62c8b4304960fca01cc69f0fd626644ac86111692048c4cb8ca1103e481c1c8872f089622042a7863e8033000490982af064a00a400c8a448053000415784f9113a37149ed8cae803300041568a48801f0b04000c0d513e60064007814d00961abc09880c502c200040148f13132e2f3c0c181bd0072010c0578086809700640628161000200a40078f13132e2f3c4cf8871030606f40a681690072010c3358b4d16d62cfc0438891118602bc098827b03a6010c00080290072006406281bd030605840078f13132e2f3c04380af029a05a459f8b4d16d62244489887d056e0d3c4cc8b2d0c72045400886b7014206046fa81c50b9a13642c984510842012c77d40af856e1f9451f81bb21b23414234916c810f00040b48043025605c45908c588033003c00c80d1018a030c1cb80010052021c05788d0810f00e40218cb9147d01c659f807080330004014800f018a00644688b7b132e034404381030b0a067454d90f11575006600c850b056e038434d80c500861f940688001005200e4312800f147e06ec86c817d1a0a0c2c96e835f152a0e042e68c3b098a145437e82d882070314514408781a20e5c0008029001e28c48b88f13033a2a546c78999132e268c5bd85db11c62a6c43a82271686021a00cc0e1018a000401480390086003c00c86af246228fc3af829d02060064068800100524b743f690f1033a20fc5bd86051575040e000925081c3031400080290fd626645a480d101c22c7c1cb897b154213744cb8b7b021628a2070c00f000203441cb802912f61fac4cc8b491542137447189a310ea)))) (q (q (ReplayFast.packedGroup 6 0x25a44cc89590b0a14b401c8b490f7a025a018c105001200d406d8001001200640828255000e1fa4157830d0226037c03a899912de2d240688031097e13e43c4917f02220e0c04e412f820a002401a810500120c3400080830166163c89e81c90eae07d457a83b7222a0db41818b6f0a9104464d587e88073052c09f86110071025e0728b491536013c1758a5d012e2952082c105000249fc1e88fcd03761232082c001055e010c00c8009061a0414845835b0da206642008af51e3235dc9c18cf0820b006408940f98f0a148c3dd4019801203e400c8115015903e600c80f9001200d40698018820701bc51440f9862a000206ec9e1063a2872066c585067a030e18e89d88183271c18f8a1a8163272418f8a1c813705a418e81308033006404d80b08177011c51440b1801202b61e08a188067002417180b3000200241718ba90eae079c00392130066146c8d9409b800200640a882af00120c34003809b015a1a0c03f908b0332434c07987cd02ee4de408881b702920a4c09740af8d3e2912056c0010032291c9f980ad0ee229145e08a48815b1fa44cc8997179e267c4ac8611140e28a455a80398072413a04dc0190012017c2d74081863e271202fc2690001006606d801900be021c003921300671fa44cc899f12d22d245228a0703c200ca02fc001003221940e38007148e29145038611189e1a7c29a85fd209e267c4cb88431d761a5c155896907b60f64040401980be02bc02f8009006a017c90980070fd226644cb8bcf133e25a45a48019156a28a45238a45140e36043de809799b20a6a00cc0011692002428d801917521d5c3e6838315ea2b9c40f870d0cb607a202fc001000e00241868865148e29145038c4f0d3e26644cf8b4912d23364027829b0f7a28a400082af19ba152408282970dae117c2b8856b00be0b744ff81ed090e06cc9ed84b508861f4c2dc405f800204141578cdd0a92117c2b8868b096a16e43e987cb1ed6110c238843f251e2ee401b4043812e000201ac9dd06422712019c0f9148d002600480da805b1e3c296805080271c34061400d80021f946674009817600240f78013001a02fc05d8009006614d401a88d113322d24093802d103a1c3465d844501820cf46ac8a06806b00040198013001a02fc29a8009196a09942228243028500ce009800d0053000435b86250fca005c28e81c1032646e46c38366801b02ec0048013005200340198c81006a09540938ca0806b000415783270d8a0a7468a927b25ba0bb454f927d1b1d00ce006802901760024009803d04aa1fac4cc8b49024e3bba006c029017600240098033001a0cf496e8a07070e0a7412a80c8806700a4009803d006602ec00488d113322d2430540338176004c01e8255005200243869193006a4b742ca80330e3e4f342cb40338176002452a8a210066010a01ec001064e061201ac0010026054c31684f900520abc3f280bb00120ca414e841f11a24cfc67d899907da2d2404d81331dde0c1c2e681c10cad00a600980bb0012007412a87eb13322d24056401d80020abc19386c50b823454991927b037606143bc9099043204dc15a81e7205e02c200bc03500010026009801d002e002438680bb0002017c05f810711a1007600980bb001204d431680170e1a007412a87eb19421744014802c802f002405d8013007a0334000813500be1adc15781a50e1a1f9419289730b26037457881ab151a23444cc8b49103e0e0c09088f525ce005c843843e819b000400984f9019a1adc15780dd80020c940bf8cd0819b000405d800903fa13e4009862d007a1c343f28325003a09543f58ca1133217345a4881f070602740a7904d0a3a0b9c84985b925ce12fc21f409d80020c9415784f9019a0b7a01ec001001202ec00980bf0a3604d401ac4f9069100b60b88a0280130004009832502ba000400980bb013a002401a92dd0fda26645a48325055e2cb46db8383005a1b1408140319b6e281c5228a4b149206847e34009813a00d400980bf190200c400480010fca0abc192814f01ba1f7c04f8383007900c6000851b013a004c05f803501760c940a7815f04aa32bc06493db07061a8443984bb0061057e00082af1f9a3374258845f0a4215242794139800214740c59038813b0004009862d006a0c9400e802925ba027409c815d8d6e180c65d413981761fb436e80130cd609540ae8052813b000419282af0fca13e40a9928f087e0f940e1901d038200dc28e809d0272057a014c0130c5a00743f280bb017e09543f580d10051053e3f286aa81a3281c7858a4a8053146c0144035800202ec009833b012e1f94157859d19ea037c0a7803502ce03420b8cf0b1461059e00086b71976284433140d18002004c19d82af0176053c04b82550fd603244cc8b2d169200b6085838f14963b1c0164035806a004c3f280a101764a2c24e88d124521a6c4cc815301a205760ae8ca10ba23c2c501415d9e16464a0a9c4f90a1d053e000833b055e037c23a87e519ea025c05f913d0eae09541c183b7222a061c0644143824e0302095c0010c4a2b22006cc81001903063f68999165a2d242ad8ec8801b1fb46c7899919e62d2440e8d8f02021fb44cc899712de2d2400690e1071e2854027852d018217d43bb81f906a500365008a03001a2822093ca190ba209e208ac0010376) (q (ReplayFast.packedGroup 6 0x70c9144017805a023c03d8015000e0954048801680f700640f587e50176002407d850b00f602b6093851d01a60704082817306ca0c0a03dc00900321f9408d801d011e00b400a800704aa1fa44cc8b4900f6044440e8a4b020202b450c8a29156a2cfc1cc805080f71c3403d840882370fac0be408f8032007400a829c805b02cc0048019005a00540ce800702920e0c12a867f0b9a0802016c19d03d605740d083692775006600a801d0236001c04780f303c200643f4934113322cb44cf89871692277450c8a4b1cde28a418e83d521da00b208dc0b3011f00540894023811e0022007c00f0235000601180008407003c1b940e981d20002100c509000107fe339800083fb098c00041f988720002065c0cb000107d635a800083e71a1c00041ef8d1600020f6c47f000107ae2ce800083d30a1c00041e7899e00020f2cbc1000103ce079800083c309940004119823200020edc3ff0001075e179800083ab3edc00040f781ee00020e8cdd1000107263528000838b2bc400041b9980e0002090c121000106de24f8000836b003c45d41b385a600020d5c35b0001069e4398000834726d400041a1859e00020cfc5b5000106765d4800083370b6c0004199a7b600020c9c7570001027e04f8000831f4794000418b837200020c4c3470001061e1218000830b33740004181882200020bfc00f0cf905f6823800082ef09c40004171801e0e820b5cc970001059e805800082c716f4000415fa4f600020aed27f0001056e976800082a7003c9074149a11a00020a3cf190001050e2038000827b423c00041379eca000209ac00f111504ce4d38000825f2d04000412799a20002092ccb50001043644b800082172f1c0004107864a0002042c0850001020e0418000820b0b7c000410385ce000207ec2e1000103ee158800081eb0ebc00040ed874a000206fc2d7000103760cd800081a7064c00040cf83320002066c3390001030e193800081770ca400040b5867e0002057c0990a5a360204cca2d14b614b458b83c6802b002404c8014813b27743538a46813300040798aab08fd005600a80da80f3484c2e88a190baa276451580c3145a0bd45c780f480eb339c50d8a5114a60e640214015802a01d40008797001201e404c86bd0fca167404e40998142484c00380ba80f30004194801d00120ac404187571752269c1c1908d000e058c28480790b9a484c33f4075802a0004004832901321a6c90980750fca027632083eb208d026600080070652002415887e9133225645a480971492445c5224097801200cc024851c811f000428580830a36163c8d9856f0a8e152422a80270b7a063c2aa83ac802b005406d406f8156016200ac001002a00741348797014204f4514804700de24e429a8b651b0a17f46c08ebd04ae02bc0eb4015802a036a024c00100d60122025c0010316056a019c00900d603b401980388093084486f8635211a1cdc32d40158002007413486d7002a04f408a837d079214745148683003a1fa44cc8959133e25a45a48b7b006600e450c813b19ce292452285d9148e048c021c7a90bed00e600080090a1601ac64183d107d6210c01b85fb024900ce00087e913322d24004850b0706423433f8ca50e6e00a62e6847c803b00a4067801d0053010c004816b00020cec1d283df080e026420b814711da08241bb857f0a164104005896a80432cb45a4804a803b036c000800f0012010c0108797260a0e941f780a1069e034c90980070fd226644ac8b490206142c2dd806b03d204ec673801d0221008606d80010012010c19d83a507de0ac41ef840701a6484c0038021102602d455b8d71033e1a3417090311fb6501a010c00f0fd626644ac8b4900120d3c640813b19ce363c00eca4512ea0404024401981fa027452e4017820e1fa2004c08f00720024010801d002e00cc0618019012e026c06680dd0d5e275c1e98c5b16ca00a206ec52d0fd226644cb8b49179e0bc2047c01d00420024500831d13a900e6000800900420074171801701e600cc0618019012e026c06e809d0ece03343f48b8d1332267c30386051692261c1758fb3015221044bb8a00802f002400c8021003a00e412a80330186025c04d830d019a1fa42968999132e2c5c5a48bcf1dde049c6c0808f05d6005a061c0c31429023e00087e5055e14ac28e81c106060c1c84c826b011e30cc62f409794420c744f240398136073c18e88de80670024010801d05c602cc0008009004200741718083055e0c344d380010012008400e82e317521d5c11e8149021a079c04182af01360c342c78ca30ae612442c98032803b00040048039012e00741868199055e3c6400c82d30c4e33c45208c26812f002401080390032013c186818503dd0076000835b0012008401c8019003a013e0e7831f03a100e60108019053a0004132804f0032080407280390311013e1378000806b1a8c93c403193b20c844e040218012041401a80db00020abc004830d0042037c27a81050032292c1988007025e1fa44cc8a071692013c5144021800200c40798105003205ac0108af1000e292c04e87e9012e281c07d8f791e16034627c81b4812f13d404b409d81fa49e204bc007003204bc3f4899916924d0450383db05d628a2027c04f05d5005e00082af00120c3400b810a80733c444cb8bcf133e) (ReplayFast.packedGroup 6 0x5600480031026046400e40038006006464080150022005c00f82e3004600843f782bf1b1e26644cf85d50bae0e644b48881005602ac52d401f802e000c1f7801919ce3204004834f0fd204444cc8959169225bc09d85d50bae016a00bc0030032291c00885890bfa078a001c01f000629bc00a801105c61fbc4cc8959003229245228017188228a200bc01500220b8c3f7899f12d22dec640811100420e646738a491452010c52340038012142c00c8ce719020054008834f0a96146c00b801f05c61fbc15f8111133204044ac8b4900420e6401986450c8e25d44428889122600dc0bc844f000604d4213403399ce32045288a532602024c69b4021802a00441718a1b0fde26644ac8b4919ce320400a8009069e0afc088812312ea04040b840178a3600646738c81002a00442c1801f05c6005c522401f8012142c00f40198032044a00fc0150039006636e80150022006496e801f0a6a1fa400d80211332265c4e08a2b145a27641f78d6b00f207ea010c01125ba00241a787e90036267c4cb89c1145627e45168969179e1ea48a0808c803f0024024851d0022006496e803280330024409801f002a008400c8a468057332c14d40198032005400882e3233a26644cf8969121a0024015897b0706032a015c9590bae29144ee8b4d11ce0a6a010c81301f6146c033806b0292063c1bd8ae7020a0bbc0fa401f802a0024409801d81da082457381a6803714bc2e88009069e1fa4010867f197e26641cd8399165a2d244868fe3103a136c00f8869124622bc7dd84250035005600a81c7002200fc0158c8119ce00743cb8071009e00d40e787eb01923284631839b073226644cb85d902fe25645a481590a9e225200ec02b19ce320401f8015038e004496e87e9022226644cf8b7b12b22d244b7896902760074080805f0ba217641cc801f124601d4022864508962f9c19584a902ae05fa022c03f00563204008801525ba04440e387e91332007402f8b49027617644cb899f12d22dec03a811d169a0262015c113007e005436e81c70f2e007403d801125ba1fa44cc899f12d224345a48b2d00120d3c00c85350ba23f8c7f28a4700ca43f41cc855b103a018426d858720ca007c43480050cee3e5c49188af00561404022407b8186005400892dd027200ca00ec01113822854515801d145901162558044807f005400883ef14524b7401f805f99ce3204004834f0fd204444cc8959169225bc09d85db0bb2016a01fc011002a4b7451483ef004200fc08940218fd226645a485d10042207201fc00900220334076813900d600fc8ae81a280b705c4091821f14a2294c9808ef480971734650403b90260f8410781b8804314bc2e88009069e1fa433f8cbf133208b426d8020806f328440f81010a96048c1018647110a05fc4898005089d005600a80c3001203ec0038037022205d41c18104806f001c3f4899912b236cc522403594aa29440e58a528047339c0088a532602030404a401799421fac2e68999017a15aa00ac699038e0044004834f002a005c4e68a5d14aa41fc3f489970076007618f811c802f0054008801d002e020400cc011137e16243f4899f132e25a45e78018803b291c00a87eb133e25a44cb8bcf002e00640e3811d148900660088009069e26fc50d8a1d1e5a45042c4808c802f3204004816b10261c3400880fb01da033407b818503b607fc0f981ef08b212dc24b84431a0a0ae42dd401599021c340e380110012005452e8a55002e013c08e8a20802f146c40980fb01da033407b81850302076c0f9854903de03444af812d08b2376a00ac51b0012204c00880fb02d6019c0358149030a009c1bd80850a8e045a008c00901f6005400b814d002206a401a86af003204c2008c017003a00540048083002207b4079802301361fac4cf8987035e07640ee87e502da046c39e803680470784008c0bb002e007400a800901f600442fe802302c2023c421820501360f443f28e2f11e5008e00e8015002e04fc041814d032601ec02f81750362026c6314011802e04fc0418015029a00740b480a1004606f40bd81831332267c4cb8b1712b225bc4c3887112d2016c59f8b4d112221f4461804b013604c40d7827b032a00440e9404b817600240e3804b015a1f940dd811b17f6085c07540ad8106005c00a81d90296447421b81550359020e05d8017002a002407d8083016602b40bd81830bfa265c1028843179e1f940f840ad802e020c059816101e600240f680bb002a053400e816901f6142c05a809b02621fac4cf8997130e2cfc54d8b4d10d624a406287e50159031600b84cb002a053400e816903b2147c7b140b583c2020a047c017002a17f4102884307a20572041c017002a102403d8161027e053400e81690142020c04d81310fd609ec4cf899710e22cfc0de818315362d34448888d10fa2dc42058643002210ca041c017002a102403d8161027e053400e8169038e06f40bd8183133e265c4b48a9b169a2cfc448888d11862dc4205863d053a22540ec814b023e447203dc009102602ec00e80fb0106067407a802300be04cc65c81f680bf007402f400f801e276201bc813204a4a2c6b4803680e328b40e58a2e806b005407281e1006a0312016cccb00e1006605a81d4802f005c03d800900321f9408d80bb01f62d946c283d10ebe))) (q (q (ReplayFast.packedGroup 6 0x5c00887eb0006001c0c3899916922cb431c87970056038c00f8023145d00ae0158a14805b038c3f58999169200b4531801f8156016451d901e803300cc00b83ef004a007c002c01901ae1fac4cf898713322d24004834f000a355c6558763020200ba00cc019146100163f5899916920044004834f14c6272c51780d71fca001485c4037801203b400887e5020e050c090815b13762d9a00fc025000e000c00b86b3025600240768625002203ec08383df0242056c9678144801703ec58580ed0fca041c1ef81430242069c00f8b670386034c93592e7042a10541bb8129001500ce0038017000600cc01ac00901f6142c31287e5024e147406981c102e6082c35b8fd68067000c00480218d66142c31280fb024e147406981c118ba2bcc01081df01ea34141bd402fa1da05c2002c00502a5005e00180070dba00440c3866b002e00a401780330062014a019c7eb13322d245968009069e035c0168a151fca06d485c402d81c600b2018c0010fca1894359877f0426188c23d868e805f0054003402da1e200b2014c0091026049c28e81c102ed005e00380091026005a012c007017e000a011c5d11fca42e40a081cc803300441a68018800f001c01180250b0a1fac4cc854b132e2d24004898120ce2a6c5ba85fd0a16006c0078029005e25dc8788a62804b000c01880230fd62664003899716920094014c585143a297487e8a9b16ea2d3459f90f1110500963f58999133e25a44c38b49004a43f45c78a4b1f6602a43b3810f164d00962c287eb13322cb44cf8987169200241a78e97144221043c78b7500d9008e00380230052000c00490671d6617ec6c280250a36142c07681430242069c0e285bb01a601342858549096a15d2011ca29148e001c001803114321fac4d18875133e261c4cc8b490006292c054876700462dac0d580b913b900c6004812f001900a60388a30801f287450f81cb1441001e0148007001e16143f589990a96265c5e78b4900120d3c0188033015e00be3f58c0313322d2487e899f12d2186477087a907ae00ba019c7eb13322d2487e80110b0a152c4d18875132e2f3c4cf8871000618e44e58a5b171e3aec2968b751b0201444468399191a243c088870d21920f4401989e300ae029c0518bdb1f7211ac22840338022002407d80cf0186042c0a383048063267c4b48a1d143e3aec0df4029800e16143f58999165a2d2401890fd005217447f290b9148e3cb466581cd045a2e3c44684db110100a600187330012204c31380690092147401c8383029200a433f4031801e2862017c88d152e28ec6508d8f0bb20fa2015c54b0022349400c4007800e28a2012ca190116291c77f8024800f001c045851b000e003c50c8a47004b1fac004850b133e25a44cc896f069e2e3c7278a491d5e2d3475d85fb0c3230b412280c7005e21ac38e88d312460932011c0111389007e01280dd0279007606786cb03f215943aa808502c5001e0038a28803700240768011068a048200cc7eb13322d245968009069e17442978fe5008e32840e684bd09b6054a007c009000604bc043400d801200ec40980ed0022069c08383df0b7603bc80e8300800f396c00140058a5e162c215400381b60044002800725ba1fa44cc8b49001a006409d80030ba2003a001c0110006001c96e87e900320014006899f130e00242858017149228644ee8a4514961d8c5eb4019801a0014008800725ba1b7400c801b001f00c4515800f1461006600380050012004400192dd012204441c18108802f002407680110fca041c5f1400d8022000c002800725ba1fa44cc8b490022002407d80c30fca057c0ae807d203a0fac8de92e7007a36dc1c1810302ce07f2003c003000e00343f2801c801b001c006801719020014001866b002200241a782e30fd632840648999132e175c2ea895900320e644408011005a02ac83f80b6803b004400480ed020e069c1ef8b6715ce0aea003c0171902000c008800901f6030c3f2815f02ba01f41f591bd033203f41c180070221003600b801f0012142c64080030022007400682e30095007e00180170012146c28580c3001a4eec04f85490291005e0018015801203ec409862d00221f940f482110382053c03b806301be1212002c011002a005c640801f25ba1fa40888999169204ec08080050baa28642e88399145e02ac44040058022005c640801f25ba04443f48999169204ec0808959132e25bc004834f1492291400290bf0c26373c078817912ea05c4440891b169a312c7e28b1711ee1b9a002c1011902292452290bf0c2608a44ba888102fe246c0028157095100664eb8a1b0032287a00fc01719020054008801f05c6328401187eb13322d2440f810112b229144ee8a49143203c40374023802e320400a8011003e0b8c65085cd00060024006c51b0a161f9400681c903a218bc2aa8230803f005408a8002802f1e5c001866b00221b7400b92dd0fd2265c05b8011002e4b7404b4017800600540a880e0802b0054008800325ba1fa44cc8b4901fd00560018015002e32041f78009069e001c3f48111133225645a4813b0202007c00a8003002e0024285801c8043039c35e9209011240342398554803f17544ee8a45149200660788170802f0024076801101f61afc06680f7030a060414b818b013e03e41f182b90289) (ReplayFast.packedGroup 4 0x5e0058017000e00a401a40158016001c00a80368033005c00a8001117a000a00bc0010022002c0038015006e0b8c0c3800900621fb44cc8b4900421f94001869b0256189407d8aab0c8210740a4802707d603640a281910e1a01ca00ac00d001700046f9800280030004005400f8012033c0038189024a13bc0b180fb03aa000c34d818d0335003605f80068017002c020800280030004003400b80160024814800680170454003c0030686001c04e8002800f001c0db8008800f1a0c00140058fca00440b281610b1600240cb80208007036c0018011001203ec002830d000e002c0ea803705c5002e00380050006004400580b105c6003c00680030c4e06ca007c003061a002407d801105c6033c0a3807f03ca33c4803832a801b0cac00781cb063e2732005c30d0022056c00480fb01da04bc07e81430036424c3e592e703cd001e002830d0006004400480fb000e005c00681d505c60054005400d800a000c0088019000a005c0038003001204bc0068652802f000c004801d014a005a00ec003002200660d582e2802f0024285830d002203b4097810d07be16ec104800d203a197402a4007800a0c340018011001203ec00e82e3028603b43aa80fd033e32da002c0030022001c0c380170066009400c802d0009006601280190066)) (q (ReplayFast.packedGroup 2 0x4c409b812f019e049400684ef03ae058c222845702c2052402e800f0fda06944cc80e9165a2c042854005802200040b2801502d20c7c003800b030e00343f68997179e0012005c015000e0004001811502dd000600380030d360044000800b030e189400c801505c61fb44cc8b2d1692005c2e880131039) (ReplayFast.packedGroup 0 0x1aa002400880030d36001c0008005029a06a435781870c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h43 h48 h58 h59 h61 h63 h64 h91 h100 h107 h112 h122 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3099 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z4077,Z1032,Z1032⟩,Z1619,(R u63 Z2396 63)⟩,⟨⟨Z460,Z3372,Z460,Z460⟩,(R Z1187 u8 8),(R u100 Z1830 100),Z2626⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1369 91),(R u7 Z1976 7),Z2747⟩,⟨⟨Z860,Z3826,Z860,Z860⟩,Z1480,(R (R u43 Z2196 43) u59 59),Z2835⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4098,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R u57 Z2506 57)⟩,⟨⟨Z527,Z3417,Z527,Z527⟩,Z1216,(R u100 Z1851 100),Z2651⟩,⟨⟨(R u7 Z700 7),Z3668,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R u100 Z2038 100),Z2765⟩,⟨⟨(R Z895 u66 66),Z3863,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1502,(R Z2299 u61 61),Z2887⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2551⟩,⟨⟨Z574,Z3500,Z574,Z574⟩,Z1269,Z1895,(R u100 Z2681 100)⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,Z1416,(R u121 Z2098 121),Z2787⟩,⟨⟨(R u91 Z939 91),Z4021,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1525,Z2323,Z2911⟩⟩,⟨⟨⟨Z425,Z3320,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1731 100),(R Z2588 u122 122)⟩,⟨⟨Z616,Z3563,Z616,Z616⟩,(R Z1318 u122 122),(R u70 Z1938 70),Z2707⟩,⟨⟨(R u1 Z811 1),Z3783,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),(R Z2142 u58 58),Z2807⟩,⟨⟨Z984,Z4042,Z984,Z984⟩,Z1562,(R Z2355 u48 48),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1624,(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨(R Z469 u66 66),Z3378,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1193,(R u100 Z1836 100),Z2636⟩,⟨⟨(R u70 Z668 70),Z3619,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1373 91),(R u71 Z1991 71),Z2751⟩,⟨⟨Z872,Z3830,Z872,Z872⟩,Z1486,(R u43 Z2233 43),Z2844⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3192,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),(R (R Z4115 u48 48) u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R u121 Z2522 121)⟩,⟨⟨Z550,Z3441,Z550,Z550⟩,(R u57 Z1234 57),(R Z1874 u5 5),Z2658⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1404 91),(R (R Z2061 u72 72) u112 112),Z2770⟩,⟨⟨Z902,Z3873,Z902,Z902⟩,Z1510,Z2304,Z2892⟩⟩,⟨⟨⟨Z391,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z391,Z391⟩,⟨(R u7 Z1118 7),(R (R Z4142 u48 48) u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R Z2565 u58 58)⟩,⟨⟨Z579,Z3510,Z579,Z579⟩,Z1275,(R Z1904 u69 69),(R u100 Z2685 100)⟩,⟨⟨Z777,Z3742,Z777,Z777⟩,Z1420,(R Z2112 u107 107),Z2792⟩,⟨⟨Z955,Z4026,Z955,Z955⟩,Z1530,Z2327,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z434,Z3327,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4162,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R Z2593 u122 122)⟩,⟨⟨Z625,Z3570,Z625,Z625⟩,(R u91 Z1350 91),(R u70 Z1946 70),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3789,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1458,Z2161,Z2812⟩,⟨⟨Z995,Z4046,Z995,Z995⟩,(R u91 Z1571 91),Z2363,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u121 Z3148 121),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1048,Z4087,Z1048,Z1048⟩,Z1629,(R u57 Z2490 57)⟩,⟨⟨(R u43 Z478 43),Z3385,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1200,(R u100 Z1841 100),Z2642⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,(R u71 Z1999 71),Z2755⟩,⟨⟨Z878,Z3839,Z878,Z878⟩,Z1491,Z2265,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3204,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4119,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨Z556,Z3469,Z556,Z556⟩,(R u121 Z1249 121),Z1880,(R Z2673 u36 36)⟩,⟨⟨(R u71 Z723 71),Z3712,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1408 91),(R u57 Z2072 57),Z2778⟩,⟨⟨Z925,Z3877,Z925,Z925⟩,Z1514,Z2309,Z2901⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3308,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1716 u2 2) u36 36),Z2570⟩,⟨⟨Z599,Z3521,Z599,Z599⟩,(R Z1293 u58 58),(R u6 Z1915 6),(R u100 Z2689 100)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3756,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1430,Z2124,Z2797⟩,⟨⟨Z975,Z4030,Z975,Z975⟩,Z1534,Z2335,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3335,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1170,(R u100 Z1773 100),Z2606⟩,⟨⟨Z633,Z3591,Z633,Z633⟩,(R u91 Z1356 91),(R u70 Z1951 70),Z2728⟩,⟨⟨(R u65 Z837 65),Z3805,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,(R Z2168 u122 122),(R u63 Z2817 63)⟩,⟨⟨Z1001,Z4054,Z1001,Z1001⟩,Z1589,(R Z2376 u112 112),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3158,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1056 u69 69),(R (R Z4094 u48 48) u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,(R u57 Z2499 57)⟩,⟨⟨(R u91 Z503 91),Z3410,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1210 u72 72),(R u100 Z1847 100),Z2646⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,Z1391,(R u71 Z2004 71),Z2760⟩,⟨⟨Z886,Z3859,Z886,Z886⟩,Z1496,Z2278,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z368,(R Z3209 u122 122),Z368,Z368⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z560,Z3489,Z560,Z560⟩,(R u121 (R u91 Z1257 91) 121),Z1886,Z2677⟩,⟨⟨(R u71 Z730 71),Z3718,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,(R u57 (R u43 Z2080 43) 57),Z2783⟩,⟨⟨Z931,Z4015,Z931,Z931⟩,Z1519,Z2315,Z2907⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3315 u112 112) u127 127),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2579⟩,⟨⟨Z609,Z3548,Z609,Z609⟩,Z1307,(R u6 Z1923 6),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z800 1),Z3776,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1440,Z2135,Z2803⟩,⟨⟨Z979,Z4037,Z979,Z979⟩,(R u63 Z1549 63),Z2346,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z453,Z3351,Z453,Z453⟩,Z1178,(R (R Z1798 u67 67) u107 107),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3603,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1365 91),(R u7 Z1967 7),Z2736⟩,⟨⟨Z849,Z3816,Z849,Z849⟩,Z1476,(R (R u43 Z2191 43) u59 59),(R u63 Z2823 63)⟩,⟨⟨Z1019,Z4058,Z1019,Z1019⟩,(R Z1613 u64 64),(R Z2381 u112 112),Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3100 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1034,Z4079,Z1034,Z1034⟩,Z1620,(R u63 Z2398 63)⟩,⟨⟨Z463,Z3373,Z463,Z463⟩,(R Z1189 u8 8),(R u100 Z1832 100),Z2627⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1370 91),(R u7 Z1977 7),Z2748⟩,⟨⟨Z863,Z3827,Z863,Z863⟩,Z1481,Z2223,Z2836⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3183 u58 58) u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2511⟩,⟨⟨Z532,Z3427,Z532,Z532⟩,(R u57 Z1223 57),Z1852,Z2652⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1400 u27 27),Z2040,Z2766⟩,⟨⟨(R Z896 u66 66),Z3864,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1505,(R Z2301 u61 61),Z2888⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,Z1687,Z2560⟩,⟨⟨Z575,Z3501,Z575,Z575⟩,Z1270,(R Z1900 u69 69),Z2682⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3735,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1417,(R u121 Z2100 121),Z2788⟩,⟨⟨(R u91 Z942 91),Z4023,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1526,Z2324,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z428,Z3321,Z428,Z428⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1733 100),(R Z2589 u122 122)⟩,⟨⟨Z618,Z3564,Z618,Z618⟩,(R Z1319 u122 122),(R u70 Z1940 70),Z2712⟩,⟨⟨(R u65 Z821 65),Z3784,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1455,Z2150,(R u63 Z2808 63)⟩,⟨⟨Z986,Z4043,Z986,Z986⟩,Z1563,Z2360,(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3136 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,Z1626,(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨(R Z472 u66 66),Z3380,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1194,(R u100 Z1837 100),Z2637⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1374 91),(R u71 Z1993 71),Z2752⟩,⟨⟨Z873,Z3833,Z873,Z873⟩,Z1487,Z2239,Z2845⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3198,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R u121 Z2523 121)⟩,⟨⟨Z551,Z3443,Z551,Z551⟩,(R u57 Z1235 57),(R Z1875 u5 5),Z2660⟩,⟨⟨(R u71 Z717 71),Z3707,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1405 91),Z2064,Z2771⟩,⟨⟨Z905,Z3874,Z905,Z905⟩,Z1511,Z2305,Z2893⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3301,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),(R (R Z4143 u48 48) u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R Z2566 u58 58)⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,Z1277,Z1905,Z2686⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3743,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1421,Z2117,Z2793⟩,⟨⟨Z956,Z4027,Z956,Z956⟩,Z1531,Z2328,(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z437,Z3328,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4163,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u43 Z1760 43),Z2594⟩,⟨⟨(R Z627 u69 69),Z3582,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1353 91),(R u70 Z1947 70),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3793,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1459,(R Z2164 u122 122),Z2813⟩,⟨⟨Z998,Z4049,Z998,Z998⟩,(R u91 Z1572 91),Z2365,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u121 Z3149 121),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,(R u57 Z2493 57)⟩,⟨⟨(R u43 Z481 43),Z3386,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1202,(R u100 Z1842 100),Z2643⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,(R u71 Z2000 71),Z2757⟩,⟨⟨Z880,Z3840,Z880,Z880⟩,Z1492,(R u100 Z2269 100),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3205 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨Z557,Z3470,Z557,Z557⟩,(R u121 Z1251 121),Z1881,Z2674⟩,⟨⟨(R u71 Z726 71),Z3713,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1409 91),(R u57 Z2074 57),Z2780⟩,⟨⟨(R u91 Z926 91),Z3878,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1516,Z2311,Z2903⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3311 u112 112) u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1720 100),Z2571⟩,⟨⟨(R Z601 u5 5),Z3524,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1294 u58 58),(R u6 Z1918 6),(R u100 Z2690 100)⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,Z1431,Z2126,Z2800⟩,⟨⟨Z976,Z4032,Z976,Z976⟩,(R u63 Z1538 63),Z2336,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z448,Z3337,Z448,Z448⟩,Z1172,(R u100 Z1775 100),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3593,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1357 91),Z1952,Z2729⟩,⟨⟨Z840,Z3806,Z840,Z840⟩,Z1468,(R Z2169 u122 122),Z2819⟩,⟨⟨Z1002,(R (R Z4055 u48 48) u112 112),Z1002,Z1002⟩,(R Z1609 u64 64),(R Z2377 u112 112),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3178,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,Z1637,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z506 91),Z3412,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1212 u72 72),(R u100 Z1848 100),Z2647⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,Z2005,Z2761⟩,⟨⟨Z889,Z3860,Z889,Z889⟩,Z1497,Z2280,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3210 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2545⟩,⟨⟨Z566,Z3491,Z566,Z566⟩,(R u121 (R u91 Z1258 91) 121),Z1889,Z2678⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,(R u57 Z2081 57),Z2784⟩,⟨⟨(R u91 Z933 91),Z4016,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1520,Z2317,Z2908⟩⟩,⟨⟨⟨Z417,Z3317,Z417,Z417⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2580⟩,⟨⟨Z610,Z3550,Z610,Z610⟩,Z1309,(R u6 Z1924 6),Z2695⟩,⟨⟨(R u1 Z802 1),Z3778,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1450 u61 61),(R Z2138 u58 58),Z2804⟩,⟨⟨Z980,Z4039,Z980,Z980⟩,(R u63 Z1550 63),Z2348,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z454,Z3352,Z454,Z454⟩,Z1181,(R u100 Z1826 100),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3606,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1366 91),(R u7 Z1968 7),Z2738⟩,⟨⟨Z854,Z3817,Z854,Z854⟩,Z1477,(R (R u43 Z2193 43) u59 59),(R u63 Z2824 63)⟩,⟨⟨Z1022,Z4059,Z1022,Z1022⟩,Z1616,Z2382,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3101 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,Z1622,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z466,Z3375,Z466,Z466⟩,Z1190,(R u100 Z1833 100),Z2629⟩,⟨⟨(R u70 Z664 70),Z3615,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1371 91),(R u7 Z1978 7),Z2749⟩,⟨⟨(R Z866 u2 2),Z3828,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1482,(R u43 Z2226 43),Z2838⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3184 u58 58) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4100,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u121 Z2516 121)⟩,⟨⟨Z534,Z3437,Z534,Z534⟩,(R u57 Z1225 57),Z1866,Z2654⟩,⟨⟨(R u7 Z703 7),Z3689,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1402 91),(R u100 Z2043 100),Z2767⟩,⟨⟨(R Z897 u66 66),Z3866,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1508,(R Z2302 u61 61),Z2889⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,(R (R Z4140 u48 48) u112 112),Z1110,Z1110⟩,Z1693,(R Z2562 u58 58)⟩,⟨⟨Z577,Z3505,Z577,Z577⟩,Z1271,(R Z1901 u69 69),(R u100 Z2683 100)⟩,⟨⟨Z768,Z3737,Z768,Z768⟩,Z1418,(R u121 Z2107 121),Z2790⟩,⟨⟨(R Z947 u67 67),(R (R Z4024 u48 48) u112 112),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1528,Z2325,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z431,Z3323,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,(R Z2591 u122 122)⟩,⟨⟨Z619,Z3566,Z619,Z619⟩,(R Z1320 u122 122),(R u70 Z1941 70),Z2713⟩,⟨⟨(R u65 Z824 65),Z3786,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1456,Z2154,Z2810⟩,⟨⟨Z988,Z4044,Z988,Z988⟩,(R u91 Z1565 91),Z2361,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3137 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,Z1627,(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨(R Z473 u66 66),Z3382,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1196,(R u100 Z1839 100),Z2639⟩,⟨⟨(R u70 Z673 70),Z3627,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u71 Z1994 71),Z2753⟩,⟨⟨Z875,Z3835,Z875,Z875⟩,Z1488,(R u100 Z2263 100),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3199,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),Z4117,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),(R u121 Z2525 121)⟩,⟨⟨Z553,Z3445,Z553,Z553⟩,(R Z1237 u27 27),(R Z1876 u5 5),Z2662⟩,⟨⟨(R u71 Z720 71),Z3708,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1406 91),(R u57 (R u43 Z2067 43) 57),Z2776⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3875,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1512,Z2306,Z2896⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3303,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),(R (R Z4144 u48 48) u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,(R Z2567 u58 58)⟩,⟨⟨Z586,Z3517,Z586,Z586⟩,(R Z1291 u58 58),(R u6 Z1912 6),(R u100 Z2687 100)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3746,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1427,Z2121,Z2794⟩,⟨⟨Z962,Z4028,Z962,Z962⟩,Z1532,Z2329,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z440,Z3331,Z440,Z440⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,(R u43 Z1763 43),Z2595⟩,⟨⟨(R Z628 u69 69),Z3583,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1354 91),(R u70 Z1949 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z832 65),Z3801,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1460,(R Z2166 u122 122),(R u63 Z2814 63)⟩,⟨⟨Z999,Z4050,Z999,Z999⟩,(R Z1584 u127 127),Z2372,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R u121 Z3150 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R u57 Z2496 57)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3388,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1204,(R u100 Z1843 100),Z2644⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,(R u71 Z2002 71),Z2758⟩,⟨⟨Z882,Z3854,Z882,Z882⟩,Z1493,(R (R Z2272 u107 107) u112 112),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3206 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),(R u121 Z2532 121)⟩,⟨⟨Z558,Z3472,Z558,Z558⟩,(R u121 Z1252 121),Z1883,Z2675⟩,⟨⟨(R u71 Z727 71),Z3715,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1410 91),(R u57 (R u43 Z2076 43) 57),Z2781⟩,⟨⟨Z928,Z3879,Z928,Z928⟩,Z1517,Z2312,Z2905⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z3313 u112 112) u127 127),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1721 100),Z2574⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1295 u58 58),(R u6 Z1920 6),Z2691⟩,⟨⟨(R u1 Z795 1),Z3771,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1433,Z2128,Z2801⟩,⟨⟨Z977,Z4034,Z977,Z977⟩,(R u63 Z1543 63),Z2337,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z450,Z3339,Z450,Z450⟩,Z1174,(R u100 Z1778 100),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1358 91),Z1958,Z2730⟩,⟨⟨Z845,Z3810,Z845,Z845⟩,Z1471,(R u43 Z2175 43),(R u63 Z2820 63)⟩,⟨⟨Z1003,Z4056,Z1003,Z1003⟩,(R Z1610 u64 64),(R Z2378 u112 112),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4096,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u57 Z2503 57)⟩,⟨⟨(R u91 Z512 91),Z3413,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1213 u72 72),(R u100 Z1849 100),Z2648⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1393,Z2011,Z2762⟩,⟨⟨(R Z892 u66 66),Z3861,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,Z2283,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u63 Z3231 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2547⟩,⟨⟨Z567,Z3495,Z567,Z567⟩,(R u121 Z1260 121),Z1890,(R u100 Z2679 100)⟩,⟨⟨Z735,Z3721,Z735,Z735⟩,Z1414,(R u57 Z2083 57),Z2785⟩,⟨⟨(R u91 Z935 91),Z4018,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1522,Z2318,Z2909⟩⟩,⟨⟨⟨Z421,Z3318,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2583⟩,⟨⟨Z612,Z3555,Z612,Z612⟩,Z1312,(R u6 Z1925 6),Z2700⟩,⟨⟨(R u1 Z804 1),Z3780,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1451 u61 61),(R Z2140 u58 58),Z2805⟩,⟨⟨Z981,(R (R Z4040 u48 48) u112 112),Z981,Z981⟩,(R Z1555 u27 27),(R Z2351 u48 48),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z457,Z3353,Z457,Z457⟩,(R Z1184 u8 8),(R u100 Z1827 100),Z2624⟩,⟨⟨(R u6 Z650 6),Z3608,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1367 91),(R u7 Z1973 7),Z2742⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,Z1478,(R (R u43 Z2194 43) u59 59),Z2829⟩,⟨⟨(R Z1025 u5 5),Z4060,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,(R u63 (R u43 Z2394 43) 63),Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3102 u122 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1037,(R (R Z4082 u48 48) u112 112),Z1037,Z1037⟩,Z1623,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R Z468 u66 66),Z3376,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1191,(R u100 Z1834 100),Z2632⟩,⟨⟨(R u70 Z667 70),Z3616,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1372 91),(R u71 Z1988 71),Z2750⟩,⟨⟨(R Z868 u2 2),Z3829,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1485,(R u43 Z2227 43),Z2839⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3186,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u121 Z2519 121)⟩,⟨⟨Z538,Z3439,Z538,Z538⟩,(R u57 Z1226 57),Z1869,Z2656⟩,⟨⟨(R u7 Z706 7),Z3690,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1403 91),(R u100 Z2049 100),Z2768⟩,⟨⟨Z898,Z3868,Z898,Z898⟩,Z1509,Z2303,Z2890⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),(R (R Z4141 u48 48) u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,(R Z2563 u58 58)⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,Z1274,(R Z1902 u69 69),Z2684⟩,⟨⟨Z771,Z3739,Z771,Z771⟩,Z1419,(R u121 Z2109 121),Z2791⟩,⟨⟨Z951,Z4025,Z951,Z951⟩,Z1529,Z2326,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z433,Z3325,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1744 u66 66),(R Z2592 u122 122)⟩,⟨⟨Z622,Z3569,Z622,Z622⟩,(R Z1321 u122 122),(R u70 Z1944 70),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3787,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1457,Z2156,(R u63 Z2811 63)⟩,⟨⟨Z990,Z4045,Z990,Z990⟩,(R u91 Z1566 91),Z2362,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z3138 121),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1045,Z4086,Z1045,Z1045⟩,Z1628,Z2488⟩,⟨⟨Z474,Z3384,Z474,Z474⟩,Z1198,(R u100 Z1840 100),Z2641⟩,⟨⟨(R u70 Z674 70),Z3632,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,(R u71 Z1997 71),Z2754⟩,⟨⟨Z876,Z3837,Z876,Z876⟩,Z1490,(R u100 Z2264 100),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3200,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1086 70),Z4118,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1661,(R u121 Z2528 121)⟩,⟨⟨Z554,Z3446,Z554,Z554⟩,(R u121 (R u91 Z1246 91) 121),Z1879,Z2665⟩,⟨⟨(R u71 Z721 71),Z3710,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1407 91),(R u57 Z2070 57),Z2777⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3876,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1513,Z2307,Z2899⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3305,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1124 7),(R (R Z4145 u48 48) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1715 u2 2) u36 36),Z2568⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,(R Z1292 u58 58),(R u6 Z1914 6),Z2688⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3749,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1428,Z2122,Z2796⟩,⟨⟨Z973,Z4029,Z973,Z973⟩,Z1533,Z2334,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3333,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1163,(R (R Z1769 u3 3) u36 36),Z2600⟩,⟨⟨(R Z631 u69 69),Z3589,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1355 91),(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z834 65),Z3803,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1462,(R Z2167 u122 122),(R u63 Z2815 63)⟩,⟨⟨Z1000,Z4052,Z1000,Z1000⟩,Z1587,Z2374,(R (R Z3076 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z3155 u127 127),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1054 u69 69),Z4093,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,(R u57 Z2497 57)⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,Z1207,(R u100 Z1846 100),Z2645⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,Z1390,(R u71 Z2003 71),Z2759⟩,⟨⟨Z884,Z3858,Z884,Z884⟩,Z1494,Z2276,Z2859⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3207 u122 122),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1095 70),(R (R Z4132 u48 48) u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2537⟩,⟨⟨Z559,Z3488,Z559,Z559⟩,(R u121 (R u91 Z1255 91) 121),Z1884,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z729 71),Z3716,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1411 91),(R u57 (R u43 Z2078 43) 57),Z2782⟩,⟨⟨(R u91 Z929 91),Z3881,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1518,Z2313,Z2906⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3314 u112 112) u127 127),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1722 100),Z2577⟩,⟨⟨Z607,Z3547,Z607,Z607⟩,Z1306,(R u6 Z1921 6),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z798 1),Z3775,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1439,Z2130,Z2802⟩,⟨⟨Z978,Z4035,Z978,Z978⟩,(R u63 Z1544 63),Z2339,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z451,Z3341,Z451,Z451⟩,Z1176,Z1784,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1360 91),(R u7 Z1965 7),Z2733⟩,⟨⟨Z847,Z3811,Z847,Z847⟩,Z1475,(R u43 Z2181 43),(R u63 Z2821 63)⟩,⟨⟨Z1004,Z4057,Z1004,Z1004⟩,(R Z1612 u64 64),(R Z2379 u112 112),Z3088⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R u57 Z2505 57)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3415,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1214 u72 72),(R u100 Z1850 100),Z2649⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1394,(R (R (R Z2033 u8 8) u36 36) u48 48),Z2764⟩,⟨⟨(R Z894 u66 66),Z3862,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,(R Z2297 u61 61),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1102 70),Z4136,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2548⟩,⟨⟨Z569,Z3498,Z569,Z569⟩,(R u121 Z1261 121),Z1892,Z2680⟩,⟨⟨Z739,Z3722,Z739,Z739⟩,Z1415,(R u121 Z2096 121),Z2786⟩,⟨⟨Z937,Z4019,Z937,Z937⟩,Z1523,Z2320,Z2910⟩⟩,⟨⟨⟨Z424,Z3319,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1730 100),Z2586⟩,⟨⟨Z613,Z3560,Z613,Z613⟩,(R Z1317 u122 122),(R u70 Z1935 70),Z2704⟩,⟨⟨(R u1 Z806 1),Z3782,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1453 u61 61),(R Z2141 u58 58),Z2806⟩,⟨⟨Z982,Z4041,Z982,Z982⟩,(R u91 Z1561 91),(R Z2353 u48 48),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z459,Z3355,Z459,Z459⟩,(R Z1186 u8 8),(R u100 Z1828 100),Z2625⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1368 91),(R u7 Z1974 7),Z2745⟩,⟨⟨Z858,Z3824,Z858,Z858⟩,Z1479,(R (R u43 Z2195 43) u59 59),Z2833⟩,⟨⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R u43 Z2395 43),Z3098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
