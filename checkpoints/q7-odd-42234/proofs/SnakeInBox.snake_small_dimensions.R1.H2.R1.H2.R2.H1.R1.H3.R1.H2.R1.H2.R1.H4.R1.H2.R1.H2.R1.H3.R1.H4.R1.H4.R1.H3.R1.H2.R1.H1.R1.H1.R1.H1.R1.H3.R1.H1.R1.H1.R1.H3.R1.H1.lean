import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 16913399932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 101715094462601) (lf 12482723845) (lf 101715094462601) (lf 101715094462601)) (lf 11363446580124630417428) (lf 14966972615) (lf 61030076833871)) (node (node (lf 86441664369572614550798358) (lf 16912449553) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 136903762026649) (lf 17114833145))) (node (node (node (lf 1220741) (lf 3391797) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 119860995244116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112713432342723) (lf 7181475939)) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243499) (lf 12175328513094859710530) (lf 9150634525732254580904)) (node (node (lf 50031738724379) (lf 2031749) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 88521357631641) (lf 138548666662936) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665325) (lf 14832853147) (lf 3162371))) (node (node (node (lf 237585) (lf 3375425) (lf 237585) (lf 237585)) (node (lf 101716168319113) (lf 138552827412566) (lf 101716168319113) (lf 101716168319113)) (lf 56629748359235) (lf 1603340847750348836)) (node (node (lf 30238650343447) (lf 3342703) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 5436448837) (lf 130857723322538)) (node (node (lf 981871590655615122) (lf 1835015) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 186922681532436) (lf 16175177961)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 8523341879) (lf 123709890977997) (lf 3260685))) (node (node (node (lf 1433759) (lf 3490121) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 126459138850916) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405347) (lf 5436465223) (lf 130307900350669)) (node (node (lf 10805813397) (lf 12080021521) (lf 10805813397) (lf 10805813397)) (lf 1116994424494424216) (lf 14564384919) (lf 1711436585126035516)) (node (node (lf 99517413499043) (lf 117659958689846) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196298414) (lf 69825364451415) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 138550948364346) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630403) (lf 9371950412022486253726)) (node (node (lf 1237139) (lf 3359067) (lf 1237139) (lf 1237139)) (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 136905372803301)) (node (node (lf 101715094446217) (lf 14362001413) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447573) (lf 1513254010252525584) (lf 69826438291535)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 136903761928345) (lf 17114800353))) (node (node (node (lf 188423) (lf 3522869) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 128657088397396) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 10404224882845128286226) (lf 10200743943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167352037526) (lf 1745091) (lf 140203773452463)) (node (node (lf 725166411895472272) (lf 109962437656616) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 14698504347) (lf 3227907))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 126458467762266) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151012419) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 3424627) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849709) (lf 7315628109) (lf 1941613)) (node (node (lf 1946378261) (lf 15435874311) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 14564368533) (lf 811059)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 139103053766813) (lf 3211535))) (node (node (node (lf 270353) (lf 3342667) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 138553766936676) (lf 129205167022243) (lf 129205167022243)) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 92484965266054652776169490) (lf 6375989323) (lf 139104396091621)) (node (node (lf 14832607389) (lf 12482723857) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 136903762043093) (lf 139104060407996)) (node (node (lf 125905692598437) (lf 126456051843126) (lf 125905692598437) (lf 125905692598437)) (lf 4228358193) (lf 69825364418639) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 125357748158536) (lf 100617059377319) (lf 100617059377319)) (lf 55530236715075) (lf 15101321377)) (node (node (lf 29138736029715) (lf 3277149) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 6789122479188201341064) (lf 15301640197) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 123709085573321) (lf 132507192090831)) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 1794139) (lf 16980517089))) (node (node (node (lf 1237127) (lf 3473719) (lf 1237127) (lf 1237127)) (node (lf 10920724715757726105608) (lf 139652204838996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377247941) (lf 1876069)) (node (node (lf 117110136316053) (lf 3359083) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 129206509461699) (lf 13355938164705535475786)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 3825655861) (lf 1761427) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 125355600674856) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 51133398294557) (lf 3449251))) (node (node (node (lf 253969) (lf 3457347) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 129757741613220)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 15906480331) (lf 68726792478765)) (node (node (lf 4093878293) (lf 1966215) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 990910679573102740) (lf 16711884985)) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 1319057) (lf 3375445) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 16644882534) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154248) (lf 1071984270166769830)) (node (node (lf 10330428900450345598984) (lf 3506559) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638579221) (lf 7449862223) (lf 139104127590573)) (node (node (lf 4228128799) (lf 1835025) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 136903762043081) (lf 210015244632126)) (node (node (lf 8412490009117514285188) (lf 138550679928886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969646010400) (lf 123710025195727) (lf 3522847)))) (node (node (node (node (lf 172037) (lf 3195187) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 16644636744) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 15101304993)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 58829174300739) (lf 132506789159081)) (node (node (lf 7969822190145161576584) (lf 15704563818) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947558) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 1318945) (lf 126454038577176) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 1558297154291458074) (lf 139654890193120))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 126458199326806) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172895966150788) (lf 1603340847750594628)) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226791) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 14227767303) (lf 102815008776339) (lf 102815008776339)) (lf 3825655833) (lf 1744981) (lf 132507192107217)) (node (node (lf 2886000675) (lf 16644374568) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 68725718556701) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 1966304) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393167559) (lf 1612349146651181126)) (node (node (lf 118209782161559) (lf 3375485) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 15906480325) (lf 132507057873125)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 188022327394326) (lf 68726792364093)) (node (node (lf 88253503491431971867082756) (lf 139650057355316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 9298167940976811278492) (lf 3211543))) (node (node (node (lf 1543675923) (lf 3490133) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 16644915306) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 128108608659657)) (node (node (lf 101715094462613) (lf 11275378728) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286629) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 6375596059) (lf 1966097) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 136904298930389) (lf 17114718431)) (node (node (lf 30239321546787) (lf 117660227125306) (lf 30239321546787) (lf 30239321546787)) (lf 1597507) (lf 123710025162911) (lf 3178789))))) (node (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 128655343566906) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 17047617662) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 136904835915977)) (node (node (lf 119307280507017) (lf 13422862408) (lf 119307280507017) (lf 119307280507017)) (lf 11363464594523139899412) (lf 16040714439) (lf 61030076833839)) (node (node (lf 10805829787) (lf 17046683665) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 136904298930377) (lf 17114833137))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 15034122324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 117111478853827) (lf 6778806339)) (node (node (lf 83418980840616371454885892) (lf 3506533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468971) (lf 12175328519692063703115) (lf 9150666052579047833768)) (node (node (lf 50029859659795) (lf 16912449541) (lf 50029859659795) (lf 50029859659795)) (lf 105015642742935) (lf 8855446076609772716176) (lf 140203773485263)) (node (node (lf 123705863954589) (lf 139648178307096) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 121510733373595) (lf 3187075))) (node (node (node (lf 368657) (lf 3408193) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 139652339056726) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (lf 3288719401) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 981886983952621714) (lf 1835143) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825541145) (lf 1531274456545656852) (lf 16175177937)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 139103322218715) (lf 3293453))) (node (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 128658162139236) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 6376005711) (lf 130307900350637)) (node (node (lf 12684894365) (lf 12080783412) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 14967038103) (lf 1711436585126035516)) (node (node (lf 125905692565667) (lf 119858981978166) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196298398) (lf 52232909938719) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 139650460008506) (lf 96218610196643) (lf 96218610196643)) (lf 1663171) (lf 15101321437)) (node (node (lf 1269907) (lf 3391835) (lf 1269907) (lf 1269907)) (lf 11879686309) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 119307280490633) (lf 14362386518) (lf 119307280490633) (lf 119307280490633)) (lf 101716973625493) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 9150593986187843240136) (lf 17114734817))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 16107864148) (lf 26940786663461) (lf 26940786663461)) (lf 117111747322053) (lf 6913024035)) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 10404368998033204142098) (lf 10201653272) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 1745043) (lf 9372026984762366017742)) (node (node (lf 1008894837821505680) (lf 116559507521576) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971885) (lf 999920078253801626) (lf 3260675))) (node (node (node (lf 1679517) (lf 3359043) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 16107913306) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 129757943210180)) (node (node (lf 47832447049751) (lf 3473779) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849705) (lf 14027432139) (lf 68726792478821)) (node (node (lf 6241361947) (lf 15436144742) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 14832804037) (lf 24831082546)) (node (node (lf 29139809902627) (lf 15033860148) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 123709890928845) (lf 3244303))) (node (node (node (lf 401425) (lf 3178833) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 130857454854342)) (node (node (lf 18143619768341) (lf 3408255) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 7449731147) (lf 132507057823949)) (node (node (lf 8117414157133615939732) (lf 14227767313) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 123709622509769) (lf 2089087)) (node (node (lf 125906229469349) (lf 128655075131446) (lf 125906229469349) (lf 125906229469349)) (lf 4228259873) (lf 69825364418591) (lf 3490077)))) (node (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 15101305049)) (node (node (lf 46730922074131) (lf 3342685) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 7969714099905612644488) (lf 15301910628) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167217803412) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 52233044189259) (lf 16712081633))) (node (node (node (lf 1368199) (lf 3506487) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 119861129461846) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7822338331541218279556) (lf 59930162520133)) (node (node (lf 117110136348821) (lf 3391851) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 129207314800843) (lf 13355938164705535475754)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 1794243) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 68725718605901) (lf 3482023))) (node (node (node (lf 385041) (lf 3195205) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 15302656100) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328720) (lf 14027432133) (lf 68726792429645)) (node (node (lf 6241361941) (lf 2031623) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 1761367) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 16107601972) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 1450129) (lf 3391829) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 130857387475110)) (node (node (lf 10330428900450345582600) (lf 3539327) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834789) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 6375612447) (lf 1835153) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 119311441666201) (lf 210015244501054)) (node (node (lf 8412526040113556504708) (lf 139650191573046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969645944864) (lf 140202833862875) (lf 3178785)))) (node (node (node (node (lf 303109) (lf 3227955) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 138551887888456) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 15101206689)) (node (node (lf 46732801155093) (lf 3375461) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 7969822190145161560200) (lf 1966085) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947542) (lf 132506252353741) (lf 140203907735759)) (node (node (lf 2214846489) (lf 128653061865496) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 1558296054712582170) (lf 139654890127584))) (node (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 128657222615126) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172896167501956) (lf 1603340847750594596)) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 5167996997) (lf 131407546245291)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 51132995510293) (lf 132507192107185)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 12839352759550854397980) (lf 3178765))) (node (node (node (lf 1302663) (lf 3408201) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 2031840) (lf 102816082665643) (lf 102816082665643)) (lf 127007486189767) (lf 1612349146651181094)) (node (node (lf 100615985488019) (lf 3391869) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 15906611405) (lf 132507057873101)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740264) (lf 1540282755446259734) (lf 208915598770268)) (node (node (lf 88255274378863047984037892) (lf 102266795671606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 9298154428528259072156) (lf 3277079))) (node (node (node (lf 1812111379) (lf 3539285) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 138554169589866) (lf 4094009381) (lf 4094009381)) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 119307280507029) (lf 12080685108) (lf 119307280507029) (lf 119307280507029)) (lf 31339638464533) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 4228112407) (lf 1966225) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 123709622493337) (lf 17114718399)) (node (node (lf 56627600613411) (lf 119859250413626) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 140202833862863) (lf 3227941))))) (node (node (node (node (node (lf 548899) (lf 3408169) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 16107651130) (lf 56628540203047) (lf 56628540203047)) (lf 1614019) (lf 140202699579551)) (node (node (lf 1220755) (lf 3490135) (lf 1220755) (lf 1220755)) (node (lf 11611234469) (lf 16913465468) (lf 11611234469) (lf 11611234469)) (lf 119310502109321) (lf 136904835915945)) (node (node (lf 88520954912905) (lf 14227767301) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 16040845519) (lf 69826438324303)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 123709622395033) (lf 17114833121))) (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 125358553464916) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125907571876035) (lf 6778806307)) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 120410416455883) (lf 1925227)) (node (node (lf 50031738740763) (lf 16912523388) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168998) (lf 1761493) (lf 140203773485231)) (node (node (lf 123705863954585) (lf 98967321215016) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 14967070923) (lf 3195139))) (node (node (node (lf 630801) (lf 3440961) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 15034171482) (lf 128104447385737) (lf 128104447385737)) (lf 56630151028807) (lf 130307766132901)) (node (node (lf 47832447000599) (lf 3359091) (lf 47832447000599) (lf 47832447000599)) (lf 3288703017) (lf 6241755205) (lf 129758144315562)) (node (node (lf 1286173) (lf 15301640199) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 1531274456545656852) (lf 16175145169)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 123709890977949) (lf 3326221))) (node (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 16107995236) (lf 129204361715875) (lf 129204361715875)) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3959840803) (lf 7449747535) (lf 139104127639757)) (node (node (lf 12684861589) (lf 12214255633) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 14430036119) (lf 1711436585126035516)) (node (node (lf 125906229436579) (lf 15033876534) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 69825364451407) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 116561655005256) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 15101321433)) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 119309428007061) (lf 1835013) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 123709085573325) (lf 13503516619794991923246)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 8265118743802991411352) (lf 16980582641))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 16644735060) (lf 26940786647049) (lf 26940786647049)) (lf 125907840344261) (lf 7181459523)) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 129207314784459) (lf 59930565173323)) (node (node (lf 87421711769747) (lf 11275395112) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 1794263) (lf 9372026984762366017710)) (node (node (lf 1008894837821472912) (lf 117659019165736) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100905971869) (lf 1810525) (lf 3350935))) (node (node (node (lf 1679533) (lf 3391811) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 16644784218) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 129757943210148)) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 13758980293) (lf 59930565189677)) (node (node (lf 2214830101) (lf 15704580202) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 14295802005) (lf 16712016089)) (node (node (lf 55528088969251) (lf 125356405981236) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 139103322218709) (lf 3260687))) (node (node (node (lf 663569) (lf 3211601) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 130857454854310)) (node (node (lf 84626873552489231146975240) (lf 3441023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538930286643) (lf 6375989319) (lf 132507057823917)) (node (node (lf 1302559) (lf 14362001425) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 136904298930391) (lf 69826438225983)) (node (node (lf 125906229502117) (lf 16107618358) (lf 125906229502117) (lf 125906229502117)) (lf 4094042145) (lf 12913148743045081579550) (lf 3522845)))) (node (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 128656283091016) (lf 127005875314855) (lf 127005875314855)) (lf 55531042021443) (lf 123709890961569)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 1663051) (lf 136905372803273)) (node (node (lf 7969822190145161576596) (lf 15435874309) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366241058964) (lf 132506252353743) (lf 140203907735783)) (node (node (lf 14966841503) (lf 15033630744) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 52233044189211) (lf 1144052860462170336))) (node (node (node (lf 1630343) (lf 3522871) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 15034138710) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412634141899923931268) (lf 59930162520101)) (node (node (lf 6641530511650192507012) (lf 3441003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 1794195) (lf 9372022478413690945710)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 68725718605853) (lf 3514795))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 15436873830) (lf 58827831861283) (lf 58827831861283)) (lf 118210990497987) (lf 1892455)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (lf 1080961228892078224) (lf 15906513101) (lf 68726792429613)) (node (node (lf 6241624093) (lf 2031751) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 188022797295686) (lf 136904768684216)) (node (node (lf 55528894308389) (lf 16644472884) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 9298167940976811344076) (lf 3227925))) (node (node (node (lf 1712273) (lf 3424597) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 139653412798566) (lf 7315234859) (lf 7315234859)) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 88520954929301) (lf 10200743941) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 2080595991) (lf 15301640209) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 8412526040113757855876) (lf 109963645616186) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441185969377509408) (lf 123710025195679) (lf 3211553)))) (node (node (node (node (lf 565253) (lf 3277107) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 46732801187861) (lf 3391845) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 58829979607107) (lf 9150666052579048063144)) (node (node (lf 1269787) (lf 1966213) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 2214830105) (lf 16107372568) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 1558297154224209946) (lf 139654621692128))) (node (node (node (lf 7379382255801213173892) (lf 3522875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 16107880534) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 1603336999258325028)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 6241755211) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 186923151433796) (lf 16175194345)) (node (node (lf 3422904355) (lf 139649252048936) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 12839492372788972978204) (lf 3195149))) (node (node (node (lf 1433735) (lf 3424585) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 16913268860) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 1612345298024710182)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 1116994424628740248) (lf 1540282755446259734) (lf 208915598770236)) (node (node (lf 99517145063587) (lf 109963377180726) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833759) (lf 9298167940976408625308) (lf 3375385))) (node (node (node (lf 3422724115) (lf 3359063) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 139653681234026) (lf 7315234853) (lf 7315234853)) (lf 114912455614601) (lf 136905372803303)) (node (node (lf 88520954929289) (lf 12214255621) (lf 88520954929289) (lf 88520954929289)) (lf 11363464596172608782372) (lf 14966972619) (lf 1957999)) (node (node (lf 6375596055) (lf 2031633) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 136903762026697) (lf 17114587327)) (node (node (lf 30239724216359) (lf 15033909306) (lf 30239724216359) (lf 30239724216359)) (lf 5033746499) (lf 122610245099727) (lf 3309861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 16644522042) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624729795) (lf 9371954918370892693662)) (node (node (lf 10403111059) (lf 3539287) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 17047683198) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 101715631349909) (lf 14228168788) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447589) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 136904298930329) (lf 17114800369))) (node (node (node (lf 73735) (lf 3506485) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840311491) (lf 7181492323)) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 129206509478091) (lf 61030211084387)) (node (node (lf 50031738707987) (lf 17046741118) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168982) (lf 1794261) (lf 140203773452495)) (node (node (lf 123705863938201) (lf 100066832859176) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 14967070875) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3522881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 125358956118106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 128108474179749)) (node (node (lf 47830836371475) (lf 3391859) (lf 47830836371475) (lf 47830836371475)) (lf 11215841098488869093392) (lf 7315497029) (lf 130857655943338)) (node (node (lf 2214830107) (lf 15301927012) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 14564368581) (lf 8892402629997261095088)) (node (node (lf 93469629776035) (lf 117659824472116) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 139103053766861) (lf 3162383))) (node (node (node (lf 927837191354318982) (lf 3293515) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 16644866148) (lf 129205167055019) (lf 129205167055019)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 5302214727) (lf 139104127639725)) (node (node (lf 14832345237) (lf 12215001142) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 999917878962077846) (lf 16980484317)) (node (node (lf 99517413531813) (lf 125356540198966) (lf 99517413531813) (lf 99517413531813)) (lf 1144019320927797406) (lf 69825364451359) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 15034024008) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 15101321425)) (node (node (lf 15944596496403) (lf 3490139) (lf 15944596496403) (lf 15944596496403)) (lf 15906250925) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 101715631349897) (lf 1835141) (lf 101715631349897) (lf 101715631349897)) (lf 103366442524836) (lf 132505178595533) (lf 132507192090855)) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 9150562459341049888920) (lf 16980582625))) (node (node (node (lf 1122439) (lf 3424567) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 138552693194836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125908377215173) (lf 7181459491)) (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 120410416439491) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 1761475) (lf 8855513644349823500462)) (node (node (lf 1008894837687255184) (lf 15033761832) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 851282596235411612) (lf 68725718605909) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3424579) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98530627489893313900199942) (lf 127558718357668)) (node (node (lf 87421443301523) (lf 3539315) (lf 87421443301523) (lf 87421443301523)) (lf 797232803100295312) (lf 14832738507) (lf 68726792478797)) (node (node (lf 6241394717) (lf 1966087) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 121510330671253) (lf 16712016057)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672799) (lf 123709890928797) (lf 3293455))) (node (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 16108011622) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 127558852591782)) (node (node (lf 10330428896601853558792) (lf 3473791) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638579237) (lf 7449731143) (lf 139104127590605)) (node (node (lf 2214846491) (lf 14630469649) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 123709622509721) (lf 210015244632158)) (node (node (lf 6641602578041397330052) (lf 16644489270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969646010416) (lf 123710025195735) (lf 3490079)))) (node (node (node (node (lf 73733) (lf 3162419) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 16107765832) (lf 100617059360931) (lf 100617059360931)) (lf 46734412161093) (lf 15101305041)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 7969822186296669536392) (lf 15436128358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 123709085556937) (lf 132507192058063)) (node (node (lf 8191210140627843104918) (lf 125354526933016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 1558297154291458122) (lf 139654890193136))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 125358687682646) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 3457387) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 120409073885339) (lf 13422878792) (lf 120409073885339) (lf 120409073885339)) (lf 3825655849) (lf 981902380739608722) (lf 16175194349)) (node (node (lf 6644080675) (lf 16107503656) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 68725718556749) (lf 3547567))) (node (node (node (lf 385055) (lf 3227975) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 15705309290) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 85837127663781805736280084) (lf 16912539772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 188022797295638) (lf 2072701)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 9298167940976811344028) (lf 3277077))) (node (node (node (lf 1204243) (lf 3473749) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 16108044394) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 136904835916005)) (node (node (lf 84122774184073) (lf 10201636888) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 123709622493385) (lf 1720444884026638398)) (node (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (lf 1441184869865881632) (lf 123710025162959) (lf 3277089)))) (node (node (node (node (lf 1122437) (lf 3375413) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 117661971955796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 83417800140907063963435012) (lf 3424613) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3154468903) (lf 12175256455500821782594) (lf 8855486620552901755048)) (node (node (lf 50029725442067) (lf 2031621) (lf 50029725442067) (lf 50029725442067)) (lf 11437260579666835849238) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 10625473221738958618640) (lf 16644243480) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 14832853195) (lf 138555110064352))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 16644751446) (lf 128104984289445) (lf 128104984289445)) (lf 47833655337027) (lf 13134568224772871192612)) (node (node (lf 47830433718291) (lf 3309935) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 7315497035) (lf 130857723322570)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 186923151433748) (lf 16175194321)) (node (node (lf 6644129827) (lf 100067638165556) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 123709890978005) (lf 3244301))) (node (node (node (lf 1695879) (lf 3457353) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 17047486590) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 1695823) (lf 139104127639781)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 1116994424628641944) (lf 14564384967) (lf 208915598639164)) (node (node (lf 125905424130211) (lf 116560447045686) (lf 125905424130211) (lf 125905424130211)) (lf 860289795624386718) (lf 1826911) (lf 3408153))) (node (node (node (lf 3422773267) (lf 3408215) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 2031856) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 132506789404873)) (node (node (lf 101715631349911) (lf 12214902838) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782356) (lf 16040714443) (lf 69826438324327)) (node (node (lf 6375858207) (lf 2031761) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 119311307448473) (lf 140203706269886)) (node (node (lf 56628003282983) (lf 125356808634426) (lf 56628003282983) (lf 56628003282983)) (lf 11880144576919061954627) (lf 140202699612367) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30de16f83bb0631231e463874a9583189c5604c3583be193258dc033163530ce16c82d713b530c63a586391572232a617c5ab081612e25e2c61f0c4229b25cecb9d178a2eea3e3c8d50f8d30b620184b8985719645a2863898531d2c5e28554984f016406687cd117a1f6a44ec8dd1139309616c82fc984714f4450c8a10c79308616b8ab695271b2c3ad489f9526227a60fc30b0c9d21d646988750a793076592853c9837234c43a4c198a7a305e5498874982b234c44f47e191a61f82602cc0511dd304e1e082d717020cc46044c1181362e0c5c04c0f91a621d429f4c0d8d121d5242ec8d310b9302e31386ff17a1302646f882f063520d64248834980f234c4768770980b22b432c4c038dfa1b022a2c41b0a8930060ea830097ff111c5fec5550cb225fe456888292f725ec4bf4bf397e6237a4bdc79312f52fee107866c97f300dc1184bf78dfa1dc25fac6770cd92fce46988810aa92bb60f5867b0c9d21e643c8aed05fd2fc61df877097df111c5a5876e8a6f003c009853697db1d2418c47cb8f9601625f5c6750c9522c645886b296632cc417e4be98d9219325f3c38d0ebd2f9605e855697c70dfc3af4be18162046a5efcb530ebd2f765a9876e913b227456a4bdb85ae0bf25ecc11d0b310d7e1ad80b106bd239e0ea8ad48f6322ac3d888ed0edd1ee63dc88e716992f5e22e86830ae212425eac5710ea92f4e04d830097a3080432d4bcf87822d3418c8bcd91da20be469882e979723b45e4c8d311552f1e442889910652f1643f88dd118d2f0e223841b155b1554556853c97832d1c29f4bbf83aa0c125dec08b02812eee0628556976f2edc17f4bb98dfa1d1a5dbc87d103d2ed610d86729767086c3374b87970e106c578484791e60fc43dbc7b7108d2ec637f8658975f0b7c18d4a919522227a5d6c349061d2eae223865c97531bfc32d4ba7883218e221fc411087e11ba5d2c0c517470eec18d4ba18d961d725cfc2010cb92e7616f874a97371bf43354ab187820c7a3d2c8d70f491e9e3d3841515611f263e48058973309ec13bc27707dd2e5e21e8558972b03142ac4b9385ae0c6a5c8c6ff16b12e3e04d8540971b0e041f84b8b83921b2456a47bb8f76011a5c4c09b0a7d2e1e20d86388f5f1ebc46d8a988f472bc431c47a18f461e825c2c4470aa92e0e47187b50a7d2e061cb875e96ff026c17f4b7d883618e45bdc8a10a7922fe02c870d0f9e225445f486391aa218a1d9c403099a10e21d8c3b300920ec25bcc21504992dde26a84d30c952dd629685250bb52dce38c82190cd92d8e2318b6296e3135c2194b6f8ae2160c51a4b6d89ae10e22e3c5c90b8d1d8e3b18b6b918a23625b4c45b0cd52d9e105824a96cb0834194485f9186217a5b1c7170cd52d86364864a96bf086c1944b5d885e15425adc43d03ee19c25acc3c10ee12d5e0fb866c96ab1d6c5a9cae911b12d462ba8754969f2ccc31f4b4d87821dca5a5cae10aa92d264698880968f2ab42aa487d91d221f25a2c8a711352d0e0f5868d0c992d0628684dc967f189c44bc4470cb113960f5868d0db21932271c4e309c91f4644b87ad80b21eb43e84b3d871a0d9a59dc7090edd2ce61a48754966f04f41be4b358dd6013a405c7b71015201e469880696672ba444d4b31964e1d7a597c8e70f72226c31e4b2d95e22b5a595c6c90eb92b9e00e801b15cd2ca6217864a964f2a444114b25952221d2591c61f0cb12c8630f865c963f08543364b1d88ba19aa57bc21515ed2c6e15c80669633208442144e589ca1dba410c8dd10412c5e46e889c962b11742b346618dfe19823f2c8d50fc92c4e34d8aea962306541f34b0f8ee613c43b847e791ae1f9a586c55509de1dba585c3a506ed2c261a48326904b0e1c3af4809904a08c43d9c7b310112c1e378804e960b237446d4b0395d2207a580c21506512bfe00e80190a812bf6415881e95f70d3419448298f6e20a257cc7b911ce1dc257bc34506511ed63da887895eb18f444d88c58f722312579c63d15e31504450c8a1118621da577c87915db2264413487391ba21ca575c3530ea92ba647488e695cf187c31e48c5918a1d2a400c8d110012b961b288378f7220da571c01b00320c0256ecadd123d21863da886095c3220446988ec90af234442b4adf86920ca256ec90d0f26246a56dc45d0d0619ba56cc2d9071a0bf2453c8e9114d2b5e20d863c95ab187c31d40eb85ae239c47687b90f62207c420882f05fe0fc4075831a95a7193c32684d90dda013a568c64f0c9a13642194ac78a062b1a567c2690d8d2b3610786850cdd2b2e31086cb0d612b2631086cb15321ac4458c8d911d222c2563c2bd00cd2b16131837c9587265404d89ca95830c6432d8abf906222b646188ac957b023429f4abb8392194255cc7b311412ade062831a956b106c29e4ab384020c62556caad10f92ac63d28006955f1ebc439853e955b1ee44384aab8ca2192c34881ee953f001c0eb8a9e8b8f171c0274aa987521b92553c6c10d8e0a54268804e8f931f243dec0470f4e1ef23d0c7a1000d2a9625a86c495470274550c007153f011c3d088d50f7520ae474882a953b1f1c46a886a8dcb1b9c372804e95370f1c3b84a99872e1d7254bc00700b21e9446b87c8952b1f2402c4a938eb62a463d888de951f083c3374a8d842a19ba545c1dd0625) (ReplayFast.packedGroup 6 0x193265bc1d50c8132d6387866a87130b641c44cb383861942658c627109d32be0ff81fb152d32b6327864b19570a4c0f74ca981b20c9a1c4c389194f074417e4ca590c61eea651c40d0392193a650c21f002607045684c9f95c21dba64ec7b711e5326e3138bfe99331a243264c97878e0c6a1e5c50308c90f2633b866a870702bc2a8428187960f243e4425383a60e0c16282530501318e0938aa08fb31e943ec80cc987f0b644274c2b96da04a2140c6cd0501246648c8ba9909e23aa5b8c41d0a792c0e1df88d316061dca5b6c7e71529234e1c088d292b3297c52285e11469255e16f831892ab13dc280849092a309a459a494d818a156a4a5c6f5009e10c43284947856e0aec0e34943843219ca49ec26918f21b0249dc67f0cd524de28084689267189c5d4492b925624be1df8772925b2f14365863892572d344ed49278c4218e2492ca770d96299248cc3c70ee5245e030860692271cf43a086be80df064c071403f80de00fa485c90b134e0ce44c2490b86860cdc4c44907932603144f1490393fa1d741c689ca8157003c05548ff964e1d7247dc035006619ca47cc61f109d23de35f82890df5232e0e188ca91d3075456c40ab815623761898311052207c246bc57d11ab1a0c3aa48d385b20cf40ea82fc91a30eec19b83ee919f15f4466c68f0ea90a2635f82890d8d232e14281ee9193074c56a4015923a0052463c90b1199230e48388ca917b23fc4644899924a231a44ac90f1185223e49088bc9117249c44c488992322252442c903111d219e47d888a907f23dc44441f3922e2212033c91310cd00be47c883e803f007c0174023804607ca01fc01f007d00ee00f803a807b007c01e400d801a019a005c00b00cd00260048066802b254400a48cd927a0052465c93b002923264998014918f255c00a48c39286005245ec955002922664ac8014912b253400a488f926e0052445c92f002922264958014910b252c00a4867928e005241fc92d0029017602e801480b7016c00a4035806a0052019c033002900be017801480bf017c00a403180620052023c83f008d016644a805890cb225443347c1917a1f023d5c8bd0f55001e45e80068f9f23443e747a991a21ea23fdc8d10ff51f5646887d48fdb235c3f6485191ae2192407c8d7101d1fae46a87ea901b235440647ff91aa1ffa40cc8d310311fc646987f0909f2374463481391ba204a426c8dd111520e646e88388fdf23a43f7484991d222220c0c8490301055e4248156907b212441e47e390921f8a3e6c8990f991f1644c87c490972264447481d913222121ffc8c307fd0a0646182808e97233c3a5481b919a1d2a40cc8c90e95205e465874a87ff21441ff4813909a0ffa3f8c84f07fd1fbe42583fe85d3207417447ed90320ba23f5c81705d11f3e40d82e88503204c14041818fe206023e6c7ef0301055e3f681568f8b1fac0ab40598f9e01623e0c7cd00b1011e3e280468f7f1efc02347ab8f82011a003c7ab000d1ea63d4800681d70cd407546618c3e30aa2e9c035187d148e31386608a4300d42e943e38cf20f8a284c35718c50b1e03582c6833f01a40cf40a180320282051c0190145076600d81d883b7006c0ed40cd80520332104c02b0411081e0158206889f00b42274451805a114220fc01d083d01b60368508813f006404f451f8d1e2f520f9c28503e500960128b7088d700945b64469806a11aa232c03508c9119e01a8468886f00d423342d5804a10da01fc02f007d01d603a852285a301d429040b580ea147a010c021016902e601080b8816f008405b40bb804202ea039c07305a10b3e03982ce835301cc16a407180e206a20d6c071035900ee017803a835f01c40d7403d805e00f2563c035158d038601880e081c700c407140e580620392112c0330449087e019821e81cf00c40734433804a10ca169c07305a507d601181f4835701c40d542238066088a113c033044d088601982208873009421c4435804a10d221dc025087507c601181f083df008c0f74c69804231a2616c4cd18590ece01283b2992b1a443aa4c93863e07dc5cb8670992305a42ee8c8f809a0eda646c66f03ee322e18c8bcd0ee13226259871f0d7d321e01c8490990b12cc28348b7918622da641c0390235320617e882391a6208a63fc5e1144122ce46e88b298fb10b43294c7b831e0dda63cc6db0dba013a3e3c7c700b131de25386be98eb0a241364c73899a1942638c2a9054e0c623e1c047112a1f0a637c5e10aa931b60b3861c98d72c1443f47a58f4a001a429c8d710a5220646988810aad31a6041815b017507ce0e181f298cf07141ba4c65887a19aa631c0390b120462630c0c5131d317e5708bba98bb00e42494c5b96a61d7246dc8dd11b61d7262cc28506e9080e101862b0cb5315e28b861c98ab1bfc3b74a9d953a0162629c26906e9314636d86be989f10b43254b3586fa0dd40ae8aa68deb1bb459a46f38de6013437a4c4d842a0c92625c2df078e0d9a624c21b06590f8e22d866e87c30f8c03083e0988f0f3c622c5eb0ee5310e3a48c050ee1301e32f88ab980e22aa620c0ef135e00dc5074bbd86ea0dec1e98bbc987f119427a85030e8d174e1e98ac68ba3174c2e8804e875f012c02683ae987b06541f24c3b86260c3c0b280b695a32b44012864e96fb187c5be4c39866e)) (q (ReplayFast.packedGroup 6 0x1a143aa4da5882a1ea26d1c2ff1046237c5c04d678402359a577c1d515dd368638287c69b3f01ec09443cf879e030418d4d9d877204741bb4afd95fa0bfa6cdc3fb093d353604d8d4c80e70ac40394d999b320fc40a7814d0a7d36660aa81510a7d365e1c3875c9b2b099c3604d9387820c62319cb050c661d6a6c8c70f19a918ce439884f0c6614f26c7c66b1b1b19bc38c821e9b17188c31287a09b13092c12782ad05a52bbe20d8aef060124763c9891c9b0f1d3430e48ff91fe0bfa6c2c8df0eb92ede04d8bb71775360e08d8117030a06aa6c0c48f1a2e124a6bfc66d0ce61a0c2324d7d8d361d526bdc09d1af3107420a8aa097fb189c5fe4d77831206aa3b2c6d507321d926bac6e30dc2013a6b9c3551ae302c4188497f8ab21ece4bf865c87d708040628447006e2e5444188870f661f8c41a823301e20fac18f4d6f8d2a124a6b6c40909ea11a21d6c44b089a2a5a1d5c3ab075a013a3a5c8350e9521e604d88790a8135ae28e84909ad310042344d679152196a14fc377050e0df20dcc29f0372095a6b2c37706f60ad463a4d6383d619326b0c397067a07546af4c0987820b5c6048a9887ef0e6c0ce83f69abf3054411863b1abb1d2417e4d5b86922b7c192808107a6038a6acc9730016002444a4d578c4a0b6c40c4a9f839e2a7a6aac39d1aa71b543ae4d518c4a0b6c4274d4f86920c926a6c38d0b5e33226a5c7270efd03860c580e09a93024416e82fe9a8f002c00680309a83179459d4d398e1e19b2673c43117d5331e2f2876e95f3178451b4ae5871226da0dbc1b703b50e261c48d3891d32be446c4891829616ea41bcb490ab10e266a083bf12f2246c4a78891067a0e3416c88e911be2364411883715d22b6417f838906ca0d9c3b88b0f0396025466348e9871a0b645f3875d0b6e16e457287c30f7a22e467386d711d2207c41b8ae906ca0d9c3b88b0f02f20a8c54a4ce785b21aac4118cc105fe025467346ab907623b43554891867a25e448d894f071a0b6444888df11b2208c41b8ae915b20bfc1c4836506ce1dc458781cb00f6331e0bc82a30f9601643d48811198d22465158979123622446a2c5e11a87149451e4d41871a0b644a7891b12f20efc3b988ed11d62c1441c8be70eba33cc1b3833d029613243e188b90f7e208c1c682d911d22b6417f86d7039601ec66087a89a7f17a451f46ab86ca1aac3b84d3d91b221242cb483d907a239269dc54116ff1ed440d47d1867e2dfa2f6c7d10bd934e653f838b0f1e2a0269bc40709f6119269acb4917092bbe5778540960f1bbc5834d33805a00a42ac4d31808e21ba697c4ad016934b633e87549a3f1d5c3cd439187221d7a1c5c38b1395341e100895699c318ac0fd865a97d3100c2668434960719e459447f38d1e10bc327438b94be049e16c8a5b128224344b889af1a4e29741c68d1f077e0cf40938a2316061dcc587877117d233843f988df11b2239441188370f6e0e2c1b383f102f2338e683819e8fe724344b8833d071a25043ae86c90fe6234c56c8a5303923262581c33d071a0b6447688eb11e6208c58288390f6e0e2c5f3836707e216bc2db816f19c5049e6858539067a0efc4b8890d0ee62c0c47688eb14a6208c5828ad9071222440e481cb0b22049a68fca5b19d3349c3cd4ce1871a0b641a08d1f103e20a441b88e506ce2f9c0bc85af19c106fe0df8ce89a57208c17f4d298b122332693c78d14b13496582882c9a471934328868f086534865938be69a3f0d045bf4c058e1211146028b3a9a3b2d242ae4d1b8cee1d5268cc683163923562c488d49a2f13d41684d1589f612e2689c6d90c95344646586c49a1f027429f4d0d94f218845334c01811a3002685c5270a4a256225ec599097a1672684c84d0b39341e3e087f69a0b08743394d03892a1afa680c217064933fe0ad8083004133f641c884299f719e458e4cf98dbe1da267bc4c90f7933d612886c099e70e3c3ae827506c9232636a88c8992f0b7c64b496386ca0da4173812a9207258c004800d0016219a093ca4512e224344a082d9071a0d8c4818be70d9213242da87bf0a4a25643b988ed11d6206441c83670c9a049c33b87a90c522952678cb530ee5224616c838d17ce1d742648ae50b76052c0a9836705fe208c41d45bb8b761eac4484cef8016223a572c2d915c933b6548875c99d71bfc5384ce98d5e0962673cc25071233960e58aa099c70b641c482ff0f5601ec3f4812a97d30b641c6870b0546296452a83650cfa20ec41e882311ca3094474875d03922fa45294ce185b20e343e087c70fd233845f3875d0b6e16e43dd8ae5871209d4572881e99c30b6446f88d9104620dc1b382d907160bfc04a812a99bf025429f4cdd915a205a586c5e91619336e277855499b317a45a58b3a88271f1c2098a9499af02640794cd58cfe2c72209c7bb08261e92669c6250c461e92668c6ff14ad1fce19e8381077e0b6440f8827104220dc57487b510860d9c1b287710ee60fc41f78179054613c40a382c50f8e1fcc3dd819f013614fc2628540999f0f242308ad0999b07141354ccb877627ca664c8790a7d104e209853c998f330412c4cc5812a1502661c41b0c813306316881896332c6417f4cbf84be1b021c5c2d90716027417f4cbd801a00240194cab8c9e192c0e08caa997700dc2394cb98cea) (ReplayFast.packedGroup 6 0x2dac3ad4ed992e600246a34ed7944616bc5224ed584220c92769c165076d3b461a6837d038a088257ecafd156d22664b9800b001a002444c4ecf891e124426984389d9b1b2435f89249c9706445634e09857632f64b98cbc9bdf00cc018832c871308a41c44ae58ed62b92093c2eb024d333e19c8e4a976f0b5c5db4c218cee333a496c6a512591cb619a8c208e5725cc0ad804e8baf1cac032872c8bab175402585d69a9b1d2470443898ed60e2254fc01b1bdd0fae00d8a9e875b0cdc1f5402d805a0eb2572c2eb15c9049e3b58126995f00ac6574ce785b23532604c33118112ede19a8bb6999f33ec6674ca7867a329a5d8c6eb19cd09d63138bb084271c6410941bf84ea06fa666c2b3199939ce27d8e729bf3070c6fc40e1810e038227ac48f09ea124a765c9730016002400681f296d32da47644de7810e379a764c9730012003400588fa9d8f26e410a8a70963725cc58d4cbd801632f23f1c7e310f53b161a78d289d87072420686529d830f1c4ab4ebf801e079461d4bdb86622f6a75ec21f0cdd3aee202852508653ae636886cf0f913ade2ba8eb586aa1d52759c037068608d2758c8cb06e93abe1ea832497a703641a383288043003c0104809806e20245e94ead9876391c0078e289d570e3447f4ea98d223a7a753c397078203ac5a64ea581623a8e1a883128f731ee446c4ea1871a1d7274fc5811d3b0d5c3aa4e9b8782381274cc1c303e13a5e1d287689d2b09a43604d61872e35846c24e93841a0c92748c00f01752ebe1dd8bae9d1f1a6c2494e8d881211a2745c00f038230ea744c2d70639354e3858771054a39fa1c7c38f1aa53a1e36987c892f72f7c3b8497392f625ca742c5811a593a0e635875a9d030f143b94e7f8c3e196a73ec1f5038d39ee1a780e29cf31b2c3108ba10c760dfc0e4830e9cef07040f84e758782187c10088ab0cb539ce20384369ce334d44764e6f8bc22e12736c77302f6155a735c39b1cd316e43af44178b6e105c29e4e67881a150a732c34f0ea9398e2cb875b092a1b2435f4bf787722fda730c3e71cbf07141be4e5d8672026c1cb82d715fa392a72dc09b0609396606185eb0aad336e2788cda961b21f45748b0c9caf079418a4e558a6610ca719c8ed11d6306c5828e330a792d862068b609ca7026c728cb811c9f2c946df4e4d87320fba725c3c1156d2a3633d8a8c9c9311945da4e478626020461d4e45865a08ec1934e4383360fc2720c13d06f538fe365863a9c7b16bc3ad4dcf9b9e0fc271dc84f105a2ada71ccba902e507e617081f91b25001e00382e89c6f11943354e358236046404080e69c6710345b0875a9c631b243a34e2f892235a42494e2d8a4e10e2715c3a506e938a61948dd3064d389e00880b699fb0eec16f88d119fa0d92712c2690d893876189830f02ca3872711c30f1c430e841d1804e9c3f0c4c187864d0c9e059426c8e1d852a013a70dc68515d538661a983550075385e42588f09c2b136c0b4804e9c2705640a04cd3909a165c2cc877309d605dc03d814905521f043e58a950fd21ea4669812905ca213a615c59d0b2e05dc0a58c2a9abb30544118d5d0c79084e34082130cd92e9e3698ba692cf259c0058009001a22f2708c771161e05c414e8a949c1f23d44ad87c29c1719b4705866a9c1b19fc3878cb50cda382e22b821b006938266e582e10f51381e02388bb0dad257631a8d5c80df0224037483f92ba002c0068009107d381616b83310631380e19283290322038a6b6c4931ada123a05cc0850171341e51c8d0713f1243e189808518750eae48783aa9a8f243c6a34b07921e2c1a6bac90f1ae932f64878cbc9297243c4a5493d921e24f24a8c90f12a10176487805c80b7243c02d4031921e00c202fc90f00bd00ce4878032806b243c01a48fb921e23ea2e8c90f0ba11bd648786f4966b243c59a4c79921e31e261dc90f1875171e48785c695a7243c5694aab921e2aaa027c90f009d2a9e4878aa68dcb243c3724aa9921e2aa2700c16902be0de26ffc5e10edd37f626684b69bf70a341694df9850a09aa6fbc71d0ce537d62f583c50ee92a7e20e8415153d37ce28e867f091937c62ac84ed0aad37be0e981cd154137b604d8aee9a43348456c4deb8e4236526e3c86d197700dc6e38cba9bd31b541cc875c9bcf062c0714af18d022c7a577c41b15e22bba5abc6fd16ad0ef61c981d7060906060618de6824b04941de81809bcf178c2ab4de5833a02640ab4de3877e377a04bc39f012e0c126f0c5e9167536de11082bb1b6d2bbe0ea8aef0e922b5a6efc6ff0ee137762f0855689c7138c0364ddb817a0ee41934dd9878a1f220b9c5e10ee505c60b881730ee5375e15782d29bab1cf43bf4dd3857208826e8c74f0649373e582884285370a9414d4dcd837606cc17e429b85360fba6e5c2e3109d37262398dc788de13840364dc580f22a826e1c40f1541324e4178b4919253706062831e9243105429e491d8b5e1d7a487c921123a243a6dfc5af0a7d329e1c98ca684ef0e4c13b82fc9b7b084c3384dbb84ce0df26dcc4ed0cb136de15986c09b6b0af41f34db384ce0f5c1be4db1872e0f0416b833111da23cc411882f0f6e0bf418c8daf845636b2678c5af0bc233c45c04dad872e0fba672c1d119c936ae2f484430aa92e3619883bb171936a60c280e69b4f))) (q (q (ReplayFast.packedGroup 6 0x196a7e3ca290c4e289a790cf21135d3efe51589d31f732e3c4ce436d86da019403183e51f6a191c1b680630026003c2ff8fb1027e012c0ac8d230866120c240861d14b53ed61b6806500c6004c00784390766012c09f83e51f6317fc2d5436d8a4e0db27d7ca63146e29845088f4d888e09d2599ca7914ce29c45428ddf166624b2675cfbd1f721c6e6758a788bfb298c37f8a6086db17f4009836d0d2a1a2416a436d8bfa004c7a6868b0c8e19d421984cd1c4a1c6c7d785df0be21e643b4836d038e07dc7df8a5e9f5f17f47a6868b0a5a1cf47da471b8d1617fc38d852d1f693d362fe801308720ecc16a804d1c4a19fc34c8faf1f6217c47a681f51f8b3a5c3cc4f4d9e9a177c1b681c703ee2a1c7dfca790f6229c27d8c0130bfa0ecc39e8fb09f731dc44768c150c7a299a7d7c5ff0e363ec27a6c7690f3117f629385fc9e870d4c7a64eeb86a60c3a5fec925150629bc53b8a65147a3f04775422f85ae08ba2fecf431f5e004c7df868f0cee10cc7dc84cd0bbe17f47128a3d150629bc53b8fc10dfe2ff27e1ca8314de1ec453b4fc194de111c50b4fbf9e863ebc00983b908720ecc16a804d09a6389423c86830d363eec2ef85f11a3e297474b876903ea0db40e381f7150629bc53b8a650dfe3c6a7decbc514c6189c5304fbb9c4a175c2834fb98a5a191c7d7801308663ed42668e250b56175c1b98665038d3d0e7d78fb91f5e3d0c3cb4fb98be21e727d7c06500260f542ff8a7f1f5e1a3c32386770d22089429381c708660dcc26685aa9e873edc2528f429f6f16ac1b787689f6b191c0098433099a134c2d5850706e6119c33381c69f6720b44f7899f0e5a28fa7d7c5ff00261dec7d78fb18a4e10e416a84d308f2141a7d7c52707653eb62fa81870c393eae26984329f5304dc0b2837a9f4f136c35f4fa58d821b6c63c8f039c423c0a7d1c19103160df27d0c2b907cd11b6223846d10c2206a7cfc11b192a00fa7cec68b16513e6e0ff87038e06196a7bfc00b1efd3e660ee8ef49f2f1c743bf4f95811a046a7c9c67b1f23077c5684f8f8cf619b2631c12118c53e364708a98907b20f41b34f338e4e3cca7c5c0d506553e2606f87289f0f0e5c1f84f85869600fc0894f838ce61c5c38c800a9f0312542cb4f7f801200344454b998a0a065415e800a846b2e64162823499af067466b4f7d8e421c7c76c4f7b8ff61efa7bcc4b51e2d3dde0b180709eeb0034004800b118d3dce01d84909ee30934125828b05a53dbe391877e9ed7012c0b08f6a9edb0ed4025816302d23dae05a861c9ed301240f84f678cda08745b44f6583ca0c4a394c7270e523b627b1c03f02313d8622c85669b431c4c67bc2cb0e8d326e3838da08ff31bfc64d4657815a0c4213bc5af0b3508261cb829b07de0bf413b822b04121fe40ed43198782195c314831884f30e5c42288df11da36b41f88a99170209e4708814f19ed0a26363828919993d7e299853503e53d761a7834d00753d6e34d857d069a1d526e2ce03041a00ca18cc39706620b5c3b888ed11d623cc411882f160a1edc18c831b17022a6413b82ff1b9a054c2648dc49eb30f6c7854f5783be193a3d8c6ff0f6224ca7aac5251ea728d451f8f518f2628f27a7c6770c953d360ee830e9e9719b41e5866e9e9307943284ef39de62362132c26500153d1e339866d0cf211927a2c0b306293d0e3b48f4187520e9c0274f3f892e1f2279ec3c113c13cee56786c115520a5426886fa9e73086c1f34f37881a15421afc30f06be0c5270ac6a9185522c63108ba10d9622c26a5c7270efe140433945fb8bf6352a0fcc33703f125ce4b98e149c3325cc70c4e1d92e63872711c9731c45387e4b98e1e875725cc1d54d4792e6351a583c973160d35d64b98d74929725cc4a5493d92e624f24a8c97312a1002e4b9800a801325cc004400d92e600322e8c9730ba11bd64b986f48a4325cc2904b3592e62cd263cc97318f1171e4b985c695a725cc569403b92e600ea01ec97300792b1e4b98ac6809f25cc0274aa792e62a9a372c9730dc92aa64b98aa89e6b19fc38b8f3388b619c2798c973197a0024006800b006a19c2797c1631ae138fe3108e3e9e5b0cfc6a44f2b85260c52677c973001a33ba794c7a50f7a0b6c6534f2792e6174437b4f2592e607ac6b1864f09b23872791c3c115053c864f2820114a9392e1e0831a9c4325cc7104c7b852205a41da482992e60ca43378e4b0cd9202e0f5831287d3065463d422f8666080430f81d50c7a226c452882b101620a418c822f07d20bf278fc2bb043d3c764b985cb0b9e013a78dc7751e332f2c73f4f178d8a1afc15b826a9e2b0ad41354f1389f6101c25b44b1802612c41364f118d0a19b2787c0dd06593c360ef89469e171ca43bf4f098e861872783c6750cd93c1633c866c9e0704dc1bd4f0184c21b023ffc0391c691fe63ff87f89b3f166c2cb81791b3d1e9e17387a69dff0d5c64140cf819e016a77ecbdd0eb51ee63dc875a9df70a0c1674ef980fe04a277bcbf116a6365a77ac20f04953bce5748bf08cc3106c3304ef1843a19b2777cbdd15253bb60de825882f717ac3b9817b0ab93bae37f86609dd3365c773cb53125d3b9637f8e74917f2ba442487730ede165c15484eb117d3b8e3c989d29dc3106c76fc4470cc13b764e082df137d2e8e1988ba29db7) (ReplayFast.packedGroup 6 0x135c2d68647081a17745428a2d0a7a306c46f902d2065426e09f840d0b7e28b45428a070b5a30744125069904a28127dac05b20c104fe1d7909f027e3ed41d790690ed2426c847ca870a5a423a7dac3af1f6a427e33a8a7e9f6b0ebc09f90690ed2426c7da868d0a4e3fba84ec6fd17e13ed63b4909b0d461e4448984cd1f69426e349842d0d160eac84cd0151505425e0628c9699bb189c66e4bab941629f453a89bd13e60b7c10086271756205a834c52d20d1378e6f189fca1130c9407c832ca0d30ebc844868b027e19d4834908f150d425665e8ed90655424e29a9080810f021c0185091842e32f2665cccb1415423e50383bf200d2eae4568baaa11b064c0c585aaa0d3149c834508b97e227f2834c3af21121a2c80889129fdf40442198fef0d7e1b14833804b001e41a40318732a11304fc3cb5087901a0daa842ca55112e283a841ca3917762662840c32d197a41dc019507f8efe417c2d5507d90e6288c4e58b8f132904fe09f905914fd0dae1b583670542096282cc60120b104fe293813ea0f73ca454a507986b60442683c9f913c20eec683448193ba2e144f4413f875e191c1b68a5b0be614d43bf8dd520e204fc2d584ff20c104fe09f804b02b210cc24184810c3941de10b832ca0eb03144ca5073944e287c5c28a0ca0e3251c7f14f7b9ef60762837c3bb13bd0ebe1d78a7ea0db0b7c4f74ec985be213a47dcec9128623ea040c081006141ae2fa8ff8a0d304fc13285050b55419e35f82b70d89419610581c6a0c70024830c00b00293e5e51789d7171e26826fbc0610e6532267cb8c890c021de46fb86c105663b227fcc5ab0c3a060c09f4d479a8e0844192832d06963fe282fc4ff18593ed61d58fb4a0bb0f044ed43af875e149c1d98912a0b70994360505986da375281eca4114e63b765c28a1a986730cc76e43af881a0ebc29382d50cfe40f482bc79114b541561968325068e01ba81ed03d150d414e19383250062085c76c5051878e277a6a3c0091a8e32f41964da9823602ac6d4811693ff0efc4ff504f877e280281eca07077e3f723c1c3bf14050ebe1b6840d0a4e375416a85f30f0619fc5428a5714a61b2c4968ab9075e281a1b6c53306d940d653786ff14ed38b62f8850686db0db426b903d1c5a191c81a4e2d86da135c716503d8a6640f2826c2610d89412e52089d713e21cb44d0503d8a4e40f2642c5ff0e463212824cfdb04c2411e36086c5208b12cc399504383223b62820cb05207f2e044e9503d86da11ac7e68024a07709842cf86c4a07309744475037a016290a81ac5271a4540ce5038be713a940c62e2804ea05f0c541878347016d40b60b38169062940ae4fb8a3115ca2712814c3470625409e34a879aa04b388418a502393da26dc6d889d2a0431a543418732a03f16ac1b986c4a03714d402d4fefa02210cc0268f1686db0db47f7901b0d123fb280ecbcb1bbd406e1b68fe88ff3222c4638889110a1fe40f95019801a3562104cdcd0411405e53d89f114e6302c4dd501593a62b9450250138e623b22808c4cd080610ca807ca07150e2b944ea4d0793c2341c4d6500d94122a2457289d6a01727e457289c6a01328f47e0855ca00f2a1c53c8a19147e29c46ef8447179609d2802c533200714d444a5001940e29e453889d505b22ea63138ba91bbd0f7e03283de9fdf149c7f74fff985a100c02f4ffd982a2f2431c8fae88f311e47fdc40108c93fe604380e29fef29ec37f8a729feb0d441884ded867a37b27f7c36d1fde3fb27f9c53500293fc60188e289fdf0db47f486950a660b527f6c5351fd714cc00a4fe98a6a14cc4474fe7866227ba7f2c5330a6a017a7f1c5330a6a01727f0c9250eb910ee24084d308753f7e025804d07693f6623c840105a90db6293836c99d71a5c3cd43af91c2365a1b6c36d00260ebc67586471cfa3edc005813b032a16ac61684ad04d210cc36086790d161cca7dbc2b91f67098c0e34e7d87ae0f640054ceb875e0db400983b9081a10e41d982d5009a389423c8fb3032a002c58d826307ae0f447db8ceb0d361a547ec8e971cf93f662ef8fbd1506298c3b988ed182a18e47eac925150133ae0ca800b07ae098c58d83b91c4a33ac0e481c69f6f19fc3418a7e9f6738941dc8fb70b5604ec1b9800b16360af41eb83d1038e250c0e48fdd0d361a545418fbd1f66298e4d88a6114c6279c6ef8bcb18153ece31e889b15d23eb65378ddf14ed0ebe1b68fd9090211e42438483081a0ebc32386790d2610b4347868b1faa30b47ed800b1f5a06547ed800b0322159c3ce8fdb0016061c0c883b91fa608940e3825f009e1e7c3b483ab02ca274c0898fb310e628b45c7899e9fb70af415a86c0875f0db47ec84790026103421c83b31fae012c7ea81c9001e002c09f82bd0b561afc2ef8fdb0a5a250c30383af0d2a3ef41dc8a830ee623b460a863d14c90ebe7ef87690f221a740ee83ae9fbf0ee47eecb33150d33ae7de85df19d618f444d8ae90ee62a1a675cceb14d53f6e007813f0efa16aa7ecc01305aa10cc32384cd1fab3f547ebc195031a16aa7eac00b16360ad40e34fd387ba0f6c0054fd180c601941f24fcf8d223ed61c589fc9757290c53a8bab14390db6293836c967b0b6459e436d80263ed4323836d094a348c2198fcd8d1629fa7e5c1170232058405d4fc98c4e)) (q (ReplayFast.packedGroup 6 0xecc21d8535004a04fc1b6869d180e005485985d714b63ec471690630bfe098c105823f057d301e29383b30a6a301c7129067190a3ed2603c40d0e5f2a1453389d514f20e5c6f746678a6a223a2fdc52708f210e40268fd9076610ec16a8535027e009433f868703ea301c3b485fb0f3a1cbc7d885351912199c7854c0788f2149c16a867f180e1e5a644c05d00be016c8094c0788f217ee01285270872013416a868703ea19fc7ec83b30a6a04fc1b68c890bf6301c44a4d4b9e4627b23fcc3c113d111e629a888f0ff211e429386792022191c09f836d1c4a301c85a4c5986e216aa603c601180e319c6a58fb288f314d4447813f0ed2149c33c843309a6404433a86470a6a0db47128c070f3a3ec423c86678be216ac1b881c70cce19947164c0792260df40e385a70cca1dfa3fcc6470a6a3f343fc8a5b111e04fc29390110866134c026804b0a5a119c012836d14fe298e1db8fb118ce3ecc39e8e2c93cf22cc35947f98a4e3f3421984d30a5a119c80886470a6a04fc52d87910f0a3ec435190b30bae38b42ff80148ea716a42c5c26906f911ae7108c592049091e4f383c114c50096293813f06da091c26b846b004a3884323868f06ea0ddc18a813d20721caa123c36d027e3f3c74b824709060b5429687530cee19d42c585fb0f2d1d4e09f836d1f9e091c24182d50a5a14d4219804b0c8e1fe42c5858d0d121a443a983af216e0c4c07d90051612301c48990bd038d1fe6123848305aa191c29a87f9158b1d4c2c38c3a8ff30db409f8fcf0a6a091c24182d50c8e29fc34687f9158a223c296858f021a18346ac410d862a04341874d598a5a163c7d885ab06e2071c6ac8065044a40a41a380fb064d3566543879f1ab12b162f98dd48ff314d439745ff8016082c7d94247827e0db47e785351d2e10343fc843905aa10ec7ec804b009a091c34a869b0d0617fc44a8e25158a0dfc7de8fd514a618e455c88e11fc22a02562c37503860eba300c13b0c0241fa2ffc5351d2e1e247d880151c4a3ef42eb8e2d20c6098c1ba837f150606a481a8a6f057e07dc32d8a8111522c147f042478ff20b5409f8e97048e19fc2ff87950ff20b54123867f027e3a5c1b68fcf158917fe3fc82d5048e19fc09f8e9706da3f3c2fd867f0f2d091e09f82470bfe3f126f7c92d15222e823cfc00b042e3eca2ffc36d027e091c3cf90590bfd1e7e123813f1d2e1e7a123c7f90872013409f8e9705aa0db47e78535081a091c34c878b0e5e37bc0f88e7703860dd41838a87064a42426f7c40d027e0db47e78e970a6a1fe421c824708761cbc0258fd90f162a1c29a9091205e397c6f750ad947226b451d8ee513c142465999071878227ba72fc52d20e2169c72f9054a0e33ec42d583710e7a071c71690908e5f38944474247827e0db47e78fb10ff20b542438439009a012c7ec843b0a6a103434e8247002a38940ee85d71c5a1cba7d8c13b0bea16aa397cfb30416418a123c5351d2e17cc2d5861d02761dfc0388fb1048e07747f18fe50e5d091e7de8fd506a21bf483882d3048e07dc53386391136229c73f8a709f6332148338cee8ff304fc1b68fcf0a6a3a5c32387f90d1219dc348868f1a46012c02684d3075e42b47d8879a980f14b47908c069f63103429690b7200a244c0e390bb2179244e1b8826320fe3ec448950bd844a07144a3837d0b4e1dfa85dcb09069202f4189808d146a288c2a0887110fa3f042ac50b78a6a389444a50ad8a6a1e24859852d08ce1e242eb8e2d0a6a42dc2fa85a7215a0df460381f71f6642e67f1826ca16f1e2429684670bae38b429a85ab02760dc43a79053180e07dc0e38014980f2a0c81a8c0713da2d644768bc9126629ba603ca1514da28ec4f58447180d1fe6323813f06da3f3c74b87f919722b1485a44798a5a191c23c8f0aa16b191c65c87969f673ecc0054f0b91f641c48094ac58bf61e7a489c601001517ee29a85f30bf616ac785813b20c11fe609f8e9714fe2b143cc813f06da3f3c53f85350c8e1a2c219804b158a134c2968913216a177c2f885f50ff2002c13185a706f942d629684670b56187409d80710e7a38b485b80f5212642d285bd029216b2a1c6acc9ef0782401a562c78b20b204fc1b685ffa00a37542ff85a7158a3562859ce2500be42c635f90670e653ffe02d8d589f9f13341d98e210c8e0dd41bb9025027a1cac130825d1ffd04fe7e7813f215f1e3c69350a3a11a038a48bc065122d3f3e2938fce9ff308741924fcf9ff204fc7e782d50d361a5485190989ff304fc7e782d50d2a428c3cd813f1f9e0b54341869b0d2a120c21d90a306da11ac1d98439009a012c7ef81a9215607c40e181c1001e1b148358ff90bae17c415f90629f9f3f3c09f86891fdf1e3c52c4c078782301a7e7c527027e1a3c33b86890c8e428c1b68d23004a3fbc269868f20220094323804b1fbe42ac34486770bae1a3c348852d0a6a3f3c2338e2d215e1d347fc906b215942be80a8baaa15b414c840834f00dd42ae29a83aea15329844d988d3139d429e5488638a147149c09f90a305aa1a5484d50a58a7a288a851c13f0d12426e3c48a58875f0c541878355016d04fe09f83af0b86296a773cee7104940ce5038ef39de6209261cc20118710ebe09f83af2136149c81950a18ebe0e1c5c089c0a13f0e1c1cb89c0a067) (ReplayFast.packedGroup 6 0x254c58787710e162a542f59004919323245488de899df2c5c41c88c90f861ef44088a9502f20da47768366954b281c1c386a50c3e25f44a9891f0b221d7c77988df11b213c43858c15159614b451f85eb152a231442882e705ca128c3d2802d082a1fc22d1ce2120b2168c29a8533203e223c25982691b2a0dec09d8cee8b473ed41308aa51c820dec44785a31c494166710904487eb01a403583f4872316e41c8504586ee0dd409b9044a09b1b6c0119038a08f2b2c3de41ff83fe1c2c73f504584c2013a81cc6db095a3a662e084dc9c9b12b426e42c5858a3932734c39f1cd137661428e98994b39ac6ec4acb883a1b4c31c47ed89d2366a13dc76f11d622cc58288ed182a3bbc71f892d17422b2c262827b02aa139c6528d9a8d9b2c5c5828e78893f2144407849e80e3060c0ac8070893f1fb4001849f0d621adc36681b8a06329bc4998a76a02f2a0477b8a04835306a453f501380c617d46175007916e23ba0d4d057035140162968a3e835306a453f4ffda08a1b027f4c0d100613f6632286e11c392aee314865890df36dc7e68217208d1e763648c0283532a1c3ce86d903522024437865103da079478b84b50ccd21be0d4879d0db21a344048abb150911c63d6886f08e12aee4ea8a0705b20e344dc83bf18060cf44118abb15b1300e41d88ed06ca1dc41288c029f9b07146db44c1871a0b641b2447188de11c4260806c99f306743e44b918a4e28b2404c64300451e760d4868b211d1a8e2d586bd06f5171e4758b0515020ea654c89d283531e5c3a081a8874f41c454341a9804620240d486511f8a0e9c29986a30b8e33e41d4804f095a14d485946a3852241245c88cf8874f1a3439e88cb0d8106a60d48fd9150506a601186510352077c7f441a994f229c440480230ca23f642eb86a30f3a26e47e288cb13aa170c3b483a9074e06a419e804f03de302c28b81c113de13742528fcd1fe70f4c1e8800a9fb3415c4044c0b8402302c16b8abf1b253f3e5748a551bbe295a7e6c37d057e04ec0054fc59d2e07b42e34fa99fb606547df4eaf9c4a09a40e384b30d820aec3994b5596aa1dc26f7c1371e1520263cb8eaf1b2a3e34345868d00463efc404865103ca3eea404cf8d1b2a3efc328813b0392232c3628fc5095a07bc027858b1f52149c7d183d3030e37bc4044fc585220dea7dfc00919dd3eee299901a9b2b1c4c6ca4fb58b8240c27c6c4b30e221afa757c5271d5d12be257800c9ebf26bc52b8c0b13c93ae61bb837b056a09b2404ca71145a26e450c89d513de267c19982d704022022757c5350d16008c2968eaf0ca214cc0f2888e9d5f2a1c48f895312fa29c45168a19150a29e44ea9007147e0f141e18eaf088e237c66c8e6b1d722a62785c291076d3abe7578a71088e2862757cbc9150e3166538827514f1008e01184d70a4e316429984389cbf0e5c4ea4e55877e332a6f7c03f20f137564d68a39147627841008fc8996f1d7c5424c598c8e149c01184d7196e31626acc5a1053d32de2998d22990b38841d74c5994fe149c01184d70d163952531d0171796298a603c9ab0402277a5dbc61f112d2e4682685a3053d298e5398a7b172227c24fac9b714de27b41008fc2937b27d44d48a1318722772011c5330045244e7de8ffc90cf28ac51e89ed176e267234ec69d124e274234ec927196e26d232dc7450c3918066a587728bff084415f45fb969a27aa241cbc9112d11e655c8f8c88771b2c52b436da06a1dba11fc3c113d508be09d837c827f1404282867280cf3ecc017c2190015009612e81c6804704fc012836d081a149c29a8023047608fc16a83b30d3608bc712906710ce00cc018806700be016c7af802f065a11e2117c23f0a4e10e4012802305aa1a6c34a84870906012c1d9823b0a6a14b41b6840d0bf610ec3a7878f0bfe42341938fcb045d17fe05d81ab0236038c193822f94aa08bc81a8a551f7a3c8432d907d115108be53589bd13b208bc4f94479845e259a21dc527004608fc16a86950bf61e6c2fd8535047e149c011823b05aa1a5400a8439009a009434d81f500963f641d9843b027e0db47d883b708f117ee0118527047e0b5434a8487090610e4025823b027e00941b6840d0c021e043c48fbd0a4e14d405d8fd50e9e294c0d586390236228c3da8fbe847f149c011823b0a6a04fc344868f202208fc71290b30f12225211fc0230d123fbc11f424394ea26f450e8a4313e60eb44d1423f8046149c3238d2309a60134025852d04761a3c23390110d1204fc012836d1fe608fc2eb824314b111e61bb8c670b4e3eec7d942439f6238b47d983b718cd08fe293853501761a3c29687890c021d343a783b70356319c7cf8eaf146a1a3c348868914aa285c4db899d075a27b211dc6770d060b52011ca6320ae04fc53187690bf6149c23c83b30a6a008c35f86c521661de462c40238bf611e434e813f0a4e3f641d9843b0a6a00941b6801504761e742eb8fb11c5a17fc0058023047e08e415f423b881a009429a84790bf604fc53180150d3a1da41bf85270872012c05d82d509060ecc1b68785122618040d5823b038e090c7578c0684771a7411d820d180f320c4e98fe7145a267c4f782d710f1298e1b6813f08f2301c2938439009a009416a869903ea012c7ec83b30876199c5318a5a980f17ec29384791fb2)))) (q (q (q (ReplayFast.packedGroup 6 0xd542c08da8979b2f3418f4cdd85be2792333cb95018a0cec33388868e832e7c3c98740965b171405d4abf88360c44187808d03922cb244ec1c100651d065cf86891fee1e1c3a787410e7a14b452986950d2e187c4fe838b141e2afc29a85331f1a1b0444a905b1f9a2b7c06a8e0281f70d2435289af121a25044b88a35144622542238cef164207dc56f80bd01f603542ac831319ba21fc0e486c9113933be2238cd9077e0e1c30f88a9115e2c5c582884f103a2e9c7358c43170a1c2c6774abf935e28d455f89e49fef2e7c3c98a55173e42fc3448fbd0d2a43145048a8914363fdc5f888ed1792225c83f50c5973e1e4c29390c49bc7378c52b50c78d9a22a447589331bbe07dc1dc8d4e95232a4449350c5973e1a2485f86950a5a288c5078edf94a6106c52f8a570d961bfc76f8a348fe31fc44bf5051a0a227da861ca150dfe28722fec5fd14d5430651486ff146142fe3c38b9ea17b0ccc4ea4b9f973e29fa1f5c09d07d53e9e2cf8fa711ed20f616f83871b2e0eec41e50bb8de2078c32850b794de42d64f68c39136d27ae53689eb187226d21efc06307bd42461ed877ea11f273430f89cea0ff14b4520507d9aea1ae42e2907ca0c70034831507d826216aa83dc1a70c3941e625988f6a0e32a9c14383b4a0af061c0c881189d933b244f64fa7895a3e9a81cca2f1712275a80fd01f14e12afe2238abe973f40e40bf4abf98722afc5cf504d941e28d45c28a54a08f1b046fc8650a0731e2c52d501f987227ba802c387160a20e46cb83650d9233d27eec0cb00593ea654c89ca887710ec5294f9b93fa294c21d8d969ef30f5c4a8805c9c8315046e2ca0f0836294a69fc82513f90fae04a83ea998b14b45214847908e377a65fc61f15aa0fac31c417f82fe29fa60ec2611c812e465e4893296672fc45ac89da965f0efc1c082d918052bd629688a6925b12942548468912716141a880ad034e320a17bc2f70c7916f602388930b79229e29985351b89223e13481c682c305840b1831090271b6c55141f183e2070c45a417f82fe2a1a3f7c2b506ed199e41a831e8bdb003c05b417f94b61e440bf44798a6a230a13dc9fd05b2272a0d4c9710bd905fe0d4859102fe11e4533827b1509127e738892e88f3149c352817f035211e434c8591123e254c4be8a7114ce28645428a2d0c3e301424f89d50cce21fc3f78a188ccf106c30f8b17160a2b5c5658d551cd2073c3dd87bf10c6128c42782dd0f521104409449f950a28b43338a07093e17be475892e893f28b430f8a070d32286420d8b17160a18e4364892f11da2d245c28a3f14b617bc447849e8ccf1a6450c866710fe1fbe5c290048ccf1a6450c861f08362c5c31c86c90ccd198617b854082ff06a423c86990b2228643f78b9114e229e437f8a67150a1b2c4be895308361984599892d1dbe13b40bf889b0bda229c15289328fdf149c54281a914ce29c430f84790d322864516841b183a2cbc4ea87ef1aaa1b5485347ef940e0b6430f8b6b140e0b641c6841b0c3e1d7c2db8af512fa39a448f87bb101a1f9416c838d08361a9430f89530b221fbc0e78871103220ec1b58179198a04aa597c74108f2307452d85df165e127e77680231f6a127a597cc1d150a09bc1758a0708f21a6450c81a914ce28b420d8a710c3e25f448f8229111e237c60a8c1b174e2b5c29e88190b720b947bd488f84de0bac5038699143228b420d897d123e08a429985351b2e39ac44786d30f8606c465f87fd0dfa07645978bf0983b1d04333c5330a6a223c134873d0d81196e60e8b80893f127c027865b0ccd1fbe20d861f1cd2073c3dd8863118a0b743d084410fde13a425142f385e6213a32dc69903ba33740d1865b0a5a34fa781cd550f7533767c68cdd00153bb60098f789a7f163c0568ea299bb1c4c82d4cb785b2231262cc71300152a8e2568e24916b168c25686c48b473c0c027449f8a3640e223cc74120ae06a45338591150a168c13d852708f109ee5388a790dfe25f448f827b0ede2f2c62c4479945a26e40d48a67150a29e43658a710dfe3bdc503849f08f2239a24fc1a90b220d8c8028a7114ce29e437f8e75150a232430f897d12a6247c2f485eb093e0f0c54a880f116a095c67081bd19b922d636586b3116222d41cd8c15208d127e5388a790dfe299c30f897d12a63f746ef841d11da23ac5e48819116624cc7cd8ce1093e2a522d1c5270b4606a45388d3f035226e453389d503aa2a145388e5f067a23245168a850c3e25f44a9891f196e187c55188ed16763292551c8231aba355c40c8305082a0b745514d3f9372299c51689d5150a187c4be8953123e397c19e852d147e17a42f58d3f196f16dc5658a91196d34fe46481d50c3e32944118bc91aba206418281ff082a0b7404e907a994b237c13c8aa5878632922d1c5270b451a86384844d0cb1168e0d48a6714e2168c35047f183ee0c922d1ca2d0d4a2a1430f89b912fa254c48f859111922a942d18a071dd224bc77386d311da23ac2dc8bc9008e1efc434852d147e1fc425184e70e1219623f8c61f109e0b9c17287a9082a112c3f845a38f32147482690590b4617c47d44aa5954a14648268a5a954b2a145168a5b0bbe2324352897d12a6247c2d18a07077e0e1c55285b90b6e1ef477688ed11d62f240ff8cef0a5a34fa776c3bf12fa) (ReplayFast.packedGroup 6 0x5f44808969140224d450589c113b6280c1e0833104f505f64e88d112132033451e806d20f21f6c0be8915129225dc4984d118f1203324e8c793019924c64e78a751336266247ec6d90c9619348088d108fb71f6c4c589df11fa259449889db13e626fc4c4899b877e40e24c5c3310672261a3edcc330fb627dc50589c11273276c72e898a8fb70e1c0be87db11fa259449889f3137e3b944c447db87761f6c5d2882d104232c43e889d08fb7261c4d188f51252256c4cd827ba0fe09e20bec90512d624e451889c513be41bc4c780c508d9033652e8a551f3e1e6c4fe806d01f63ad40be827b1f3e3c5c18b83490eaa16340748a23121a25c451a8a5f141e295c6f184470dfe42844768ef71de60b9c5a486cf0da216e45c285590f5617ac3ed80cc9e2f09ec4f282df214109ee36c864b0c9a40440f681e51e2d05f67cf879b1d6a3e7c4fe80fb00da425418b8387202e03a4511890d128228d413d89cb14be283c85086d90c9a2cbc0e4817ca143297c6f18a57196223aa84ac9fd071642543ecc6d90c96193480881e903be3c5a0bec44710462d2440c8303170a1564314862b012a05f43ec4b6181360cfc43c8b611d5527ae41788190c4e27aa833c1e515a1411e8088df9a0ce37e43624eb593fa01b48508eb52142411c07d8f9f0f36265451a8a5f13ca0e1c1dd879d174a0b7c313882f14ae1b646014eb58b123ad2850c9fd1f3e01b41c590170b123a7284acc33070e42543ae89e514ae297c1dd862710321aaa84ac8df11b22ba46f18a7d20ff189c40c50179446265413d8387121a25044b889cb1dca297a7e6c3551a513e7e3c38a58850f05ac0c381ac81f70a1c07d8ba38f262a02143c52d050d11b616f833117450a1e7cf8a651f3e28147cf8a6f1f9a3e7c07d806d050e1e2480b846d20b71d542c3815a850f3f347cf80fb00da0a1c82d90798b0e3a727e6cf9f14de3f3407d858300da39947e680fb0b063e7c0368e9d20b7187c7fb4fcd9f3e3f3453750478692056a81cc38705b2310a5d2c2df06722e927e6c0fb0b063e7c0368fcd0f121d5480bc34d069242627e6cf9f147a187c07d85831f9a3e7c0368789202e2bac7fb5017950626744f68e5d13a53f365158f9f8f2603ea31bc63706053b961df8c42912333cc448836681f729643c380fa9dbf0b7c3a58c3881f703ec3cd4d2b8b121d5207dc52d01f60cbc52a8a5d121a25044b88a5313fa297c51a861f077e34ac4e5827b1d0f206413c4d2b86920d544f2879d132903ee29680fa974709e44178ba298870cfc04d8abf9a5609e207dca5514be294c30f8a5d13fa288c4b88941121a28d407d89cb04f630fc40c88eb11be422c6f0892f153239ac6f4870b0bd63a1a07dca5f14aa294c30f806d157e03ec3aa4abf946a27f44ca879d02b627923cec2df109e20b466740fb94ba294c5118a5514be16245078edf0a66295430f8a5d144628d42c48a0f157e106c22389fd077e0e1c29a879d112a337462180fb0dfa07748388165062536a64978c3f11d5056e29a85331c06227461d40838106056c05b4d318aea3a7255ecabd06212dfe30f841b16fd2ff65298a5f135e295c77289e497571a4440483490a6a14cc7f881e51d7e3d9432880ad160d2dfe5bf853c973f106c611406d973e42bc036474185be080419b8bce80db1d045378b9f175601b21a0c33306822622261c32701aa4252036c74100da2e7c26186912131130e2938bfd0985138e13d88188987130c03687412131130e5cf869b00da1d042968a8108db281451e8a83123625e45158a65142e274c30f841b05b230fc6188da908da23ac36a84c30b7234c427142878c3e0a1a6fbc0631bed36a650290a111be274c16c88189acf40e44d0406d8a4e01b45fecb9f17571d0484d406d8a5a2ff45cf806d0d221a3c3a08da9175640d45028a770c4e359a6d4cda915053db605e8e289b5340d41a48a3d14ee285c7e08b3f0c4e1fc445483b91886213a5fec52d173e1d0403687a70d221a3c4048bfd1aea3f346d48243173e1a3c34887a710122ff46ba8da9140a28f44db8fc113da267410083c70ccd36a61aa8587015a069c7cf4bfd8ca207b40f28f1709663f8c39990468f4f1a4440483491fb214d4299865110de07940188ade80db14b403645fd85160a3418a406d80da1d04540406d9f9a1d040368fd517fa28143d38a6b0bfa3bda5fec789173d1e9e0368741173e1e9c34d8a2b142e106c5fe47a78e8228140368fbd1fee2e7c3a08da9150501b6036874114c901b67e68b9f0f1201b2143ca05147a3f044ce89ed172a3b2443f406d973e405c34d861f0e82281451e8a83129e25e45158a171f820a1c20d8cd913da3b2416f887f115223ac618846d176e05ec369806d0e162a72143c741140a2e7c80b83530d36187c7e68a3d150628ac50b8fc108362afc1c383bf20b6161c3ce82e518861bf43d386c91fbe1b0483c82871ed9416e1a988a68fe32c2405e87f0a02f3f345cf8789173e1d04502861f1fee14d429980150362416c36487a78c3e28f4541891b129e25e451590171dd2365c38587090bd6237c54a8c1510321e9c31c505b90de2b7c6a781911fb60f926b3c9b713da3b246b34ff7936e27b4764882d18713f363a08a589b530d248638a768e832e7c3c987408f3b30c440c879c8e831d0452a4cef8162)) (q (ReplayFast.packedGroup 6 0x28363c980cd0bbe25dc3f889ec93ff1a445754977819a17cc48cc79315051e9e3d3827b02b5245e2c188cc922b0d4c3488f248f071e0c448c79314dd1e0e771878f1ea203342f985df0f061d2430f8fbd14d229ac1c38ee9077e24bc36488eb10720d9412885a50d891e0e06685f30be217d42ef87930f06224449788ed16920d24831846d05722f9456f4891819a17cc54147ff8f2628aa3f8c2df12310c76416831c826b04d452d474183d625a40bfc24f04960ab4113413594aa27f40bf813514b2187c06685df0f0e245c61e89cb0f1a294c34487410692353c4b48f2504411d0630f8a530d12189c3f88d6314be27943a089ae8fe31b2436c8a7b1dd229f20bfca5513fa04d40bf478395062834300462b97762f1c5d2417f82fe2962236cd011fc508de43f818990e62c145f18abc82ff03343c3878d122e30f42ef89cb02fe2c240c98ed909ee141452e8b091a9e0d2451a8189141e111c3f84189817a1a543aa85890aae391c43f81c1160a08846cb82371c6105fe2ef817f03120d54209c6951a55062651a8cdd1d8505fe4ca8a35173a279209ac01f082604d42f98a8702fe281c16c8a2d14e2177c1c081890c3e189c314862b14ce29e423687570f221b7c6308533126e18343078ae5165e124460d88230072329c4cf446d950e0efc1c082d912a625f448f8a851dd23b9c49784c90b7223b44758823160a20e46798f6a831336a4543413594b6007e20981891ef23e143c787490be617c42fa85df0b22224400f891512ee3b2c53a8a730532413c7738ee90ee616dc2dc88eb160a20e467984c101f71f0c40881be803f177c2f985f105d6187c313801f01f62a0c4978ae50ffe23b43488b49026a3b745204135925e23ac5828d970d92192c80890b114ed03ee09a87ff0d1203ec3c18a3b08da28523ffc9ff146e2844236ce710ee504d65358a7d0d1203ea00fc61f0b22177c2f9889105d60ec43a485f10bea160c3c9846d125e2b9447688eb0d36208c58286110c16183c3ed801f07021f444d08ec506ae1ffa00fc38d1b2e1b24325864d085a35a421281c903d2077c2488303009e007c046813502d51f6e30f8a6488db2a2453583810d1e11b45b08ec50fb500ae0158d929ef306247bc8f858f262812761c81b109e20744758b851d853de620981890be6177c3c98da915053b0e4978a1c91230b644b58905146228bc1c08ee7077e3ba449784c911d62c1441c88908313104c7618a5513fa29647cf86270c3e1e34175838b0d2e3de40c48a5301f6295a7bcc2eb202e2972461c8e7136d181e004800d118506262c480390d362554303819303121422793c33f1311230e00588c29d87104c7618a589ddb13541684ec393fa177c16c8787103223b44978a5e994f026c5c78ec30605104e7938413019a1e4453f4c0391d62fc2209c0cd18062a140668a710c4e29e431586290c3e29fc0668a67140e3c9c51f8a2d14e2254c4be891f0db21e2c543844d165e306c4118ca7082602742dc853e88270e0416c8f6b0b6e3bcc66f8ee70e1617ac2094ca78db20334503806d1e4e1e2c5438b2f104628b44be891f12a6266c4cf8d1105b20bac1378ca71dda26e423480fb190f161428e8c869ed71eec3df87a10ff6025417f8303067a076a601c0cd150a0334503838105b2231446c875d0d92206479382eb1e762a1c1df8c0320013cee3c58a7e9e4f033452d4c61950a31845334c43872e310a49ac2d71269056e296815a99a700646694e118ed6180218ccfb120d500ae015831899b301ac708444d889a33620d4c9410351302e19e8c0a9e2f09a479d4eff82ce3daa1c4c2eb07113b962fa907c88d701342354ec98a66424a75ac0131f253aae7c281149cab0b647554e138e4a3de26fec4db1e4d1fb61b18e54897712ec3f644b180ca12c26cdc4bb1b35158e0c18e1280df158c0374403880637f24b9c29512e5378e36f864c9a231b647c64ca380f60daa630c6df0c9630e6823864c980f14cc0184bed8a6a14cc5e8889d03be00c41944bd18a662b42506cec911d503365068fef01992bf684189e8953707b43264a0d8f1a0332501cc61143d033629680cc93d727c461c89ba93b7279461c89ae93a313443254667944e287c518898f13be414450689ab180e111c333496983ca387a4a4c4d70c9516f626285bc926b026c19a8afc9263162477f47d9953627920becba5187226844dd858715d5033606689d1150103ee3ec88fc819b0334036817d01f60d2482d40fb819a1e4c07d8a0491eb080419b8bed17a103ee03680fb019a05f43c48793120223d45418a6f077e24d44988bf111da20bc85a49358e923fda498c6fd200a20b485a49298b062c4a480ca6f150640d45f88ef711da1b244f682df1ac627aa47ac1eb06a6387a0bec9d102fa2812453c09b1836208c5c78ca3060905f61c38d1100da03ec066817d13a2274c13d846d15ca0d34453446d85b228c45b089a284f7161c732417d93a2344406680fb186605f4236890112d2280449a8a0b1382276c1e0827a88db01b447a8387186624544a48977144e273c53a89e91336413c5728331133211b413c858706ae02f44118bdb05fe0724046864d022a069c6ba48f593a628ac1c38c3300da2d843edca83077e2b9483c898911ea24a44ad827b866209e44178819063238120becc331a22) (ReplayFast.packedGroup 6 0x2de2d685c51f6a2e043af8535016e274c1bf81ed062931ce3c78ed5027614d40728197034614cc1be829f00b63ed402781c31f62134463941e98d223bfc7da81e917a13bfe09d8fb1202640444e84edd80c6018439987531dba068c6ba8f01009d02ee03181350b0e069476e8f51007e3e3482b819106aa044c77f853501753e3609a85871ef3069409d8197053e3ed48468f5f8c3a132c8094f5186ae325276ec06300c21ccc3a980b50c3a17147da8d751e013b5609d806107a626f41be829f0a6a0ddc06a8fb50a66428c02d80fb038a404c6a7804b076d3b4602580490df53b2e15d86c69d8743045134e9d922225144ba87c884230b2c108824c93b7276c4fe49eb93d62822508c6971a611fbe3f7837a93bb27745084a139ebe29524eeca13218626a473a89dc9d0f1dc45e589329c63037c76c4e2b88761d722fdc5fb0ff21dca6fac2d7188517ee62a85fa9b6742dc5024da98d220d4c3a047f18c3e1fc26d2cadf16362c226b4c34d1af9302e53d89d714e626ec60589f09acb295c6a3c3c11a212c8e5e48b2314dd34ae1e88ed49a23407413a4b9386620cdc4d2477593ca0f044e58331172508fe3ba87f90eea315411f41358a5a04d266ec3d107a6418a664c29103e9329e134886f1c4a1b0419284b3057a1cca630c29303e9313e5ef860096cb0a541db4abd81b22d9244ac03100660ca23a9c7531129283609b8d74912b1b842568fe521611d4e3708aa2826b04d451a46ff9836206429e82e305c236922e4c6cd11d504d652c87870dfe172409a875317fa29523a9c75314b21e3409a85c914aa0d245298a5f14ae431c52e46ff94b21e1c5118a550ea629643c68135141a1724486894112e2294c52f8a5713ca29741e086ff0d961dc45d488eb05c60b84582875b0eba39ac6f485b706fe1efc29a8f430f520fe444a4a0d94aa1d4c2e4813514b21e341a9878714a6283452f8a570dfe3b845078413157928365298a570d962972474c2e30f51239e1238a6a8eeb40d43ba4135826a1d4c47388e9102709a45068fa50e22002c09d837b1026388253ec3d301b62c22474c535026a23a44734a0d8e26099c7d248e98a66283402e8ffe91cf04d462788e911ce29f2627c5c9026a1d4c7f6879b04d2003c1d28e2b1e860dec09b86e5075e41240f845c99f3e1722603c6eb189d2f960258be497db193432784d9190a2f9602486f6973b079444745c9826a1d4c2e48be50d122e7462c8bed00260794569804b205a0e8c09b85a306ee098c1f3806309723f5a5f6cc5917da301a62cc04903da2b4a603ce21009e04dc75c4bed8dd62fb223cc42708f12fb65f6864a973b1a241a489690de30d2448a8535180e38a22e4c1350ea617243788be50d122e7436c8d950c9a07945f690590a66406c1f34bed884e400a5f2c753026a17243cd4bab86aa2c2e7108e23062207b4056804e91fb07941348eaf0dc61b842d146f1869214d4299879b0d121b644b48d631fe117261d2878111fa2eac37887670b923f1485546f1874a3a5c58386ef0de204dc2d18b0b1aca098c1f3819500c630ba5d5c8fd074a0d245d58969061e3f1458381371ac923f636f8fc50f071944011864c8ea728d452a8783026a1d4c5f286fd0dfe296452b86d91a22365435f86c1203214d407d475391fa23b446f8a2313961d4c5f2cf9f14bd1d4e4b88941121a04d46fa87711bc20ee41e18a951a4e297429a8b81153239ac26486c90f7a1b442998a57112a1d4c7124be3813a332257ac29f04d92aee2258aba94fb29f480c48fd93963e7c57a8bc9105e288c3c1890d128225c452f8a59135e1a243c6833d14ba0e5c01589e517c63b1447e8a0f167e295a5f1c8a713292e763448d1296c304dc1be4af593963e7c3c18691105e2bd41ab890d128225c452f8a590f1a297401589e51d8a2fb2015c2d7066200ac3d34af594461e0c3488a590f1a29744ca8397067e229a55ec34d15e91e0e3c18a5894fb0f6451d48e991d204f46d94a3b8276162c7dd49318b12240634d8e9c91d31c941338e13096a1b1a473c4b30e462b3c7f247838f1a272c52e8a350f0e297c4748a2314a6018c09a8a55121a25044b8861f072e1e9c4f289010a6a28343c18a570dfe1b2c5d08ac91dc2237c24a8a0f182a239c4d785df069a16b42d58c69026e06ac4988af4941b12cc3888533159e017a4dec3271da20cb2474c9cb14ba1e1c52f8a53026a295430f890d128225c41cb87a713ca23a452b85330a6a22541348ff306fa254409d8c5892ef1dcc3b783b912131bf44a849019702237c60d8b89132a0d3c2098ab5141d23a637f86cb174222c446f88d904a2305457488e70ee226bc1dc837d0276351a3d3c2d707820cc47434783872e295c62a8b53174117ce16b8eda82fb0f0447440fb896a09a402d40cd9f0a3b8c3c1878f112203342f985df12ee28343138793125e23b45a480fb0692245c50b8b850f4e28ea07dca0d0f2603342ef89770be624bc4758839160a1d242f885f50fda28ac0be896d121229047ba88251b2e0e1c7358cf3053216dc07d836482fb177c2f9892f11da2d2441786270be22e1448089bd14fa05f44f84a7d8bbe24bc53e88ea937b1a3c34889bc94fb2c146cb86c90b4a42c2480ca1514f61a3c4804a0d92ee03342ef8793125e23b45a48a0d0692245c50b8b851479))) (q (q (ReplayFast.packedGroup 6 0x244c4b389dd084a10b4324890300bd2776758864e92cf3ac432649139226193c3258be51e15244e212842d00be23f43268903804a1bda47ec8cb16c23c2a45ec5f514763de2113cec50d1e04d42c1803906ae089c030853501ce3f2a113cf71044e077c6338dfb049d01be09a879300dd226613190b886df38841b7897309a216aa433c37706ea04dc09e8dd9075d20fe62d87729013099c59a47db9bce0df2303c13716c911e61498c84875304ec29a8fb1202603ec360428d945e29a450d89d7137637b44d04245859e0a0c1468374847f018403282b71c120df41ba8def049105f65208a2f13ae24d44d040cd802632b205bc8991eea181c7bf8967107e3974481406f826a01bc00fc01f019901be09a806f0c1602da07fc2611aea1b12037c135016e17c42fa85df00de11e43ed8a830de2418c7ea89ed01fe28f411f83a902fa23b41bf8b490fde2eec09b813d133a0ebc1aa85870eaa184434f82451c691f6e05b85df00de11e409a878f15061f6c51e89ed0c0223b45a48bbb133a0d542c385f50a660b5430786110eaa38d434f82451dd6388c1bf8e4d0d9205f23edc9ed0c0223b44e982d710321f6c537447980de02dc2ef88bd15061bc47ea8a3d15020db41d488ed11d60d2460a8b4917922c1423c8e791f5d1bc63c7813488f329b45c28a1482fb180447688eb16922c143ae903c80df04d43c780b70bea177c489803d00de23f40be8da913e905f65418a8102fa0ea44e9875910cd0ea61d4836c80df244c03783491d7e1bc2037c135016e18343c788bd0bbe2774541836d11da2a044758b051836244c2fa85f113a6267454c86c910121d3c299806f0c963b242198ff3009a07bc329840d171e11e2404c755101214cc29a8e030ca2070444a49dd869a183464a4913826a02dc2ef858712263d4401f89f50b0e17d42f8834f0c22046476c83d108d9244e09a80b70bea22f447ec5330a6a169c2d28015159e36d42c548bd826a02dc2fa85f10a6a14cc2d38efe88cf31cc32584d1009d07ce2998535216628342d5417d83e6352c7d640ff948229cc5448a1b14f62aac4f840b7816e04d43c780ff14562a0423389ed02fa3f545418d2f1fc20dfc29a83c1052a3eb44768feb1e862774473841b122505f64f68a2b150214cc29a801504d205f46da83e70d8e3c5c2d487ee82fb14d4299858b12a2314c2d486fd06fe42cc36488fd02fa1d72233c1350f1e03fc54080b7117a175c7ea8a83206a14cc29a801508ce0ee414a8771069223ac0ad8b0504f628747f044678a6a14342d485a108cd14361be8263038a26f473d832488cf14cc23385350b5604dc4448e2d0a1a013c12e837506fe0a447f0802511be07dc5e49030917b04d43c780ff14562a042998535002a09a445e83b919ba12cc85986c70d921bf447e8771118e23ac1a48b0502b61d7413d8a1d86fe3d0c34f48fd94ea290c50e8ee114d5231e3b883a991d62c141d448bd8a6a005409a858b18a604dc2d490b316ca353c1a4820d02b61a7c13d40ff826a03fc7da85c10a6614d42d08feb04ba078c1bd89731a4507ce4758b05207e2a0207fc1350f1e23f405b853501fe0ee47f581f307ce3edc0f281df150640d460585c7a0461dc20f9c1350f1e14d41dc8feb0a66119c2eb8ff303e604dc2d4836f1c5a143402781e3205e348c3648a83052b40d42e3877083e714d43c785ab202213cc25281f3009209740f1837b1a4632145b241f3809e1bdc32586511b0e070c0b1837a81ff14cc233853511fa175c05b81350f1e03fc0f98295026e16a445e837504ba098c027800b0a1a38b245ec53306fe22f41db8f0b16ca013469148bd922a07945e888090ca21b245418a6313da34bc3ae42958b560a7c1be901104c6070c0058651094a1bda07fc53308ce14d409a80ff026e16a444288891c5a1434027843304ba078c1ba82950ca122268299081069e379a442c5331fca3b7207fc535026a16ac14f837d2172098c0e181c5001626f45e8832509e6038c07f8d8683e7222444281f3118e222c45e8aab888e351a47ec13511fa17147da8d75207523f629a853311fa04dc2d48d75216523f609a87530a6610cc29a80b70f1e16ac25980b51dfe2aac7d08db507ce099c7ed8fe30fde071c6ba81df02c618742c388fc82e305c41f84aab8b16416414f837d0d7a2aaa77fceff1fe6005277fc58b1dbb00c48404c738c9e0a4c32540b7826a1e3c76a813b016e27b45408c73124a3ef454190351a5e3f843ad837f0b5a14d47d890130952012c02d837706f6070c1dc83af0ee223b440c82d713a534be46c8ae916b340d45ac4cb382763d7c7d84c73816e018c0308733026a1e3c51d8fa70c2b14cc09d85351fae406c07d8f1706f507a60c380631fae34bc30e40bb85ae0cc46d140b7826a1e3c76a813b017631cc76e86150772061c0f48243206a1dc44758b05150202dc7eb90131dfe132c6c34615827614d407281970c2a3ec480990110952134402d8cb306f93b7609a878f1daa02ec03180610e6604ec2998edd044a406c47ec90b04d223f4360837b038e1b241bf81c90c8a3c043ae88df1046274c5ed898993be229c4c44f01948229cc50d89a113760eb44f84edd8a661a4456881df203531ce09a878f1daa02ec09d8edd03d2090c81a8c730772061c3b888eb160a2a0405b8f5f1fad) (ReplayFast.packedGroup 6 0x19aa07ec66d0a0619ba07dc89d0cdd03d62d58c2f099a274205bc465006619ba011c0230f1204d2037c98b1e4d008e296801f826a007c09a8793004602dc07a80fd01f601bc54189ed11ce40d453781f39cea26da037c06f004603d407e81f301f704d43c7822701f60a5471086fb0092307423c42958b8212b47d88db507ce0ad436342278ea603ec3718fb50b46099c35e8fb107cd03ee7ed9049116a0f9c7da853501f63ec207ec0f5016e008c07e886706fe0e9471089ed1502089c7f088d915d22d645414227950214d411386c9150627b41e0875d11b214cc574801512121dc2113c53515463faa07ec02300de03f40f9420b8c4e1aca0f9c68f0a6a04d43c78fed03ca2fb207ec75320b103d605b8023026a01bc2c1878f06923b5446680fd07720f4466e85f10a2207cc2eb8fd508a62a0454183491f5a23ac5828fe10eb60dfc2d6830f062214d430e889d1ab603d456f41f3826a17c41a48533096614d40ad8fe5216609a41b7830f06f60c440e085a115be03d430e40fd826a01bc2c183490eaa23343c78325064e219c71083a10b82145c73b8e470626034407a8d870be2418c8298227084212a43798e98816f008c09a892900dd01c660a8926804704d401183b903e601c43c7829480e304d40378023016e01c407e81f30f1e27b45158a811506082c19089d315320b5c1cb88df104620bc40c8bdb095e187c0ea89b286431b247ed420b95060ee41f380630e6618542d68fb504c2082c3ad89d311be239416b8c1317260e5c60d8823105e1edc47f82fd005214f425783f507d5082e36486c080e302dc01183b9026a16443c7817d075201c42f941f3816e008c1dc81350f1e082c5408a830a1a07cc7ed86c91aea04dc3f7837f0eba237c4118fe31f6e274c0e4839283e71d4c1f3822500c617d409d85330e660c8436486e31f6a07cc351901b0d7a0dfc0e3875d0392237c41189d307272f6c4f6420b826a1e3c03780b700460ee42c1859101fa05f41c983a9072a16b4236820b07cd11b62fa818719650ea65188a4313e627644d1839712690e567d6904111d50e4e10587530b2204d401183b9016e1e3c03780fd02fa1a3c1f380630bea04ec299873306421b243718fb51f62406c35186bd03be0dfc48b81c7065e07dc3ae88df105e274c7028988864341247da83a882fb29044918a89130227c44eb89a102fa1cb41ca8393105a21cc6b385bd1f2d03f62c1803906ae415c1f3806501f902de01183b9026a01bc2c18d690f1e11b414a83d307a2418c1dc8533096602dc29a8fe5064242cc1348c61038d11b609a806f08da160c6b4802307a20f4c1dc868f0c0e2a0c01d8fad11da306c4e990630a22124c2068fb91455181e29985350c0e1b8c7da90610be212cc0f946078c9a42cc4658ffc88db01bc09a85831ad2008c1e883d307723b141a7878f20c602dc14aca831faa0a5205bc4b31fca2b3c65386fd0d922a044638a8280e30e5c4e94023804602dc23689ed145601c414c8a83147a181c7de899d078203147d688ed11d6306c4178b491032372c57f872d1cb237c42ac8d3305c229bc4b08a9508961e92303ca8308da01c413380230be60dfc1ba45f3947a27b4515899d078224d44e9446d80e20184032802300de04d437889ed01fa2a0454183c108da1432257ca61122225144ba802b139911b613383750a6a14cc02e88fd128e254207ec5830d3600e41ab8e2f0c3638d2038c02300de04d43c789ed00e21a6c2364071826a01bc07e878f004602dc2c186070bae202483185f10a2214d42298015095e0ddc1ba807104ba3ed430e44af9faa3ef44f6837f1eee18742d684af151217cc4ec44af93da40d40be83c112f505f61e0817c88a7144422984af1c5920262c180630bea04ec29a80e5032e186430d85ab202630b444c4607826a1e3c51d9063096614d4299801518a6162c3038e2481fb008c03781350f1e27b407e846d844a2a0454183c108da14368118fac88db14d47f58c5304d223f40e340fd826a160c4804023816e04d4037802300c203f4236853501c511b603080651d91089e030806504ce14cc1be813d111103f61a7846c8047160c6b480230f1e3b5483185f10a2214d407189bd065a04dc038822118ce0edc6ac861c8047160c6b4827b069e1e3c19283271daa088465e8c6701a214342f8851106fe04dc2d08b650c3a21bc01180fd1faa2994541848b206a10f4540875d1646237a05bc13500de1a3c3c7892d016e14d44ee40b7925a089c09a878f00de1a3c4048885044a22f405b85351205221629a878f1daa160c07189bd1d9201c42d085a70a221872404c92d044e04d43c787531476202429a8885208a143447e81371aea3aba496c92d041714d403080650a66017410581df1f6524b603781350b0635a4113878f0d1e202445e80b71fca24b40ef8be51226193c633842d004a013a496cc351fc9244e5f28b64917b1a3c2c185f5027614d407281970c32186c8098fb1085a22664968488901328ec05b85f11225089e09a878f00de1a3c2c18227117a259c40489dd027a0a7c44c837c93bb27d4131837506fa23f409b8b650c992026032826710120aec4ee8b3713e927764ee8c5293eb32b4212805c93bb23f47d949679d8a089434785830f1e22f483185f10a6a240c489c4b303e6171407f8fb49207)) (q (ReplayFast.packedGroup 6 0x101c33545018a022972284c2151ee1141619e89848a0328d44f289fd132a2e94257c38711b620b2252c57d162511ee5f486c688db42a4500442188ca0c821f4c215069a0ea64148c4c874b270449c89f686df1b243258fd486331c8436342d5940a255c4f642b181ca0a563c48f9e851b0d5446a41ab82c206aa11fd0070d6d04fe030813e845f2dcc00541f197be1dba072c0250bbe008c072867d0f1a07a40f88b73001617d409d819507d20df42c5822f06fe070c37e8a5f0ede23ac5828a5d1c561d7411dc6c9197107c601185f301c907a628085050cd503960728025004614cc29685a71fda07a4030819506fa162c0e287311afd07a6005826306fa143415e868308ca250a09fcaf506f9043e15882ad0cd903ee15982b70cd903960128023027e01940318fe50b4e086c730402581ca1e4c01240f5948627644f9872d1345009611f80130046039407a81e900ca018c3c7810f0d0a19dc11d86f3004a03ec0f88e2110ce0f9c2de83490b560c3c18881e10e5507c62528b4081f7008c07280f500c6019411f8025021e1a0c33b81e90f1e07c410d85bd0b560a341b981c703922a044e98fd501f62a62146c21b1ba107c601180e501ea018c032823f004a1e3c0f4810f0cee1bcc009823b0d0a0f9c0f8828d1992071c1b885ab09f613fc339428d86ea0ddc12e81370b522d0402741f183ee07c463340259f6a168412e8d5906f60f9c148821b0049043e11f8013001e008c07280f503d20194031878f01fa089c0fb820f043607040e283e706fa319c2d0810f052a244c326410f8de6043c16a81f1168238820f8c37f1faa2a043ae88df105e352c0f8410f8b06116c28887551d9e1874087803a848329944ce89b71bda285a11fcfe501e907a62eb8fe481eb03943c980f482fb098436e86c081eb14b47f6801301ea008c0be868308ca08fc0f4806700c204ec398837b038a19ca0f4c1c1038607a4339423f8a5a3fb4009802302fa1a0c23280f501ca1e3c33b8fd5001e0dfc11f806700c21cc41d28673176a0ee40fb8a810eba237c41781f11c422b142e0846c83e307c44e9423f86fe008c0be868301ca1e3c07a86771faa0724540875d01f7237c60a80fa82fb3fb407a802302fa08fc033806102761cc41bd81c50cd908fe0e081c30cda07a623c837482fb008c072852d1fda004c07a83f508ca160c3aa800f0f1e05f40f48e2107460c1c70c85c10a2e019c18c8c2d092507a67ea837f00260fd4232800f03d2332403380610e6208bc3368e0b077207dc540875d13a6237c41781f19c0a27b20f4c20f1e221cc4158894708f2090411f417d81ca160c009800f0f1e008c14a89130c9a192c0f18f0b08ea3ed40b1861c81f728ac5328e3f084103d60118fed001e004c07d86830a5a119407a800b0e4223ea07ac02301ca3fb407d852d0d0619dc342878f01ea3fcc1348013001e04ec1bd8f170dfa19940f481c706de0e840f840fb804603943c78fed01ea09a4296850d07a604ec1bd837f08f61bf407d817d06de2a8c710417d804614340c381910772004c007859103d2160c3aa832f02fa2a042e38a8282fb083c28481c702fa07241d4877111da208c4e982fd05ae27b20f4c18703220ee401180b7007e0a342c381e9165a044a146c28d0b8e0ea207dc02301ea14340c3852d0026003c07d8ee50b063894326864b0b3e070430e84750cdd11ee13480f50a1a04ec1bd81870a5a004c567866b0cda3c5c2cf84650382193c2c183eb88ea187207aca3b07d503960118a590cfa03943038b7301ea018c79c80fc81eb1af40118a590cfa181c5b980130f1a03941dc850d027614b423d86f108ca12bc07a85dd1c420e841b78519059e185433487468c2b0dfc33686fd0c291776007837b03860ebc025902d185d03d660380f503ca17740b39024895f003c1a981dd095d1bc633e866b0cde1bf40e081c506f60dfc1d18ad30c2b297c3b888eb160a38ac52e447b8c0e03947f98a590f1a008c33e850d0a5a04ec35e801307721bc41bd825103860714337866d08ca1bf423d861514bd11ee33e866d0dfa11ec52f8a530ee2295c52e88eb0d9618844f3447b8cfa19b43378c070c9e348c23d873b04911bc66488c2f0dcf012c64746bd8c0e29643c680230cfa03941dc88130e1e09a449e85d70cda1b0409b8ff303ee1b241bd837f0d791a6e34d89e48d7b29743ae86a393ca237c417869b9c0a272a30ac9e5135e29744e58db10ee1181e0118a590be719f42d145d789661c7c56745bd89fe13ec5da45a38a6614d4229450d86422c6c563866c88f30af439841af8d62401c3b840e58a5a29643c68535004619f4072806300ca1c5c07e8b690cd6117c02f889d12a2083c10d81c518ce0df409b837f087a19f412285d30dea2d9452e8e2b11be306c5a48a231c8202341898355146a27945ca899481cb1e3429a80230cfa11e40098b73045e002c387813b053e0ddc1be81c3038a19bc23280e5009605a461740e5876e353c257835501ca06bc0cb44af882630ea23cc535004619f42998453806600d43374421998628521fac66f0cd60aec39843eb92a21c84005422f8cda08640e2822f1e610e9633988fb038a08ba1cac6e70ed10e4e1a68c4c864319bc704866a816f1a142328acd016d0a5633b8bed03ca322207dc46501f62b42113c4ff09f6) (q (ReplayFast.packedGroup 6 0x325c6d5862300f207f43d480cb0f951d863c980db0cfa163403846e986f60dd40c68db4898b277c50f8a31140628846ee8ae10ee1117e66587ed20b905866df85411436106c53441558782278a06dc79301b6079465c86eb0dd219f44b4835506920cbc56987870e6e3c1c0fb81550a4a30820aac1550166090c8128d0b125623b441785d682ab24544d789e514e6297206dc67d01b600443c9876102aa2ce41a483e902c20f247838e0b08c2100422f821d0b1a00fc325891103421bd20b0c79301b61cdc0b0415581b60554230867d01b60554200864b0e6e3c1c3c984c513c9055633e88e714da05523b0c52901b5185642c8a4089a71fb44ab41559b1a239a06dcaa30cfa114c48a8c590f1a1e4c29580850112036c37a804f0c9610b4269815514c21c5c38c84651d79055659c83490b1a0c4430a8a7d0769036e3c98aa301b61e4c3c6867d08a614ac29a89f50baa2a8c3c3895901160224042891502aa2aac3348615035a05ac1d18ab106260d243b0461586aa0a340d58614956327d42ea8959035a05ac1838d1b0b1a2da410e87619446297c52e8e331255055621e87930f1a19f4229852b0a6a27d4551878712b20224042891500c601842328155043e2ce41a48b0908ee0c441dc862b06fe1b2452f877311da23ac5a48b050aaa1d8452041558cfa19b439b864b08ee0552555c66d01fa1c640044aa38cfa14c42294a7b966623b44178ab094eb38cc3b841618cfa192c38c87171ac631642008425084e0034337803f009e087c59c834902c229d42978a7a94eb035455140db91ce1c5c33e866f1c1229b438a86fd196a316451a8a5f02aa29d44f2834904361e3439b864b20be036c212842714f600fc02781a181aa0684551c0ad0221036e2068a5d0692225406d8a7d1612422c4768c1b0a8e288c29e85ad1fae3b5a53dc529084a163253ac8e70e2a297c33e8a6d135e19bc0fb87190dfa0c5c1e08337043e25a41aa8995018a2f343b84a6d8e6e358a262c1f7146a0c5c33e80130802115c576864b135e087c37486f50dd60cdc14c8a5d0f0e297c1e084c5063e175c0628bab1329131652f83c1028a0cdc5078a3512e22504486882d105e21cc42288ed058a2d345878c4712b22a5429387bd082e288a0aac793167227943aa8355132a28d4062878714be0f0419786fd0ee223b44178b49063e07dc5cb866e80e31e4c3c68a5d167227943aa8355132a28d43c38a5f07822bac4d78971128224341978a5314da1bf438780710ee2295c47688eb0d9618844178b0516aa06bc0fc8ab71bd22e840aa84c507f60b8c5504a6d8f261e3452e875515d626bc59c89e50f0e0d541978a6d14e7265451a80c514be0f044b88941121a288c649884511be23b41628b4d161e311c4ac82b113fa34fc1c385b707dd29b64f28995146a031452f83c10cda07dc18f882f11da298e6858b4c80e31bf4387877114ae23b4365807094c319b43a3810f043d287616b8a1c94a30e5c47f4a3b853e3b4c1bb4a1d87022c645c64a158fde0f9a506c0d91f9528060e08f4a888b11042228a9693ef14bc44e830e93eb3b5c52e447f88fe00fa4f0c5f71ec118b66c5862d0dad27766a882db0dae18be317884e93b70e5c55f49d18d0a0fa242cc9e1107a27e225cc22709710fbe1f783f1058633e222ccccd1d9511463d688590aae1554613800308a100c600981dd12d22d9c005803108b23b3a018c03101ce222e0ee820d04950bce58b8e3f160a18841798ba08c5719e4325459580fa0544550424384861fcc0f283aa848702cc02489db04860c540f289d10b290eae29483aa8b2b154421483ab8a56222a121c9c11346276c32389f30672012c1bf83ab1c422a245058ccb0a4a14a4295852705be290c48a82431116294455b867703ca20b4315864d160a20e436483670b2a1d82323c0b306922ce418983110c8e05a42a849db8af2297a4e8cf1d14bd2706754803f126b02cc1aa85811e5e046a05dc0bb1b4e008a05dc34d01760394665835313b227cc51883571346282c1c08935198902ee1a989d914620d344f983571346026c5288a5f0f1e2a241cb85af017526f61888e2301660a4c02749898cee03f47a342fd872e0f045c0827911ca208c41787b705fa36bc6c94981867e0f046678975905e09e24b3ca071caa2752481c7790ef6065a44cc899145905be481878902dd258619c899e928b144462e49398e4a4242496c67b1ac505be79d8902828f05bc0a38ce292530b643e849238d9e1b443df4911801a1082481cf9f14b52406203846491fb28d44f28a57132a294c16f8ba50c421d2a47dc81d0ab11bb6376874691cf19d433548db93b62952466c1c5043d0a16142826c918f08547c746bd81aa1af245ecbfb0b451ad612b86b4916b083c07e48999432106c53348899b8a288a442c677064100a60148c2690df27f451a89e50c5626522ebc5d713f9219e3438dbc902714fc5114809841a0cb23b4c2151e6517fe37a8f9c85970b2c2ff4753807238ba39dc9731e551cb67f389d48e571a4c7ab46fb8cf231ca379c03b09191bc651a8bb714a51af61a3832683cf0b340f3824e8c2b00fc088460783c619322f9c2cd049e0a4c3a345dd86a23c92233c227185a192c5f284668baf30dc4f245c794f2299c3658a848b4f115c24445a1a04a0e84142837a8a33) (ReplayFast.packedGroup 6 0x7b4218804e958b19ec7924abf8cda03f4398405f8a6a0176299805b80b6017c02e885c89a712bc2694ab1999a34e2555c2150d0234e238cc7190e2e2172551c45b12752a7654281f1150d29f61a38ca894e71bf464648558b0a00e442a4a6d8382087a18ec0bd063929a60b98ae11bb9298e2f08b4b02e529860d2861c946302b41da403188aa00c23b4c3db07ba1da442e45dd8d26177250dc8c7081e08545468ac703220ca2154c76f05521dca501c5e117fd277634788cf085e38642498617183e15420d6c3dd10b9050e0a181ad02d5260603283e692bb0d24188491182821fbc1f3837691fb00e474748bb9e96102433748878b6e1b3c3ad485d80123efa32fc03708e113b659d870909da197a42cc95d109d215628e869909211d863b88c9d1b5900366ee85e1193d0026006800900161d8400a460f8c1e245a41ac2d713011f762c187dc90530f0419882d713b51fb62f08bce8fbb1a546b5460f8e9e183c2484765815e069c08947618f264062380c353015518ce67587548ae715ac58a416982d2176a069c5cb18ad00d622e84051d9d00c62b9803906a2035c0698031006918b65928b808b47334c3b741fd81560d240fe43f588ba2f5c68c84f907e914661e48f1f0cdd14060f5864908a700ec249440f951a118410a867b01fa231c787845318923c347184277869a32520a8c49b0e021ac2001cb0510e624743ad853d04fe054426387bb0f56011c3eb8855117609dc001809f05ea1404316884e8007000c03e8633083d09de439853d098e213420d840f0dae140404f807d00f6213c35682768a0321cc29e84c719be27743d042939abe3612019c793006606a63c38a5e806702ac1a983490eae1dac0d480330f26036c33e8a5313ca216446c8ae914c5056e0e283e718ce0df41d18140815700cc3c980db1a5a1e1c3c680ab0526140452e8a231a7e237c60d882f0b46146451a853d11120a340ad82268a33306c28c45a392b214662b888748a030a4c055878d0f0e34b43c982b112b215c42808a5c85270a4c3c68d2d0f26297451a8b6f0a031e4c06d8a53015634b4019850114ae2a4c59288748a0319f42af8cb485271e343c98a5d01b61e4c019878701560a4c146890d128225c45298a5f14462224773853d13fa21c460d82b115d2212458688df148a1dcc2cb875b0eca12fc55242938aa6036c3c680ab0cfa34b43c380330f2616341498a5d13ca297c77389fd07d2140446f8c1b1692204c2ab808d017a2bdc46e45018f26036c529867d00661d6c54986c914ae37ac3878e0d14fa2da2239cf351db10fa610d83cf90520c92149ca5f132a317c5a640ab8cfa34b43c6878700661e4c06d8e850ad202ac4f28a5314be265452e8a350782031419c82930f722d3436588ed14ae1c3c649429394ba28d44ca8a5f13ca256414983cf08e6349469f40ab87d234b42b4867d0f1a1e1c019879301b6149c4ac850114be297451a8a451dce27f4055887f16922c1442688ed0ebe16640b9837f1b3902ae0558555087a2ecc29488948a03297c4ac89e514a629743f68a44844f27944ca8ba513f901c628c82271c6d00ce280852700e20d2406d85010b4602ac33e8b390ad2235c74287870f26256451a8a5f0ec220a410d852900651d861a48d4f1612086c05e88dd011a1d643ee8ae910fa1dbc2ad86fd18c91d664d78995068631022d1c07107d319f41f4450180e21e3433e8b390f2627d42808575051a14cc2d1821b1e9514063c9807106921e340ad89f480e31e4c33e807115d61e3428085690a5a27d2280c0710f1a19f457587930a020a342c089f50ba714cc29a8453041e3d2a280c7870f1a1e4c06d867d13ca297c4ca8a35052627944ca8a35018a297c6ee8a45078229745298473105a20bc41c88ed0ee22d3437e83cf0a0227f436487590d960b7c1b28cf514ad11ce0628a5f1bba29145d28bbb13fa0f3e68582b08527031419c83c1110e2d2441a88ed063e2d5c3b84071879e0a4c33e80db0a4a01c2149c3cf08e60a4c2a4831485270f3c2b4857d0cfa036c2948f4b1cee070414582930ba6363a239c3cf0afa15a406d867d0ea211cc186829111ba39dc270c0131e9511ce1e787510a920c4a1e7c78703fb1e340d4c67d0f26036c3b08eb70aa624344a0897114be26bc4ca89e51446294c52e8339078223f42c882b113fa0b7c1c381a90b6e07f441d884511da0d9c162892b161e05e41f741fd93ca27f416f8995067225c44a0882f10ba175c1e781f703fa2b6c5078889006e11bc2398dc909c22a720d4c9e505be0ce442c8ee71de6237c278882f079e31c40d448fd8cfa1e4c4f283c114ba036c52989f510b2237c46c8c1b15d21dc437e8cd510eb288c444853c90b334fc3ad8a930d92295c3878deb0cda233436047ed969a1ee447586c90d96213452b85970e1e340a3b0c79301b61d8415889590f1a27d43f68a5f132a2794511828d169a222443a88ec8fdb1e4c3b082b112b228d452f89e5148a0f045dd8b4911da05ca3b0c78d0cfa036c3c98761051a26bc4f28a5d13fa23f4485870f14e51d863c980db0ec203a43c68a5f146a117c4a08971135e283c4f28a5d1446294c44489fd070e0cdc16f87ed10762114476836506ce0fc48458b0f0546051a3f6c9e513fa0b7c19b89711282243460d882f169220642a085d703f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc52540bb817628ac3088451874a26dc19e81d521362a0c1759015035628f41cb85271496178422889ed20462d32228c631069e0a4c36489250a5214ac02d821b04d20c943018ff281770bac84d8a83035628f432a80e912f2253c48d85390176103420d8a170b123fbc540879b08a2292c072901506ae2d2c47e803913da186c7ca882888a30e5c2f08cf1123a0f041e283c311be23645a48b0d08a102ee29e86110a720bac84d8a830eae16bc3cd8a4b0b0e039405d90148cc70754274457589fa2b3a274c279072e32020d5cb5f11f606ac197835513da15d43948683163a1e243c084e88aeb274c16b865515063c8c60f85658d0611745398b1c835723ec4db8b230a5a14c45af857511aa346c53281ab01ae15943318673128607040e2872913ee0c4c0b28aa714ee188484d81f713da0cdc0ad8f230e962812394c655183d198e68d89ed0caa1bf43948f7d183e299453b8a831e461dc447586cd0c2342bc54041ab91aa285c2928a2b0aea346c532841b11f600fc3aa85311f96045c08c80ad0c22159c23186630356069452c41ab94ca1494515852d149606ac27d878f14ee3f545408a911c7918463088d7696bf0d3c06c8b5f1645315e0ca850c988f11745d98b22988302c46c149f98afa03c245aca550c83334452f45d399da1902299c7190ce1138e1e089d8816f149c05b43a58b0202ee1ab8da6816f008c05b835711aa008c2968c40816f42bc2e980b702de03943c98a5314ba3e6c46f8a570c42138a05bc5350a66008c8578fd50ba61a140b7805b116a083c336873108f2018452c852d00461a1402d820f0cda1bf445a816f01ca02dc0718583189202ec22f877111da23ac4178b052096365c1d289f88ba742bc0b780230e021e6c0118e1b0d0a160c2b685d298831a142e94c3b869a369a617ca05147a26743ce89ec95170d4c545446188c219aa610c2b9044919160e386450c05284660f898b0a4a14bc5918c2f184228446088a5913a6246c4a789790f1229943c78a830c3e1e9c5404c21a15e30bc292852d18761e4c4e98a4b1236253c4bc8a2b150230844db4c3b921a25c44a089cb14b227d452e89af05fa06a2617ca0d184f27b43c989e4941b262c591834f141a2af401f4c1f9316307c50888fb14dd307e60f878f183e3b8c6138793136d309e4c5803f141a1e4c292852d1496246c4a7897914562a044f68c218f1216bc17e8a82941b15d42928531069e283217ec2d7067a0bf260fc98b0a4a14b448689711282272c52a89af067a307c1a789e505ae349c4fa8a5d14b21e1c17e8a5e983f262c2ba8d2d14b130463488f90931730444c58a58983b3b5c7284c1193161494296878d13ea272c4ca8a23148a394c52e498b8f261e3c4ce898b15012abe66b85b1155e1f7a4c5c525145614b44e98981182114164c58505130d262e19f8343134901be4c5806f137d13ee591826509f52be6391872510b9291e097837c935b3f4c2318bb48937126c79f4901856a341448083188f67111c3d98b84935326d44d48f4d1359219657c8a4689d315c4341845d0f361de43aa85671f121ca406b835880b313a412b881110ca01642f384ba980f1a2c6034c13960a21343af859906fe04741bc4c0b950628145258a3d0bc224ba49cc93916464152604c6fd154d2f1e062833b17762f1c64b4bed818a0032147c35303d624b4127828f17d927ce4f9875497db07ac6c44bdf8026419a5edce170b2d2f5e213804e97a30a2c1674bcf859e1d1a5cbc0a5068e0c425c6c0a906292dbe054805a88eb11d47d54a4386aa161c68d49f38ada1e6a143c657015204cc14383768caf0d5432b47418db23262242c6910e8232543278485007923ee3428d30903723ec40d43a9842a1a041d449a386963e2a1d5ca0b0a4a0eac5218b6f1d52077c4d18de30c9a193c54486c90a8e0e345c6827711be27cc4178ba496df149c17580f316dd2e363ae8a8896df192c3268df91196100c27f86c094d729ac29383ab01e62d9e134864b0c06100c71240f38db22a0a078d0270ea9028e07880f300f2028a066c0fd0cde3d2c7fd80cc96c3004c007889d0cca1932389c7110e2621725acc187030a0cb25abcd3d0eb52d2e343834d0eaa2d062c1879a966f26744f68a3d165b03145344b2592f626062d78a4a92af018c4c04907920e30244f1474b85be1d2c4ab46038d8213fc36240e181c201941338375057a13ee297852d09a31b0436384d1096d0386070830f06223764592837a81c30d240708269164503861ba837b075e0634070885d0c061c8c3a8856709f61b1a592c52501052c8e29888f78a5e016a44ac3971cb522061e88dba8ac716041aa80b1022d0ebe1bd8375031a0f9a11ecae11cdd08e63c9836d04f6161c3c9889500461dcc3b7897707721bf41928327195202f4068805b166a102c15986bf04421b2464a823d047228f447b804b0ac60ebc1bf8a810eba220446f45639632046c373856306ed2256294877312ee0ee444a80d1064d2c666348a3a83c340a418888dd03c20ed22b0c34912d207ac57f8e29167215840714b159c9e38f257fc3491c5201840c882211a9d2bde6df853d082e02640498dc295eb09a41bd472b8a5614a402d842f0e552bb65429033150d2bae42e821904ca1c8415f4adb8432251c3364acd830a1872563c64d0c96) (ReplayFast.packedGroup 6 0xa12fc873017600540118a4b14562a042d780e912f2253c48d81aa82b7426c0ad40039236253c4bc80bb14de034450b80151456008c5258a8113da1e244db825f13a60d5419b8201007e000c6df8871183620ac46288df1b662acc313891d077229dc1bf8c531645000e05d80150046292c51585af01d225e44a7891b011a000c18e811684bf0cdc2d7839705ae2e0460e8b3111be027404a8c1b1032105c3148ce48357000c29f415b950602ec00a8023149628ac54085af01a2285c537811b13a60d540d58239147a09d44f6848b02b618046278ee711d60dfc502884d0b320c4408e80a515ea23da0adc0bb01a2285c00a8a2b0046292c54085af035609d44f6848b14de2a0c11c8a3d0236274c2ef852f1646056c21b856701ae217427d894703ba079434f415b96460d540ad825e89172a0c5378979129e246c53b90351f5a34445d4897b16aa23ac220839b1a9a248a12fc48b04be070c134831314620c3a245c645038e077434f415b80ca018c2988b230a5e008c44e81c502b627dc7ef837f164a3874301903484eb02ec53780d1142e00540118a4b150606ac11c8a3d0236274c54080d917a609d42ef852f0ace2c8c21e8e73086e140c0e28d110d8e29da13ac0bb14de034450b80151456008c5258a83047228f45e983550ee623ac582891d06fe2e5c4fb42398bc239c40b941ab8236274c1aa8a83002a02ec0118a4b01a2285c53783b9077e352c5848a05017a03643cd8a3d088e17842ae8ae10471046e54180bb002a008c5258a2b150216bc0688a6f12f2253c48d8b8111be20bc5a4802b13da0d3c08d83b9064e32a405e8a3d0bc2402208dc91b12f22a044a78a83002a28ac05d8023149629bc2d78b8111be20bc01589ed05d603446788a0d1479005600a85271495005600a89d3023627b405d8a6f12f2253c48d8a590f122a0c2928a3d0bc21804476882f0f1e00ac54040158236034405881850a5614a45458014830b00fc2b183550b022f840c2852b0a4a039a08dc58101a202ec1a787550a56046c4e980b104f614a400a81e515161a7a08dcd4321362a0c0688a17017629bc223855305d614ac2c0834f0eaa29643c785271502292c2f0848b11da23ac5e48b0504ea2a6453b86c90356046c348901489171e3c541834f017608e4605427b816240a20d5c0d1017609ec34f834f0f122a0c50b8a6f0a4e14ac5258525147a111c2f08529002a3a4c10683b915f605cc05e8d1d11d90346498909b136e02ec53780d113da080419b861112f2253c48d8a831a9606ac23f8fcd13a511fe4ba8e04835703446a58611150626dc05d8a6f13da080419b81ab12f2253c48d8a650c3e39d4384870b01ee274c1aa8451149611fc51e85251456122c1bf8311061e195c0528dd9122201841d7448b8b5e313c3af85e711be1bfc3e5447f8c3e05cc71c88ed05c20b8c4178bc9063e3f7459040f7866e0b5c33140d1835626dc30880bb069e3b1406880f713a629643c480bb08a2292c53281d5067a0e5c05d8a6f12f2253c48d88c905261b24492811b145624742d788df16620f564118d571aba0b746bd830482370d3c05d852902350c8e2cc859702920fec55040f794b202ec3088757035603c451e834f0b12114452583d501aa02f47628a6501a21e2454185e1047223b44758b490d9a157453b843d0646237400a80ad01ee10140a0848b11021444831432391d61b3453b88ed179229bc23f81f70646242473f447f802629bc47688eb182a1b3453b826902362e2c0e343d5869e0ca471481c1205202c4011853681e30d3c2c480d914fa38a41ea8ff313c203c20d5c1ab03c3426c54141ab8c2228141c380bb01d206ac05d81e114961146293802283c318443ab8ec50b12281457289d31672114451e83550bc23b9c2d685af145602c40f08551090e24d2228c611140a2b944e983550ed60e1c3ab8589017603a475b80f1035603645e9832713c238a410b8c3d1b4a159c23f9056835728141df89b714de25e44a789ed1b660b7c19b8201191620b441787090e1620e44228367028e0fc2068c00f01a238a208dc05b04d2180c36087331fe63402072c76707062c1a05dca590176306c46f8877157221c4574909b150606ac51e865501d225e44a785870f1e2a0408d8a2b161a11441aa8a431c3629944db872901ca292c73c85e10b5e05cc1e288be8e53306c46f8a651bd239ac43d87b710e22ba44bc894f1236281483483bf070e24bc2db85eb0f761ef43e387f50586067c1f944519456237c84d8a8313a62a641cb86c9123a292c072874b140a2cbc492411b8f1e2a042c3811b13a611443948a6482370e9405d887110fa426c54181ab147a0a341aa8527016200fc52588d5022d02ee84d8a83035628f405d89d3051a0d5452c85870f1e290c6d38a8114ca00fc08d8527016233bc2b18be1149640a405e86191ae60724006855106fe1bf42068be91d9a174a08dc0bb13a60a341aa8a590b0e369c01f8a4314ca1e3c5408a17213606ac515841b0a7a15042d7808d1496046c08b80e5034e06940f080e7001e237246ac0bd1bb902ee175909b150606ac51e80bb14ca19dc3948a2b0e96292c52c878f04f62a046a58cf08e97426c54180e5202a0d5c64a858719d11ca6175909b150606ac51e8581074a346c1a78d4b14b21e3c54090230a4e)) (q (ReplayFast.packedGroup 6 0x3ba2d3ceed165116961a686328b2b37e43c145758b021d522b9cf8513f913c6278829d0f8d00d62b88b1300761a0c22e848f0a4a00d22b1c1e50a5d15862fc80d70ae5155e1e28c44835721cc0d5430185ba0254180454d8bc23b9a29ac21b0a5d0c8e00c832287df0d0c1f7447f866211fa298c76b189d14ae04c8aae89fb0c5c53d40a98aa602a227bc0190b2913ce1988a1c8903004c60841fd80263e420a8c33f112905063138150827f04e409f41338e0207f200fc16f003d016e099805a825b04b402d41398272016a06ec0dd00b5029e053805a814b029402d413d827a016a045c08b00b50216042805a8113022402d407780ee016a008c0110281003e007814081c7003c07140e7801e039a18ece4f12390b4e0cc861c850f07945914249815e173c5ae4075804a1b7c36c86c900ea03cc0048a810d2228ac271824913920e5c54c833f04d7229c46f4249962a026c4e941c78bc2278a0a1ca171cde28f2004c0f30e561a4403a80250dc635d436f86d90d9214ac2948ea900b6077c32785470a9a152c13b8c95065e09ac3c48a5d139600f400483b1213e050c3ae806111be0b4c417824903ee175a004c00904d21c8c59a81c7077207dc3518a9884d703cc348852b0a52016c0ef864f0a8e09dc75485250e5601d401286df0db21b243188a8104d629ac18e426b947a09ac2f08907139109ae30088ed169202a2079c481097a03cc292826a81e71b6436f8a810db21b846ba8025050e120425e84f709e603cc03a86c90a4a40dc27e85e113922b944fd44fda13e316c4978a0489e715e42e785290a4a14ac02d84fb09fa187405a84f309f22b3a27ec26909fa057409783750c122e642ba44fd8b16097c27e8ff289f7058c0ac8af489ef1b6436f82870f3512f636f86d9150201d436c89d30db228ac36c84bd09c7000c4ce44bd8d921b64012809b162a292a079c28701e5120636f82870db201d46a58a811506246c4a7897914de000c4e989b713da1414100847e88b3138c4df43df9236253c4bc8a811506000c4e9899d13da3c8c6fa8a2a87af000c1ac4009801e004c70980091cfa0b46097858a850f1b6484d426b9d8a1a3c2be842f007635b210cc0af0b02044a054cafd0902155c5c280c5131901d605480251aea1b8436f86c9122a086425e803b04d638843c482d100ea1a3c1eb8b230a5e17544fa828700b610146b687510622023452e8c1710250f5e0f28b9d12a23edc112407584d602a43708e2105a21e2401286df0d9201d4629877f164614bc2ef89f514ba283c52a8a351d062e1203ac6e10db202a4135878900ea38841688219122a00946ba86df18420f641eb877d173a217429785d5050e016c204840b0a0d0b4639287230d7600241ec837484d709ac3a78fd884d7086448a80251aea1b7c36c86c905a20f7c22c81e517be3d141bf8a8104d6361222cc52f13ea116452e448d83ca071a1efc78901510b460548789122a12f401d8219015200946ba86e10dbe1b6436482d109ee0f7c27d85710afa14dc51189f50a6a1924746848c89f700ec3648e2f0926149420689f5214a27d44388c1b1056237c52a875b13d513de36c86e10152086427b82d1122a12f401d85310ea2255427d45358c9e1034212853d00b6306c5c688df06fe1d7454044fb8ea21de4717860509f514c648a84bd007608640548f6f0efe1d4439286bb1c5e140411281c7164513de48a84bd0076086405486e10db238743aa89690c922c8c3c4852f0b1a0b44246840908d224dc29842d185a213dc298c3df1edd14be295852900b512f610c80a9122a00946ba86e10dbe1b64364878917563f344e089f5150211663ad88df04d720bc46d42198152245437186e106923f6470e896915fe38a4044856100b62eac205821907b6116449c421984d6002439186c6815335d437082191c422eac25e8349175a3f6418880a90ac112f610c86e11756388401286d904862c8c1f5448b8bc23cf2242c7510c390fae6a5807180e22a0a1d5c15903462852121c26903ca314c7db83ae843308640128d750dbe1b641218647063315e43cd42438f36117c12180b30d92173c2bc83190aa2149454086430c921d547a2832f06fe1d7446f88d9105e2ba452581731a0d0c661a981eb090a161c64a42198dbe00946ba86e10db21b2448a83191fb23874540891506321e6c48b87550b0e27cc4b482190ac238a405480bd06220dfc3ae88df1692292c48c8ddd14790866333898104310c661a48a81043209964c08a2a84331d6c46f882f1b6503f65448a0913e229044dd8bc7134101c659b8a4a804b1b7c0b780250db21e6a02ec1df20c9009636f86d902de1e5c005c53500ba002c0128d750262149c01186770b52099438f828901f9002e3718fb51aea149c29680230cee0c642d584b30d7201c45fa83c90432160c0e0800b0c9e068c1f543198bea17c42d282658012099418c4219802608644c4431d87562762012c02504eb149c1584025804a35d409b82750bea17c442e85a504be3f8a13ac16f0dbe1b643ca425f8b162e64567402582de1b7c36c8527004a1e5a0adc4250b4d046e42e871f16d103462b589e0802b167425e84a08007000c2c38a5880073fbc05d80150046292c0688a1714de097c43f8003147a39bc0f0400382b63adc4e98b511a620d3c4f6811b05ae) (ReplayFast.packedGroup 6 0x1f743604761923a20cc6df474f811a257227bc5290a5e09a42b6860309ed18a61a486290e9d1ba6134852e8cdb0634007460d8a5e09a45538af48adb1b0436284ff096d13de37383f688df0e5c233c5af08c717840f8443f86ea1ba41d782b90cd90fde1ba83b587a60f4442e439380ca0184304431d922e1e6a05fc0c3017e2a5a16ac7690725023e782842f0a5e07043274087869e15d2017cb230cd619b4231802e8103078403bc61100e301dc51584e300e2274c04d89791236253c4cd8397140a0ac418e8a4a80e301dc3b58a77000640d404786fd0102021c5fa81f71a960b54158807119f6175a16ac4e313da0ce43b58d4b0ae60b5416f84d3070e20bc355408789c602044f68087147a031403b8a2b14ca1d5c7ea836f0562292c6ee8c6b1c790dbe53b8621000630ba11bc5af046e3772043d035010e0d4c6d3856d14b1021e53280771456000c81a8035142e106c2718a770c421d5c7ea808f0dfa26dc01b863911462184632846e81031dac0478b390ec2023c81a86fd0cd6000c81a862900ee02043ab8fd5010e29dc5328621011e2ce41a48a2b14b2160c50b803d08ca106c032850911ba02343d1408794ee2994310808f069228ac81a86fd002619ac22b8723142e23740468b868103023c1a480770eae000c81a876b0dfa0f2470f81ed087a27cc51e808108020dbc3258be51c4e25741bf83b50eba0ac446f8a4b169231ba040c0770ed6023c3ab834913e628f459c879b0b06184c30690350dfa0f2421e896908ce28ac232843f161202041fb8086887f01dc515876b011e0ee47e882b1149616bc7198172810f02f404385590b5621fc5258319960a247203bcd430ed601dc4e9808f06322ce46a589ed206a1d5419784e30dfa03142938a4b0bc205cc476882f16920c7c5ad855c86331dac3ab831880ef1d5c3b5831909c625e448d894f011e1d5403b834d13da20d46a14077811e40d43aa881d04ea292c1b1876b0eae1e6c271833f072e0bac53b87050e0e000c4bc891b129e1bf41ac87a507922fd421e821b195a14942008a3d00ee1784637887f16922c1442682791c2a2a621c7c55715c23962092c3c503363e1a08fc43d18dd028e0618124811f3fbc04780a30a5a28f2051c08f014609d450240a394ee138c4458a1710f61a144db8037011e19dc5328a811faa149c4bc894f0c4228ac20d87a3124e30c44518ab905ca1ed443088e1082e10fc3ae838f09ed023e540887b0cee29643c48a6511161a1453b86211faa253c48d897909c6285c4db8a4b15060d0c01b8d610e0e1c1405188df11b2238c60a8ae91c7e249c5d38645045607340e984110f961eec3d4839b0b6a067408f808f0f89028e3c48a8309c625e448d894f0eb637a471e85b50b661eac3de87bb0fae2a54115819b11da1f84051489d86aa160449a8c40912b20741a489d291171a0c43dd03503c1219e314852e906702341fb47618ada347a24dc0ab0f350fde1bf895c845b1c3c36041d18d0e2de20e5c33d05860f0c383876081db072c0e8833d06c625e448d894f01da16cc2da8ce50f7612744068257045623ac47988b30f6e1adc64d83c51c8508ae32287c71936331a076c9791236253c41489ed03aa29940e881c9067a0d8c352875705d62e0446f88d911c623943f08bc915d221243db8645093605140ce83f71f0e1f14115822d0772047481880ed017a29fc1968c490cee08743268b6518ea0de224dc49b0b36165c09485e516d91e96175878915061e3c54087a5149609d405b90148f4b29dc53284e3067e1e245418ba111be23644118ae91a9219144248ae90c4232dc54189791236253c2928d57147a17840b98dff05521c1454a8c2b093a1e92415ccff1475207684d857312f2246c4a784e3065e2a0c1df8ae5133609e41a68a2b105e27b484b8d428feb02840008ca28fbb03ec77d87468f2b32b4327864b03821cdc5fa43ad93aa26fc5c983ad0fba261c3ca89c50fea261c4df80c513b21164534852713911e564df80c50a721fd44ec845914d227241588573175e20cc417881d11da15643b8843d0dfa19ac33e89d2875b0d643ca83ad1386245c4e543ad939e261c4d289bf075a1f764c589c68f2b26944df89cf06b2261c3ee89c3075a271c3ca856d13951f761ac87dd138e15c441547dd939e269484789bf040200ec4c380c512fe10f44e987dd139520ae3aa869513a51fd63c489ca8f2b1d543ca869e8fc7274c3cac79313951dfe1328b808efb3d0c5914767857a410a3a7c8dd121e02147b48e268e973fec32743418682261c19d89be8e53328406647258b5e2bda391c685163d16f66f5852f1c4a09a42de8ff310ba3e8c624443b8eae10ea380c039111614742c28c87092610040528fe9022d0a9e32e82a70cb105c61e281708dbf0d1c6b846cd9b9e1d7a053c0a7022d1b1e10d8b228d731c5c55146718e322c6c33846a38cfe311a0c8c2151e6a19fc6268b010322217438c82af0422219c23e87468ccf1e1c1c540ab869202aa331c5af0355195e35485968877171c4928793087518be170862e8c932a3c591418b8bd639b2008c0110316003a008c08703160042323cb3b0e1236e2322c5e71d01190e1cb891c8c67026c60e46298692086c1928adf0c0b064407141ef838207ba300c37f07e5175e5ef8b228bab02fc04985410fc6))) (q (q (ReplayFast.packedGroup 6 0x2c147348ea110720b6404a884f025605dc2608b3d008606fa034c953123e2a5a02ac01f02de1e8a029c1e918ad01461758341134e0cd44c2404380ae04aa00fc839160a0b6454c83bf0d9213041288043003e18c421d8051045a014c47c8a2680a7149c5828a990d9220e41df84c104a2010c00f8631087608b4029863110420b64175836311f211b2029c0430a4a1e4c021869705b22c145c08a990d9220e41df84c104a2007c318843b045a2cf40a584c919e61dac0208b1712b228d449788ed16922f2402980871eb6295450784471cde187c153855b180a2b9c49f899301861f22029c01f160a2a6416c8821071a014c197885880a724bc476882f06c615d41134051960a0e3429c891d008a08b401140458f26291200fcb0515320b6441c83bf19e62e042648041167a052c410801f15c61f0c45c86d709821abc61f401f80862c1454c86c917020bac197833d008a007c4d5850513621604606401f960a2e0454c86c90086011419f8331065e20e41df8b3d0296132426082d919e60e343ab869700a61e4c00f857513bd007e5a889310aea28944fa8051003d014e70788b90dae1aac3578818808b0cfc198832f0eae14e402280530f262652029c79313ea294c4f280231d8a286c028ca8d118e3d3c20083ca808b0cf43c989ae80870b64410838d008628ac3e884e280872c1454c8b81099220e41df8b3d02960b646798041071a208402180190f7e1f543e187fd00f614e4050833f15b20e240db884e80870bfc19f84e280830e34034806b008225ac4be804313061e244b84043877e0fcc4208ae90a4a25b40b9852712dd01065828be70a7220842d7897112de25f401180410136256c3c980ba808314e4011805500a6014402280690082010c1c682d905fe0c0c197831912b6161c68d8e9d03aa257c4e884f312c90c661c68928836f18d40db430b97a6374c654426b93a2008a121c347010508de3258c730ded07fe31282e51189071e3d587bf0fd21ea41fd8d9e82d73fe42614077802615b201ac29102ca013a005c00b0f4601dc341828d09f200d45328a8102370fac6a589ed056215cc1b7812d05be20b4417900511da4272045c3c102e502163b780850ee101de005808b14561e8c011800314962a042d78ee70ae6046c37e807702d603841bf83a30a620d247568dd9154d05ae515802314962a0400187a3147a0fac1a482370a6e3db208dca810f463b9c2b98a6f136e2994001876f1cea07c477788ed13da0dfc53b8bc912ba038473f81f71ab5022e0058a2b0f46008c4a7891b12f226dc53284e314962a0453788c90c3e0d0c2f085e70bca16bc51e80ed01e21f1c3dd80b91a961db404540f183fe1c2c1e188aa81db1b4c44f8aca817306741cd86cc81173bcc2b9802306922c8c0788e8b1a9e0ee45928b5506fe03847ea400b8d1e000c00580b90a3e0d640458c470f89022e85780b90016000c01d87a30116008c4e98a810a0a26dc4ce90151456292c53b8a6f0396026c2d783970efe189c6d188df05ba208c07681508173000c0058505215e1a3c3d180b900ee03f41588a810236274a0b4cb531c79046e08d8a2b08de292a08dca1f146626441cb826b123903f680a87a28173002c00190af0d1e03f401182b1004a0ec43c1862b0172017c46581e31bf210b4360804f0b52167c390816b0f36068c08d40fd801642bc3d180fd0ae64034815900b15ca27240aac5af0a9903f685780fd0006002c34785370f4a32b436480751aea1034212805b0112220408d83d306fa0ddc35d837f02c60f240cb843d0bbe14140b4815513ae271c4e485af155905a65178a1f17e61d720aac1550eba237c453899c82ab29044d08b47171d03f6857800b00060d6418e400b800600ec857868f0f4613e4005807701fa008c158808b0ae62fc4476882f025b26744f68ba5147903f63d1800b00ee1a3c85784f91456292c54085af1a9629d2045c68f07e902162458154801742bc3cd868f215e13e418c8003121600ec3d18583010a022c0f28adb0236018c005866f07921f84307856703ee1bf405e84fd13d9002e34781e50c9a002c22e853681171a3c85784f9010a117c2b980030076160c28b8319122e242c3d1805f0a32115c22e845b1e2603f40b48315011607b408e804f025a217439080fb17ea1b040fb86c90c2a071c52789f105be1fb20e3c90b09a6071c774416986162dbc6ba864c811700ec28b808a81fb1e8c1bf830702d2193c32684750d9235d40b184850bbe20fc07e408b862a07b46fc804f0a02185c30d816a810b1a3c001803b0b06145c85784f906321e8c1588e2104861464591843d08ae021404583aa8a2f145c2168492875738842d0843f0fde0ddc027821f07720eac782816b0dfa1aec2d6862b081a1dc44768b491836207429e883398fe287a40ec53d143e263c4a689de89f32d0459c431981e61a3c326864b03da079440e842d009e10944ab83191c42016c1bb4319800642bc079868f0c9a192c0f681e5103a008c01d87a30ae60c6454086c10dfa140c27c8ef30922160c76b481d8046100c85843198ae6008c6668f151a9e2a041c38db31456292c18c882c8fc3146433783c9110a2d8477285368f8b1a3c07980230f4b193432588cb085a10942b647a39232297a1eac1d5067a0e5c5c08d611662237c36a83d48ed3) (ReplayFast.packedGroup 6 0x10a3ecc0ab20991f463c7850a8b4721fc5a4887311da14f429f84150b451dee32282a90ab51bc6106888e833f1bc40cf47018f26000a37bc60f09dd1bc628f87f68b2b15f46be458983622c8a285cba314b914262be87d0890f1624732445185662332110c1c104410cae375894885ab00942ca4275901e156a09ac4870aa100460ae8010815702ac7cf8958824f025404e87a882071a143c3834d1eb2085461d82d50a1200f408187230ef60caa055c75702de1e6c3d182750ae602ac4f281270d2e114401989cb00aa20b44758e9b0fb207dc37e8d391f1e02da093c2750ae605bc3ab879b071600cc22840ab82de1e8c13a85730eae1e6c09a84510156049c4e541358a4e274409a435791b60d5c11344f583ee02f44bf428b941e1bc452a424d88b6144c24840a780720d2c285804f09ea108c125820d1fd2029a125c24b05160932285c42b0a16124a370c34b19051a3e34c8700891f1e4c4fa4481925e1e8a0f5cf190ee105fe639864b092605fc5bb86f682ff192c249848f0dc2345a085c48103d627fc0bf803d02163a8a048c009012101160228a4a851f1a3c2be824f8a4a2072079c0f309ed05fe0f5869106a6092c12782ad051e37ec5d6817e840f1534400820690a70694067811290972804326483586762aca3edc7db161120a606e8e28903b10bc6b647f586aa1fd23e8c42f119e1a3c6b685510e561f423fec1f7186d1fd605887f48ff302c41a387f59eca14ba210c06500c210823bac995146a279406287748ba315442e890bb0a5d1fc62978525043622ea3f6c0b106a2202a3f0c4e10a5d1f46084803a89c3083c27043db80921bb41458ad2835b0f6c0d64147828e0fc23e5cf490a5d1f265b187191de221723e3c57f0aa11f160408a7e875707ac1a283ab1c451f0e21d875a8f8311b446247bf8da21b3c27747bd937242f44f742b590ba2c6c15a848c8f7737a473584ee8f5b0bfc52247ab866209e4417802a8f5315b4277427d88362b5c31c827d0dfd1e9e3fc89b3149236c40b9436f947229245f6899886d728f42f08a4a836f0dbc1b5412b836e04aa034c1b700d11e960db8e06838f0dbc0db81c68cc70dbc0db8662817f0dbc0db80be84570dbc0db822a87ab06dc1b783d489e306dc1b784f086470dbc0db832281ef06dc1b780f688ff0dbc0db847e89d306dc1b784e885fb0dbc0db82fc83570dbc0db81aa80b30dbc0db8058888b0dbc0db84448e4b0dbc0db87248b470dbc0db85a28f430dbc0db8d788f070dbc0db88288eff0dbc0db89da87df0dbc0db83ee8cbf0dbc0db865e8e4306dc1b78834828f0dbc0db81468dff06dc7bd46f3836e248a014c1b700511b5e1b781b71ed51aee1b781b718851abe1b786fe8d0706dc1b787a680570dbc0db802a8c930dbc0db899a8c6b06dc1b78cbe8c570dbc0db8ca48c370dbc0db8aa488e306dc1b784708c2f0dbc0db8c6284f306dc1b782788c2b0dbc6c5460f86de06dc64d460586de06dc45f45f7836e0dbc79445bb86de06dc61545a986de33622d0c36f036e2a7a016c1b700590a060db836f0501167e0db85ba8aeb0dbc3d4456d86de1e822adc36f036e2a522a6c36f036e1f2a29bc1b706de1f1a298c36f036e1eb228fc36f036e1f02280c1b70f5513f60db87c2808f06dc02344f9836e1efa279c1b70f7913be0db87ba89a706dc65744cf97962eda261c6890dea2b1a260c1b706de11342f085af0ee6315415486450f5a21a42608bc10aaa2ab443f84150b4513060db836f0c3e17842d7844b01da12845ab85970daa212c4718aa4800f0dbc00344ab9c4a133c03b448b8b0a1bca242c3290c0a0c92237c4e3136e292c2f08bc688db41b4503444f950e281c5388a670fe227ba20fc5f70bf221721fac68708ba19221e5c34b15790eae3758c7c86df0dbc4a94389954e09a4838436f929e1e4c4a0436b85c223a219ac3fb10a6214420f86cb094104e67e883e5057a2402097c26904c204e409784ab009d0c76030806307ee0eba18cc40915a10c0e2db8b70804f274c2528a16802f06dc00b80270f910bfe06283c114d106de4b881b712f9095659181c10c99016e02d804e845b391c0ee8b2283d33a940ee852e837f0d2470f408f8cf2023c39b8b02836f1e4c4bc41918db208b20bbc1f71a71054e67081fb164213bc227412b825616d42d987c282571d7c3ad839b0da61f0a048c0910c99044644d88d90c761d740e4837f1dd502460ef852e808704cc3cd404180aa05bc5438b051d420e343af84c9008609f400d804110720b641df84c1167a052c3e188b9109e09f431a86af0dad01ae08881150b0a00fa021c041160a0e343af8ea10992208416c83030032010c31881530122381c0b7805510722a1c03589ef109e0f1c095406b82de0154543895300822c141c6875f1d42132441082d906060064021863102a6024470387bb0d9201ac612832f10720efc19e84c1167a2ea44dc825500f629c4763868d0f42064450d83f91e9504ae35784c081230b6441c8b0519e605bc02a83bf150d010e41082d9071a0c0c582875f02a63a84264801900aa010442780430122254c5338d8b1e05010e16c8b051d4210ec3528821071a0c0c02a8a67160a0e343af81531d42132400c804110720b646aa8d510f561f0c3f487d710221fd41b585af008501ae02a8a7e8087)) (q (ReplayFast.packedGroup 6 0x10ec54c88d915d202443c980b7816e1e243d1836d01c314941b54091912201c421d8a9911be30543c988c314c901c6011807101c21a4404840e18f12008c2bc807104ee3aa43c983970f4626744f68d4b01d63eb2038c02301c222443c487a30f262b942b9875705d6149c0798071008a246c4db8a77039603bc085414383360f14423410b872e237c4768b810eba00942da87be81df2d242928509028501c63c487a30f2601c42938045072e16b46a281f081c3008c3c487a30a4e03844f487a70a4a28e2070c7890f261e8c06dc9ed1236010a03ac3c108fd010e1e087aa804b19146a0853680471ffc005c023001614b4022400b85fa009402188df1836299400582fd142e16bc55a40438b5e090417e80230006009448e87c320d20dfc3be80e080470bf451e802505fa002c29c80430f121e8c0018a65133a285c1c7841b00460114132853d0bc221c406d8bc30d4a1812011c025008601d4120800b0a72008c158826b0ae6042c21d80ee823705a40b9410b807e0d243c4810b0c52161c17f40ef85fa010c3c480ef0f45042e09c805f0436353a03cc079063503be0388ef680eb010c3c4802505fa14e43d1800302362992012c2fd0482002c02187890f4614e408580ef00ea290c33b8bdf0a3210f44ce89ed1a96071c1f58a3d056200945ca857300e229dc5a482df070e1aac77b41c78482002c33b85390bad01d617e800300e903be16a824106921d5c29c82fd00861e24077867713e607ec02281c7147907ee1a48ebf00bd071e12083490cee010c3c487a30b5e071c2f08e3310fe1dcc6ed8ddc81df09041a485391d7e002c17e810b00861e243d180231d5a38a402281c9017a26dc4ce8a17123629bc1a18037038e1f7c402885b11d603bc75982311a82191404982c303f609fa0e3c24110e62c143b0407580861e243d1800b05fa090429c810b004601141f5890b0b5e18c44db899d142e246c4f68a6f040200dc29581c7105a22a46d9903100ea08ca17fc1a501aa0462120c0430f260902143c41b124d090617f82d5050e002c12089d285ff002c16a82ff050e14e43ab826b008a26744e985af013618b40b042ff8eae14e4021878907be0bf63c98042850f0bf402285af00861e4c14342fd80861e4c29c82b1008615cc00580250f121e8c0408c0300aa274a005c0430f261d5c29c80430f12160c00589d305fa0bfc2b9433985b2192419f801d10f10bfe02187890f46246c001864913390bf602187890eae14e43c9858300160ac402285af050f0a1c4e942d58e02010a005cb1300150a1e5c088df18362e2427142238446089461082bb12a108ce5918269173a1b0415d8224837f023473341ab8cda0dea0d4c03b1c32202a0c4c87f0aa904ce4d68b22804b008c158802480f701ec0a4812881b702045ee87c2812b1abc2a6404394b202542968043012a15c434a87870eae036c2d289af17aa0d244e5834f158626547ae8539008a3b5c32188df1836208c2a18151081a07240ea8d6f14a61d0c32940db93ca062416f857300861a5404a8bd501b6272c1a989af0f0e14e40998a551d6e1e8c0d48a5317fa038473a83a30dfa24f459141a993ca14e40218695012a1e1c06d89cb0266008c76b87a3078206a436484bd116a2d520d4c2870c99062629c80430d2a02543c380db139604cc01180451dae2f541a98f21135e295475b89950f4627941e0832f191620d4320882d160a213c69f8e3d0c3e1b245298b671645036e0218695012a1e1c3d189e507822f54197890d05d61e0c16b847f158624c42b28f20812b06a429c809500463b5c0218695121a036c2438413126227941aa89af05fa272a06dc76b012a295406d8641146a14e40118ed7008a02ac48689951dce18cc2b989cb03560d240c484c102e625dc52983b90db224546db8d4e8313062447541ab8f5a279206dc0950a72008c02180db132a14e476b8045015628d431981f11bfe00344e5837f11da031460d89e50e9e204a06dc0ab0d2a121c209893113ca1dbc1aa89af1b62272a04ac1a901b6011429c80ab146a1dac09989cb0c66025206dc539015605bc15887a3026615cc0d589ca804b009416a90111e9d010e48685390086272c52c81bf132a2b0c3c387a304660ac406d42338a72307402241bf94b21e1c07487a3037e010c50841bf8086272c29c8a35015602541588573035701542f74095872e243429c80451dae3074678866303e202541e283c1078621fc66d80291bb9036e32485728087010c0d580db14b106ae52c8787008614e40118a590d123b5c3d181ab04660d240c483490a72008c02282ff132a29545ef8a0f0fbe20144758d410c8a24544d78e29017a1d6401b809306860d2452a890d045206fc41481c907f2134c118423394b21a2452a81ab007a14e44ca8023008a3b5c3188a0f121a27946d48f21067226bc01b852b038e2014416885b115223ac1198d9303f213b432282c305c609fe222865e838f0f044398b05109a105c6df853d0eb61d7c412809304fe071c3d282e117510bfe4ca8a350b1a0bfc59c89e4835714e40118ed7008a24340748eb70fb206ac43f404385d614e4021802314aa011476b8f9f0f46294c507861f01da14e4444890d10ea2df46118b7f10e2306c36a81b515d2237c6a086451cd61eec37f80f10a6d010e7cf85390eae) (q (ReplayFast.packedGroup 6 0x3a547ed8603099a132c37e8b9910ba39f40c386e70f46050c3c689590e661ddc7a788ed105e149400487750d360e940fb8010816b14bc57a8aa90d920dfc29283b9016a05bc28580ab107e1e8a05ac52f15ea2aa40798b6509f61b9c29381f504d2004c004878912ae12dc268825f01761cdc0a18df71da2008405a41f584d225cc25540f38a4e42bc28585290772002429785250dd22bd41bf8e210746183437e8b99057a02ec031818707b21e8c3b888ed11d62f2458280f30956389411b84cd0996050c52c803308d20a2c2be90210911050e2bc861c81e72cac28540bb95f236d2004c3930a4e0022048cb650121002614a8008812f295c52a8a350c4e4212008c88f19920e540fa400986b202ec3ab879b001202ec04b83930022149421d875701e623b44758bc9160a22d41458fa9069227e2079c0ab0f4622d43b740118eae0e4c00884f700220e4c05d86c91f522364574852507261e8c05580db92ee14ba008c3930692004436d8e21137900461c9852f0dd2180c7f980111611002604b87570726036c00484f70a5e0a3c0f2874081b71d5c05d879b01761e8c04b804507261a2404380db116a295c5078a5501e615a40558a35047a3152079ca550c4e1e8c4ca8a0f121a1d5c59c85a50a0a272c4d783970396050c085882317923cb467082a481b71a24467857d1eba093a04bc42f0726111433e81f1008a1e8c05d836b01e63ea446c884915d2237c4118c150726111433e808713a214141b183ed01561dbc4e5890d14a626bc4ca8a3514ae0e5c0ea8d4902e61c14310870701b618fc04b877b0b7616cc1fd85f688a70e5c4e544458eae02ec3cd40f381761d5c24d40bb817603cc3c98a65085f0e4c33b841b80421fc2079c07101e61e4c4e983930f2601143d183490fea0a3c2978f650a4a356c51e81f70bc23f0a147c39300121ba4297828f091903ce05d879314c902ee3188393008a1e8c1f680f30f2602ec51e88670bc2274c1cb836b153220fc46c83b915d237fc37e817f0f890dae1c986c90b7a10ea079c0f306d63b8a1b6c85f0cbd0dae1f687570f460d243c9800314de0dac20d8a770b920db220dc3490c621e8c1c9852f0dd212143ed81f7051e07041dc8f1b1da23024187441383ba1bc21f6c52507250fae3c3831a87c73f0453143e198ee013a1c9d0af07250f7e3ab87d114450e4e285800b07261e4c51143cb9a821dea1c9c50b001628aa1acc50b0f1a18420d5c1ab06e90d3e5e4828a864715cc503431b8f462a1a17ec49d092e1ea217cc951166a1b6411b86bf00b60dda03cc07d00f109c61df85a907da1f9c279827112c50b7e345874685ab0b742ba42d1964609a430142c798a6162c0c7815d001d0a96222865884db3a5459142379c4210c43e542099cae14ba0f8c5351a7107be0be8f1c82ff2544297401187ee00441be4165842e2c8a097c39708fe0b5c1044109809a15ec78e861d09960416712852e80b7099c130812f10ba129c258805a81f31b4c2794045808a293207ac2a5040d039631d82f90eb9034e40a82c6811f237c46c882f15d21dcc07a40738e323c1a01ac0fb04d9008621786fb0cf2193c594872b05aa149c0f788cb1e0a1bf4010808f00e617442a88f1d1bfa136c2ec871d006901ce2be857714b500d636485ad1e3a25cc0af8d0b07160dec5058efd14110086395842f0df619e432782d503de3c141f18b290a9201cc01a8021015e42246ba81ad08f1008633c8b290e5610bc37d864f05aa07bc782854900e600d416f83e3119614bc01d802119fe124c0b2837b0b4e034c3c7836081a70d8444a8a8080e710bc37a8739015e114a01ac5490e5610bc33c864f05aa232c594807301ca1bbc0f8803b19fe360401a837d0f0a403a039c5490e5619e4217807302fe00ec0848d2914b501ce33c82d50e562ca40398789119e034c1ac8109020e03e410c8d7480e710bc37d872b0cf2193c16a81ef1e0a01cc04683e30a5e2ca436487bd006a05bc0698d7515d602bc1688c33201a29441d640d38a921cac21786fb0cf2193c16a81ef1e0a0f8c29285270a5e2ca43988be5046e0e4c0108517020a034a01ac549011a1cac21786fb0cf2193c16a81ef1e0a0f8c3de8b290d92143415e8035092600ec07280af0bfe35d439883d912ce2a1201ac187031a1d9c4658b77006a0dec48183e085bf19e429a83ce85ab10bc29781e50c9d0a3e36286c11bee13fc704427f83be19ec77a42778e1e1d1a135c1931599099637486c08483187c59082a7040d08ce01d828e83e30d6446b41498e561f8206dcb81164e0e5c69083050b32165c0f8814909d6036a118c2db05ba208c6ae884906460c120fdc6971d3d071e582884d1cc506460c8870f0fb903ce03887d081df1a2c21785770a3a1cac22940eb87962c8a06dcb8111b221243b983c5072e1dec3f3859900f6368c16e812880ab1e8c3ab82eb06c60e2c02a85a511d624aa048c26918a61b9c03b407191221e4c3c487a301b602443c487a301d62b942b9807100460bac3ab85270a5e13dc1348ed116ca2ef2075c7890f4601c401185790f2603ac6b489ed14ca187c48d868281d7008c2bc87930f121e8c0388a170a4a28f422380eb13da0d343aa8527008a03bc0b983b914ca3914192861f09e903be11e804481d71e243d183c115ba1eaa048c0710046) (ReplayFast.packedGroup 6 0x1b62bc80090ae61e243d1807111ae1d541df806f0ee6177c03680e080df1f443c487a300de01c446b80090ae626dc5328a6f119203c430f891b09c60e1c1df88ed11d623cc5e48b0510721edc5d08d9720d20fc42938a4b0992066c095852f07de20440d8870904b219641b484490c2d01c6038834906aa26dc2928077801215cc3e8838712361e243d18c2708be28f4096882d105e2c1441c884511da365c83488d107e2155c0b984c9029e09c2038c789001203f2028c0510fa101be2bc87d113ba0084028c07113a500ae0558010804f272c020882c801f070c142400980ee00241ef80091456003c015850b0012014451482b107da1e1c3d18ec31066123c777400980560fb4028800f0012009c0378081215a0faa040c06f07da009c0fd80810f1a142c055800f005618c421d8051178a002461387870f460f040428fcf022101be040800f004e01bc0048c27011e111c3c38d650f45023e013808f07d6009c1f6878d0a160204055800f005618c421d8009184e0f04507883f094a114a047c0270102003c015863100de00243c38bfc81031e4c013c06f005618c402883ed001e02040478a590fa201c405b8a3d099e009a048c27504ad023e007808100de00ac0048c2714b21e240f987a280df0144537879300dd00ae015831b0f0e00ac0f0406f80a22952015c3590012309c1e0809111da23cc411882f0f6e01bc3f182d706622b8c015812e80df002461383c1012223b44178b49011e02a4007843b00a21fd403784a5046501be0048c2707820244476882f1692023c054800f08761fd45e4805107da00f46d480b30102025c6ea80ab00dd02ce004800f011e10ec0288c2707820244476882f169202a43fa803d1b52002461383c1012223b45e48051001e1e4c50940a9801e10ec0058009184e0f043b583ed00a20ac44828a27106600ac4e29073001e014476182b107da00247e684c4811f002461383c1012223ac58288ed1792002c02883ed001e02a404782b1144224145148a27143e3f1c3ad875d1c72080c0d785b507320b8c17e408f801e002461383c1012223ac5828a9911da2f241f68051011e091c4e684a51f5d023e0048c27078202444758b05153202a4476808f0f26274c04bc5270af22f244178009184e0f041f68051001e1fd44ff89dd06de23d44d4408f8012309c1e0809111d62c1454c80a911da2f243ab876b13961e6c028800907da003c3fa808f035236a4119809681531dac028800f0f8a1e4c45a409180a200241f6800f1f5a17ec3c980aa811f02cc261406f969202a2011c0230fa1014603780b500a21b2404783930cee00240108f4f0852149442580cd0842087a047c051001e10ec1ac405181e619dc1c980b500de008429288bb195610c400484510a5214bc4258091011e014400780e70f022f9448981aa81cf10fc7a0879a811f0e4c292839301e619dc03780b500121e54214878d0a161e1c010803f00a2033421081f708a2087c536884b15a61cdc1e4846500c6255c073808f043205640b18378811f02ac0478fa881e703cc3c6850b00a202d40378009184e294c48689cb135e0b5c0ea83330f0e1e8c1e084e881e72964028c00907261e4c2bc80b500de01441eb8d1a80a3024400783930f2602043c487a30fa215e405a806f0012309c292870101e601441a089a480a30144079c04501e6261c5f689c681e701140798dff147903ce16b88ed11d630544118b49160a1d6c2d680f30d3a0bcc20689b518021542079c865146e2eec4cb40b5872602d405dc527008902d605a87930f121e8c0048c2701e6384405d88ed16922eec27140f3816a1e243d185e1017702d43c983ed147902d6857850b1f3e00cc3cd406f87261a140378e1b094a15a43f0406f872614940374085938e3a9c4c8406f87261a140a4800900de1e243d1800f07261e4c0408091010a23ac58290af0a1610ec3ae837f0d0a14bc21f820f04c62afa048c527072501be0488009184e0e4c1d290af0a16003c21d8fa900de07dc46f8b4901561a1451a866f087a02d42ae406f801e0024613850b08763ea446f806f139620bc74480b5a0ea28d2047c8df105e00240378c270f46023c6c982d708b102461c98685029101de005835880231e04285400f80221f44005800f0ffd0046857850b0016288c007c009002201dc37e85250a4e01142978c530b16057408e80bb001e1e0437287a31a16389404284951a1223aa007c0110a5e149c04880110a5e314c71080bb0a4a142c293858b03ea05741bf80770dfa002400786c918f235d426c879b0e3a03cc2a8830d111e088c58980b50eb903ce28585490ea20c4c3ae81c911be30545378ad514a5003e008852f18a60e8405d85250a1602ac29380450b1605740078063023a14a40048e25046e12542ce888d169203cc2be85810a921d443a6846515160c4c73b866f015228d2079c0110a5e162c08e8527008a02ec29280ab1c4a12542ce888d1792314c0ae800f00c6100c0fa823700c201dc37e80090aa20c241868755111e19941128b13051502ee008852f0b16149c629815d001e060c0fa82c70af21e3c30e80911c4213542658e248123162c629815d012102d61a788de80ef05fc008c01106e6149c294818d001202ec268816f12ad00461dc852701e614bc1348af50a4a07d405a80771c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x103418587bf1cd60e6c46f86cd183605342a1430b8e0e183c11585e717b501e60a7831b0b5e1b440708add0d920c2c4bd8771011e0e6c47688eb17d61efc60d882f109a18bc20687e50a8601e417e8d9e86af05bc18d843b01c203f456e86c906ae000c353892d0d0602a21abc43b02de0c6c09a80ab0b5e1b241ab892d029e05244bd435782de04d405585af03660d8c07e808f06170c6c36880e115ba053c4bd8771073623ac3df87e5061504c609881f486ab101c68a41b3806606cc0f080a901c20c8c1dd801101fa0d4c0ae802b0c62010442188eb0f1604be01580e115ba0c6c13c8ddf104604ba1a9c791002106ce0088349064603f43648353006632e40d98b4302050d4e01981e503520c8c09a80ab002203f43c8802b070e017c2d7878b06121a9c0c141b381c2023c3138ede826b1b241a68033036604d42b18cb8826b06cc019834d0d920d4c0d48563168604d41d083a312950d4e0d986c900220d34019808f01c22d0c08182ff04021e2c04780e101fa0c6c0a78003158106ce07e8011069a00cc3c8802b015205240f081b303b71e2c18d41b381c20b5c368863115ba1b241e080750f0613a413c81c9036620bc65c808f108e2acc0a681db0ff61bca1a7cc2d03e90d36008834982ba0ce63c8803281f7217411780fb0671024615080908683186c6ef4339808a0df219bc8490cad0cd61bd87ef001d0cce030800f06390cc6307877086271b1c5e941438152050c19e8af1020506b62258415155904ce0d6872702650c3621d8d96843f189c14d870281df03bc10f85fe861721343178cb105c60bf404041c78b5e071a184cb6b12390bfe0708337020501ce58d8072859719fc1e742b997a60ae453e42a7834e0a2c30e40018cba0a9c103800100510b1e2f085a2832319d40c840a38336028a013ce95004d06861a381a081ff012407f42b18b221822152c5910bb504f62c884b6808b04f402241318262011209bc137008904ee09d8044852b12a4022428f8bea0112146c5f100890a2e2e28044850b170c02242758b820112138c5bf0089099e259804484bf12d40224259895a011202fc05f0089093e296804482a700140a941918db20642093c3810671029e2bf80a68147178c0514125867e049200cc019024d093634583aa8497131c19a4249868e0c2a123c48b091102fe56e80be84670d1c347401d803a1e8200dc01b0dfd089e2c28944844b14943f042238cfe093210fc57f0491056e33c815a843315ec3b242118dc62a6a101c40108e9074601c858505fe07420fdc71915e1074610a803903a107d62d5804483a31a1c58081d1042211ca0e8c21503a2092c6eb8c4c83e70abc196400380061c6a0f0c0030e5906ae00187c08353000c2364069800601a20c6c003089d06160018d0c8307000c576417f80062a720b1c0031131057600185c682b3000c80f414f80060e9a0a4c0031cbd050e0018fe6826b000c1af412d80063b1a088c00306c1040e00189b881fb000c53c40f380060d72073c00306b5038600189ee816f000c3cc40b580062862059c0030b1d02ae0018a2c8153000c4ea40978006267a047c00314e1021e0018a66810b000c02a87988103165c2cd81791df101de34c875280e31a6401c85851c5d01be001896113dd01b6001872e80b7000c5428a791162299a02ac78b0021014620286508067000c53f402b80062a12013c6c100b61afa011c5311181007e13383d1059500460018a5a8017000c3cb400980062eec51f400380062964001878d0a16002c511852500061e3428580ab002223b43c38009090215ca008c003146a1e34285800b144600242b98027003e008c4d7834301d2208c41782270692272c4698ad914a6072434487f30fe2000c285800b1446007c01189af0686208c0048573004e03a451a882f044e0d244e58ad90392234c52987f3008223ac05580110901009e0118003001215cc14a87a307da28d452c878d0a160e2c00580ab0066288c52a892f13f223b469a8a0e80470fb402880230f1a142c0158003146a00242b9834d06a6009c1ab40518006008c3c6850b0016288c05580090ae628d40158a550b2a1e1c507849f0f4500ae01587810006142c055802b003e03a4004886f02061de4391402b800628d43d180090ae60efc342801f01d22744113882f11da05cc5f880450dfa22f2011c00314b1007e00f878d09c5007e00189950a16002c511802b003e295401180090ae6199c52c4023851a008c0c2402b80062654285800b144607ec271401f80062654285800b1446160432a80090ae6007c41688db0046272c29280ab00aa1e1c2714023810e16040018009113a02c413d803f12ba31ec09a401f800626540058a230b0200242b9804113960d5444e8755007e1a542714011800628d452a8a0f139600ac22380090ae6155443f80410021000e01187931eaa149c00485730f121e8c2bc8003003e386c2528045077e0f8a00fc0030af21e243d187d1001215cc02889d11b4e0e94613845f18660cbc293804502e623b4475882f003e2adc4c340038f121e8c00490151eaa00242b987890f460efc001806d0af201bc6138b390cee149c7e08a63008901be3c487a3001215cc293846e800701bc03685250af21e243d18009136e000c03b90151672219c34f406d80da01be2718343136d) (ReplayFast.packedGroup 6 0x2f244778dff1bc202ec0d180aa829b2c8c1319077042e340406c805c82670e1c5f888ed11d62f2458288971ea63d54127891d0155013600880fd06a605740158675037e013462c81e3029214bc02f8b2301563d4c2d7819703b50136008807906a6057433a804d0d920d4c0ae801100f219d40df81c3029a1c545f581ed0636018c02481330cd22d641158ffb180e11dc0d980530c3908ae2fc855f0c3904ce05586c9002201e41a9815d0cea06fc0e18063005619bc5d982550266017a0f6c6c9002201e41a9815d037e1cfc0a6c675038601840318af1059e1d1c28e851b17d63aec0a641c38e322bc4778885d0a2a2f443a341bf86a608ec0ae413382663d4a0d9c401040619a4219832d08ee09aa099c5af0265059603183b1076e0ed4523409d860e0c9a026c0ef0fe1012600887910022013428a80790d92057402480650e2e19d4463874707b60b3a024c0550636004404780030c261864024809d04e2173c2e58b7502c9027600880fd00f2013402a808f0636000c3098619009202d4313802b0d9e1b4426f85ad15ba02ac0d18c1b1692027440c81b31cde3d4c2c48725012e03ac1a380d91ec5027656e80fd009a137c02a831b00561b44367808f0156068c5e48003049e2cfc7a9404981fa023c31380550636000c01586cf0da20574008804d0a2a137c2d6807915ba1b24077868b0156060c0d18c1b009209d409a81bf015205244bd83b9078a2c6404e86e11712025a04ec4df00ca2b7436481030396091429b87470f7e140c04e8e67091106fe2d681ed0c9e06fc81240498b5a060c34584df00ca012440c81b3049a0b3c3a385030922122401d842d03770d1c58541b380560c6c77980a902922e0416e82db02fe25ec47085e7078622dc0488069093a1ada0d1c8df11da0d020c0c62718362f2440c8725037624ca0b2c0b51ea608f46ff404d8022182c026413381fa01e40c0802a809b004409981da8093013402482a4826706cc099816506a600ac7a980ab0b5a01e400880fd030209d409a81a317021d7c41280a906fe0c8c0f683b5204a0c3c121829e834701e407e802b0302068c2f485eb0ed6237c46c8c1b03860c8c0c186a7000632dc33a8c590151070e56e83b5053e04ec42e829904b614dc1fb87bf1c42343c05441a380561dac7738323076a0a7c09d885d04b60b241fb837f02fe1bf4001821d057d060656e85e11dce0c8c1da81a30152065c1bf839b0f7e1f940e188ed11d62d244268c130b32165c356884f00fe04a40b6818110ba025c159834721120c420e1c2a90455065e2f08463032e1d7a0d1c5e1072e2e042318197866e23620b2c35302b904ce00881330f220572099c0110f2204ca0afc567081210da099c0790b5a0044099885d03861e2c18d800303060ed40b2815e80bb123402e811082bf217459182630f3e38041fb848d1e1504ce00886c900f206cc11f8135005616b407e806101be04cc0af82a509ae1e2c047802b01fa0c6c0018183076a0cb419381f7032e1d7c46f8bc91f91065e0a48345044219420afc16d0b5a2b740a281a302be1efc0cb83b507ba0c8c18d860f1de504ce03c80df02da06cc008802b0b5a03f456e825d028a068c0af87bf032e0ee41da813306460c6c1c3860f12f5097633a823f026a0cac152423f809a01245ba41b38b5a004436482710b9a173c2e58f1d02ba2dd40d941c38cea1f220d9c0ef03663d4c05a802b0f160c6c2f0876f11da23ac5a48b051cde2e0404780a903da32e20d9c6fd029a000c0ed414d97d63fec473413584ea0a2c027410d8922140c717410782760dda03cc0110692038403c81e102de053c07e831b026a02ac0088631020e0ce4015410781520b5c56e86d10d9e052413c80750f06208c6608dcd013a1b5a03cc07903660044364828302ba041c2d682750516388402781ed062a02340a641078d9200440d98079050600cc0ae810d020e023418a8e5703da0a1419a410d8d9200440d98079050600cc0ae816f029e38840e1823f0219095e406829904ad08fe0b7814f063603f42668427047e01140f2848d197207dc04780031d0d08fe0b7837d03ea017c58881e51f6d070e710851b02de0c6c1288371038613340fa805f051e0a340f281c51f65070e07e8beb09ba023c00184950c4e08fc6ef41078d9200440d98079050600ac019815d01fa04d40558add038616e43798107021b3d2402f410781fa05bc14a8405020e1fbc1bb895716220d3a083c373026e011409d81e51cae17b4633825d1f660c3c0868107009e143c146861c852b05bc0a7831b01c22b741ba831d06f6255c15a804507f206dc5d4808f0cea2fac200867083871b2400881b300f20a0c019815d02de05340e18375063a0dec4ab82b5050b04dc022804f052a146c21384dc838705343648011036601e4141803302ba09441428cb917d6070c19a813717ae0112142c07902de00ac0a780fd063604d405580e115ba0a120a6c6c9002206cc03c8283005600cc0b7815d029e03f418d81350156038456e814d03da0a5c65c8251050b023c00186271752377c4bd82e105c623b4475839b183622cc3df85430d6e218c2b684991b350a0e1428e9680f300cc03c83530055053614182c9075d01e61ab816f063604d405585af01fa00cc21d81b306c62b74364814f05fe01e400186a917d6)) (q (ReplayFast.packedGroup 6 0x2b740e540ed8b6e03b20e5c61f109e231440c88a911d6226c46c82790c8e2b2c30d4019846a02a4043802b0032071636a8029873a075c1494019846a021c047861f005602a40e588eb063622a432382dd05b600a456e81c5082a107400e80190c5616e460741c5846a02a401581c50cb5083673485b9170507461cf85b917c500a611a8f530636023c30f802b15ba11340e5887f115223ac0c58d530a6e00a440c88c511be226c6aa8e69159613ba014c61f15ba0b5c16d82dd005a01a42ac8241082a00a40ea88a1171d072e58b8873160a35444278d551cd20b7400e82f70a8104fe09b8c79027d07162d7824e82bb1e2c11a80ab0152021c015815d038a072c07082d703a20934007818504b10746043820d039708d40158add01d6040c12785af07a9071611a80ab063602a4043802b15ba072c0e281d103c2038416b814f0efe09e434184e91836355c31181d7060600620e8c70f1556040c11a802b15ba35841ea86c90b5e01e20e2c23503963d4c18d80ab0152021c015815d038a0744106c0f70205074628e825c81ef08d4070831b00562b740a780f6838b096c0e285af058d072e05580a9010e05740078185039607840e880b5048608fa0e8c32f03a20cf408141cb846a061407e800f01560c6c054808700562b740ae81cb02c6083447582630206097c0fdc21503f62bc45fb89a284c708d405a8185001e02ac043802b03aa2bbc11f82f50525072e11a831b00562b740e5824504bf1a0c07041cb9ea6040c18d825f10fe23ac11a81d50056062c0e58a9911be236460a88231aae2c3431f8301082a01a212fc2350f5e00aa126c70f049909762c2867f0e1e00e442a849308ae0ecc6288438838b1c3c12d811f127501e603c813308ca071212dc67f1a72086c02f4259829a093a122c34b03a100be2b0867f0e3200ba0aec78b046a091456e802b015202ac04b831b0136057412c878301c109666c880b50152021c5558ded0205057611a80970156003c0ae80e1015200ac18d8add01361e0a12ac22f0089057604b80ab048a1a8c054809b046a00ac0ae824e849b1a045fd8b22848b08d4122802b015202ac04b831b1ea639740704245846a2b740158087015202ac04b831b072e192419f809b06460914364800f15561c3c0818e95177e017c41387b51b7d091604d833f072e2a6447f88df05b60b7460d882317122e3c1de85b90039090e1788b86847f021c0b18c30847b15dc2494221857208845e9423b899a04f211bc345158908d619c801080f721cc03d421783ca017a03dc84d0a7e01ec2cc420f829e1dc2106cb1710e6213c330863e840b08d427941fd893a01a20f6c33f067a025c075810283d717942738596819320bc0d480e11032392c31280c883c701bc44982fe8193188c06441c383863d4a00ac02d0ab601fc428801483bf0b6c10341db851e21720e2cbb500bd008e011870c8387396404b41bf85b60b520d9cd37159d06c62dd87050d6104fe09f813b0e25068e41788ed02e602ea0c0c345030106560588194832f0efc534419588561f1a0c0c5250a5e07a4106848482cb000c5db808e82c3003c07e80b5010e02ac0b18b7b050d012e009893d159e012c09e415d8b5e305c0b0415184b21b120a6c5af1db504fe09b8133127a0112099c25f0d7d04361e6870b040a07aa085c1df041e223a080c2671c4a017a03cc71f00f1032606580c900d1039658b8b0501c902ce01c86930a221614641895518d902760fe805e80f3099c35f405d89c2017a028c33f012d0136225856c801f003c0194049912e02d2007c0110f22057407e86c900221e4401586cf0da2013403c878b0636000c007805d0091003e36480110f1603f43c8802b0d9e1b44026831b0006023c3138515001e1934328873d0d1602d40288525017602265018f5280a302d426f80650c4e2b74055901103462f2432c8b3f087a3d4c20f8506801f004403c804d01fa1e4401586d10d9e01943c5831b0006023c00780510a5e017c59180ab0b5e3d4c0c184630bc237fc1bf88eb06f621345ec405183921e2c18d862715ba06c40ef81e5020602a40a4833d0396014405580ef0a4a02ec05a8f530906042a028c4df0c4e2b740d1882317920c140a886590032025c22584411ea602d406c80d08093004403c878b0636013404780fd0092177c42e819503260cb40fb87b08093013400880790f160c6c00180fd011e189c0248add0d921e4401586d10d9e017442e8735020202243a2868b0d1a02d408181330646027405481cb00a23e8c1be832d027607dc5c8810a80a3003c0288651027e071419680d50165027607e86bd013a003c02886510166071409f40b396b20cb430e80df0a8e02ca04ec097016a0c6c56e831d06fa0dfc11b813b015624740c088de811300ac3c5831b01fa189c326800f01120c8c1998fa3052202740b2408997e204cc47580b50082147404480a882031e2c18d83b9076a1dc419188eb0266010405a80a90a3a1a2c044cb4318b22f3a02ec79100561e2c18d808f0c4e01741e882af057a0c8c09980b50a3a0b7a02ec79100561e2c18d808f0c4e2b7402e80b502660c8c0a68f53088e065c32c405d8a3a1a2c3258405021a1d1c15582ad065a0c94044805d0b0a03640808e2e821b0adc15d832d064a022402e858501b204040864197915a) (ReplayFast.packedGroup 6 0x234784404380e602dc0058075005602a418d808f0292041436c809b1ea6178402180ab0b5e119c32186fd11b21afc4248f8080872b7401580a906363d4c02180e10bc21b640a4836301de02d4223810b015e025c737844d14c621fc5a483c3104221344768f2d1bfe16ec37e8d02815f0f4c031857b034a035475580af04be063c084804f01fe14a409e410b8db208c204dc6d9011e2b7401585250156190c02188df01c2306c0858125019615bc6df809b012d04966ca82d110b9042e36c868b1a26301c2128b2305a204f47124105811e2b7401580fd001e000c3138a9911c2236445b8ae904160504358864518aa377c150849d0b2615340df8762820305a43b740b38d1614742c2807110aa00e41a585030a2e17cc02781a70165037e06f83d3064d03de06f83d310122c8a065c0630bf2037c0af407580e600ac054831b011e0c8c02088eb00ea0efc05581731ea90276055802b19ce025a046c5cf15a501ce05b800b011a00ac56e80a90636032c127807301ee3d4c04b806302761c8407083b5053e027409a80fa8197023401580a90646010418d80b70196093c005810100c623ac16c8add0cea0efc5f884e90dfa07243a5866a820300ac191804110860c6c33a851d020216b409a8183077e36b437e82c10dd9040601080ab063600ac0808127012d032e054800b011a032c046800b049e0272065c71900560c8c02088eb108620b41c6831b0cea19543188cfb1ea63d9c07083c7192e3b040658b33025e2c3c14d802282031474015804111d6210c18d8585077e24bc7c385df05a503ee09d828f0cea07d402f840b180e12e436c810b038903de12780f7013b19d402f80bb16e6027207bc67501a71ae40804073849e19d405d807300c2034c04ec09d01ed034e0d2828f0cea14742c282a70c3a1bd409a860700bd01ce05d867500e6034c07d8101845e017a07dc24f0cea019407bc05f1176086c39440d38cea0272039c51d0b0a056c35c867500e603ea048c28f14c10236005808d06c600ac56e80a90636023c1278f530086038405080fd001e000c3138a9911be238446c8819116e2ba416d820b0aae37843b8809104a20ee4137837506fa04dc12640a18db204fc08083b50b16017a038c51d00e1023618d80bb0152023c055832300eb00ac02088eb10860e3416c8add03a219241df8bf102e20fc4587870b033d016636c8c391a2500a63468c34804f21cc2d78b890cc5002e02a800b00560c6c054808715ba00a401380e101ee040c3408059030a1a0a02ccadd005605dc03a40278052195456e802b010e02a418d814901a60c8c00880190a4a3d4c02c810303aa3584364800f0d961c3c05d86bf02fa009c0e28d3717d23c7405a867303ee02342a8857b0316025c4018bf8811b023412f8bbf0772208c13c405980322b74015808701520c6c0a480d3005214947a98aab001e03f40c28a9905260bcc46f88e111b2073c42188eb104622dc424817103f6025c79681cb0bc205cc6ff82a90e0a07f40d84029863602a40158add011e00a402180e080530c6c56e802b010e02a40a480d300b208fc7a9808f0c3e004400c8539017617840368029020607546b080f111921b4c0ef85b501f213e41e587d511da23cc4118bc910321edc5df86a105ba0284092855a80533d4c00c8011010e02a405d85e1062e023c30f822903ae00a2036c323063600ac2d68f1d0ebe05fc36e826111be236437e87090e161b0c40c8ae91092125416e85bb0ee500a61148f5300322b74015808701520524069832300b202ec2f08317011e187c0148097046a041405a8447180a2ffc61487b3071e01b211aca99107e237c1dc8c1504ea3cdc31c410581761b2411a806307a609d42a88423085604f408242358d9208c63898264805300640088add0056021c054814901a60c8c02c808f0c3e01dc05a801f0d9231e454c8029028a08d446f401f8032007c1e980d5034a3aac12f818f004e087e39f861c803f1c4c00f885d0d7e087c5f48382843f05f41f040778a3a1a6401c8077014e255483d41df8ebe2cc446f823111b1075e2bd8577089a025c05a838f088e2ffc3d98c2900db1c2c0ef4059811e00ac0a480a9010e003c07e800300da00a414982f31592016c0e78843115223ac10f805881a70b6402083bf108623ac3b98dad0ee213a40b884f1053a07540eb80d280b3016462a4235982a2e9c31c84f9082206fc40c412f846a04ba042c235010901b611a806c80b708d402d4275846a20aa138c2350711098e11a8c7a830708d40c1417f846a05fa12fc2351475097611a8fde84b308d45ba400b846a002a05bc235016d00ae11a802a849b08d41db4243846a1be20dccc550f6223ac0dc89e681f31b5407c423f8a4a006200fc713003d08f627782fd101a1ad20c5c87d15d217846ff8b0d03160aa4011420d8cfe147411e41cb817600620dbc6b30d6206e424e81b71b250716387851d0cfe1da200cc033003200420aec235005633b431f40198f16057404780a9010e00640e28235005602ac30f88c5103e236444d80a9039634ec0a486370eb9072e11a861f00560bec31e853b17010716047823505da0bc417782dd05b6187c055802b15e6071400e86d519da18d20e2c23505e20834015401982ba02ac18d808f010e006411a80a90056071411a802b0152))) (q (q (ReplayFast.packedGroup 6 0x38400f879d1ea5007e047808700da007c12740cd811e021c0368001003e0484066404d80562b747a9808f0c3e0c6c4978ee91dce23b436a86d30b722d2440c84ef0aaa0b9c172804c803f00ac055831b06460e1c30f83090b5e247417382e503063b9c46f87090e16179c60d892100d100060158add00da02ac042831b06460efc1c3808f010e187c0f18f53000206a40d5818d103223642f585e9107623b46cb8e6b06ca2ccc07c82a30ab5000601580e90452021c30f831702fa02d422380ed089a127c2f5800105ca090400f80d711510006043861f102e000440d401f95ba021c30f801f168a09020f1c02b00da02ac1918387011e021c30f80eb03520c24127406d863602ec2928f530bc201b40c641e180560c6c00780031ded07760ee80aa83bf02ac5bf80b483bb2df405a41db80560c6c07e80031ddd076637e8b5a83af155c30740d181a221720c8c1bf0cea1c3c0c88d13040619aa0eac6d9049e2c8c1688013037608ec71241b39b361ac209dc6810449019e292852f03662ed2022c13b0cfe3cd4299806708ae01120e8c37f0261073e0b88b2282cf0f4c0b341cb9c4a0292005c221001507060f1800a837f08dc00541bb9e92002a0d8c2b90015068617c800a833f139400541958bba002a0c9c7ed0015063e15a800a803f007c13e4007803e001a0c3c24900150606108800a82ff1b7c005417d8466002a0bdc27b00150296052800a82ef29f4005417197be002a0b4c1a1001500c6018800a8037007c00d41678d7a002a0b2c5fd0015057e39d800a82b7224c005415188d6002a0a4cff50015050e710800a8283007c3e7413f803e1faa09ec01f05d102c6058800a82630c3c005412f803e0762096c3150015027e00f809e824f0794005412583ba002a090c345001504561a3800a82270d440054111801602c45d88e210411043e00586d91b2a08445e740ad81fe002c3458c0718b238840278137015a395c75c40df8016301c0dd404180160d1c5e98ca901b2037c02040a7801609ec36f82910746029a085c6c9038a10ea084c00b0cfe026c1e986bc81ff017c005813f01fd0416209800a81ff09a457a8e210db6054207ac3130015028600586811126028463c80b2819f002c05280cf022903ce7e8826705120c92073c1e9001501862ef82a680a3002c05886df04f615ec3fc88dd04ba0a4413181c1009e014405d81a70a3a0c9430e80611879032e0058221057229f406c856f20520c3c20f83e5030e415c2b380ad04ba032c23e825904550006456800081cb0a340ed40d1801608b406840af8a261c443a3402f805e02ba06ec4ef05020cc206bcb0507210176340805c819b002c02f81dd121d019662c800a80c3019403082b08167002c28e85850bba0d4401c81e70926136412140a18016147433f858506a200e442a8f990446115c05080a510a502a613b82cd0e1e2ac436040a780163c740ca804e81431c6467b885c813b04d4147813080e701dc2bb807300760834111854b00a715dc28e867f0a5e086c1178b5904d618740298c4880ef002c10a8345059501d633f81f080e7002c010867f048a02c41a383e911b901b60c0800a80b304842d883851bc90146005857b01621b7c2a8825d080a10d2021c00b0d16147468982110c9a1d1c21281e5059e0ab406e81f28083034458d403d80161b6435f805f03ca3d24326868b202100a6005868b0db2085c326402789921e9200fc2eb0017002c01940198b6616d42778617210d002e00581e10032195401580a902860cf419f86fd0e1e1c5438c8103025a025c007831b13460f4c77b83228033015400580a900a200f47a9808f063602a401580b70016078418b833d0292040c00c80b3016a111c00f844d004e03f400786271532237c46c8b4917922064574817b0a460b6c07a8dde804f02ac05a868d004e21fc73780a100b1009e56e802b0082009c0508322803f007c08280ba803f1b64014852e803302a4005833d020600f47a9831b005602dc0f08019010e010c05a801f01fa059417988a8803f023c01e8f530016078405b80a9067a040c00c8043016a111c043861f0af600ac0a4831b062e01cc19180bb0bc201b4602801f0d922a64072883f11be22a41e183c51aae081c59040738c3e0efc16c8e390175010e2bd80710d32029c2e78076807b002c0f081ed0151002e02a804300ea00f4039831b001600ac054814901563d4c321846711be1bf45a4811f11cd026e38c8f6680eb00f40058043016e026c06680e700ea027418d4075804200fc03a40cd8016010c01086750449027656e802b0152025c7a9872101c101d604e81a500e902765d886750af638d40d386f5009e181c297409b8016010c046c675083501d603080210cea00fc03a8a6d019901d62bd867515a601d40c98218807b002c02180b70a4a023404d809d007a044406f83ad15ba03840a7802b0636025c05582d70d7500f600580b700861494046809b0cea02bc04e803d01ae03cc13f8b2281af0f4c207409d801602dc02180730a4a023404d80a9013a0c8a057c51d0ad611741fa8f72813717e433a802f0ade069406b8b230ace3ad418c803f0382044c7838e9102ce087a046c00b0cea2d8c38c885d064208bc67d84610426043c0058675011a1bac2198cac811b002c33a874704062faa03ac6751972) (ReplayFast.packedGroup 6 0x25ec77b88ed11d616dc2dc8bc9160a20e43d28cf300521d240244007864602ec0f0803d000100160158add070e18c435286d91f3a02d444b8749104a365c67983670296009a000c02b15ba0c6c04780870c3e00041b1800b1ea600942f08007015616bc0ed86a5002a040c46480f101da010400288ed11d62d24582884d1c7a39ac2cc859701f2011c2ad886902ea1284225855c800b00ac56e85af1ea617840478b4d0aae05cc1e5854d0c36214446f88d9103221242cc859700fe12840028140802b00ac56e8007010e002c7a9831b004a178405585af03b602140478bc3016a147400083630c3e1a6400a84671bfe04041bf8399073623b447586c90da614045a48819109a36843f48599023a01fc1bb812902da070c0be83e6802b00ac043800b1ea60c6c01285e1000e02ac2d781db0d4a00041b1808f0c3e1bf4384870b002a025c1c781ad0a3e14c43f4886900f603b447584a102e62d5c36a8030802b00ac0058f53063600942f0808f010e001c05585af178602d434c81db010a0004089817d00e2215401c815b0b0a03840a78063044e100463c893d169a38d405780a511e6066416081490f6e1802003c02b15ba002c7a9831b004a17840008363011e021c30f800701fa003c0018c5511d62c146f4812b102206e2003cadd1ea60c6c2f08363010e187c352805b020603c4008802d1bfe39d447688eb11e203845e48819109a225c6708abb0cb21a8405a8007002a029c09180c7078a025c0cd87cc805b021c008831b0dfa00b4025c1ef0af602c42a8852f04d22544025847b014e255a02dcf530636039c04b802d1bfe23b4417852f020a049444780e100de053c0fb8dc0805b00ac0408de90e121c2c016875b0ebe0e6c02d402d80562b742da85b309e600b2040cf530bc2236457480da805b025c0168f5280b700ac56e80971ea603e4016c38f0ab50096015800b1ea600041b1808f010e187c18d80bb015603fc07e800f0006009408188c901e203b402d81db0bd617a4016855a80b700ac56e85b9009a13f440880cb03710096015808f0636021c00580bb000203fc07e800f000600447a9861f004a025c1c7844d005a156c14c83c301ca377c5aa81af00be23ac2d68495024a2c140fa875d01060dfc096402d805602ac226800f01fa021c30f8851005a01343e188df11c2306c45b81b30a7901360158add0b6e16e4279402d8056003c07e80870c3e37a41cc88e111b2016c45b8ae904e61ac462a84bb02b900960478001017603fc007800b1ea6021c055831b00063b8405a869900221474089817d00e2215401c85850166053c10780630a061d1c4798e3500be0b043db8199024a07441f9400b80562b740008363011e021c30f831b0aa6002c04b824f005a040c46480f10686149405585af01da010402683c10402028c27984ef0ab600940608bcc809b2b74015861f0b5e0104076834301e2232402680a309e613bc27c855b0fca218c01285e711da23ac40c8b05109a1664040807f0282001454984a0809b2b7401588c90c3e0f1430d855b0a9a237c47284f310ae306c5e488190736067404c81570a8a01fc0a981408083350438488ed11d62f2442681eb0cb100c656e802b078a16bc30d855b11be236407c8c1b109202642a185970a8a092a016c24f0022002c000808f0a4a00ac56e8229012e021c30f831b015616bc016803101c201bc0a7804d0bce179405180410e162d543b886d50da623b435784f8808300ac56e85af014615342ad80f9008238f2051c0b90055013601585af169a1ee447688eb0daa306c40c8b051b960b84735801d0a7900c609080f71a560342016c02b015616bc043861f016a058c0ee81df0a7a2e7c36a86d3183606d446f8e6b0035002e0158001011e021c18d8011005a040c46480f10a4a02ac127800b01c239d437e80030e1200ac56e85af0c3e03b401885e70a9a156c2798e6b00831abc46f403180562d340e388ea801715bc0478041022a06c406c8177030e002c01f841f0232159c1dc85210262069c21e82711a2203f2016c02b15ba00440748001011e0c6c11480e701d602ac070814f049e00b42f385e5009a00c433180fd11d6377a026c02b0156021c30f80b502c604342a6855b0ff601348538e3c809b2b7401586d501f239ac1cd88df06123054170812f15ad00c608980e70ade147434c88550072056c249803108aa31e41d981cb022d00b656e802b015603ac07080e9169a198c475400180562b7404780870c3e0c6c19183bf0002040c46480f1009a025c0668f53005a17840b98ee91dce23b447986d30b6a2f2405184f30d42156a016c0cd0002040c043802d017602aa066c02b15ba013404b80870636023c000810311920c8c1df83870c3e149405580ed049e16bc48e81831dce239438485e700db1edc1f740698056429c6cb404d8056000408180850646021c18d80e900da045400f8f5300a202ac0aa802d80562b747a9808f0c3e0c6c07680f106460784352804d03063b9c41287090bd6237c47088d90a6220640ff886905ce00b403484a3082a0ffa026c02b15ba023c30f831b01da3d4c07888c90b7213cc02680cb8bd617a42ad406d8056023c08180f1077e0e1c07082ff02b239d4416882f0e1220e442281471895007e08a80ca80030c8c04780870c3e0c6c0008097019a)) (q (ReplayFast.packedGroup 6 0x13ba014c02b15ba37a4735888709dd009e055860f0ee223b460a8c1b103218fc2a0807d039a04fa012c019030a003c005824f000a040c04b816f0636000c0558f53071e021c1e1802311be236460a8c1b161a18fc29e855b03a60132011c02b15ba0ee4001816f06360004005824f1ea6025c055838f000a040c1a1801900420c8c00780fd010e37a43ae88870c360dfc26f83f706ee041c6ec8045043a2172010c02b15ba003c07e80ab010e0c341df8ef711be238446c88e50e0a306c1298ae90f6e366418180dc803300ac0058097049e001408183431ea6000c0008087015603fc12d8323016a058c1c380370baa00643648c791b2e01a42e9814511be188c60d84170b410066000870f00f1002e015816f0636021c00180010caa03a41278f530016058c00c80e1029e0084352870f01fe007c191810305fe009412886c10d9220f47748ef702f217a41518022804b00ac19183870352038467e8365058620ec41c80c911d62c3a010c02b029e0384055831b010e03f40078185002e16dc2dc80211bd2237c46c8c1b10322ba42a082e300261f4c04f402195ba038405584f909de1f5400988ed11d6306c6e5809f0a81007e02e8000803300ac56e824f000602ac00580b502c603a40088087003203f4007818502c20a1c61880ed170e16e455c807d013e23843eb8de90a010066000811502de1c3c55580ff01e600fc0b5813901aa06940b4806b065231e410d81330149002e0158003049e3d4c0b780110636000433f851d0b0a0284085800901c2053c00580170b5a0244069401780562b740c280fd0156021c3e18b550f72237c38387050bd60252009c31b03ae083a006c02b029e3d4c18d889b114a2ba43db820f161e155c1628707009a156a005c02b000202842c2851d02de0c6c07f81c5064631e40308ee8801300ac000867f0b0a045408483e901360c8c0d280cf1dee115c5cd400795ba00ac00180ab01c20cec01b85d5064606a41e390971c7620b4418861510e6217c43584171975000e008878b0006000433a85251ea602ec010831b0bc2001c070808b11da20bc5a48009012e064c08882ff11761ff4191400780020234001c0550006025c18d80bb000e03840a78525165a3d4a003c0bb000e0c6c0018001001614947a9852f0026005c62480bd01c6003403186fd1c91005e000821b07720f4c531843d1f05002e01580bb016e0c6c0018087000219fc03b85250a3a15dc03a803b1ea6088c24980fd0bc2014c2d68f1d0a9e3bbc0b2815f1771001e0158add0636000c04b80870a720c8c1c383bf000e03842928f53174a20b44178b05107223b46cb8de9104a312c0b986d30296167a003c02b15ba0c6c19183bf070e001c08180b70006025c04380010caa01cc05a85251ea6002c35280bb0316065c2f08a6311b221040618ee7088637a42d983ee801700ac56e8087077e0e1c07e800f030a0c3477b8ee900d2238447287050bd61064129806c800f0c8c18d8003012e00141df80e1000e3d4c0d18ba4800f00041fa813a800b000409083a8800700443c5802b15ba021c18d80e7020602dc05d800306c60014070814f05fe14947a9808b11da23ac4178b05116607e46f4812b1022001c07e800f030a1f0c71c85b50b660b8c27c84ef047a06dc02b860e800f000c05b80bb00021c3c0254005805615ec0588001014e05fc0bd816706fe050c0e487190b96019c2a8800f081a174a001c02b15ba02ec18d808706460e1c1df800301c206a42928f530bc238e40458ee71dd21884311862511d61b5441c8018800702dc0738001022a03d4028400180aa00ac047831b0002001c002800b015600440018f530bc2005c0158add033e040c00f80b51cde111c11c844d10fe220c1e283c306da198a00fc02b15ba067c35285e10b5e18c4345851d180e0604087804f0dfa05142338dff02020e6447587a5109a12fc2cb40038056001c00580ab0b5e00141b1831b011e007c07e800f0006189c0808e3d16aa05342f385e511be23841dc814f07820f0c60d88b702ee147c3598097037a04f40498dbe803f00040ea8004802f003c00181008017001c000831b011e002c07e80030c4e004407780b50a4a0222005c0050002001c18d808f0db23e7405a85251ea61784223800b0dfa2fba005cf5303420ee4531400580562b7400380010636023c1918005015616bc0c183bf03c2209477386fd0e121c2c36c819f010a237c47285e70bc2156c0818c1b100e20bc3db8f5302b2007c0218097016a0d0c01b8059082e0812002c32300020c6c047800b077e2fc447688eb17922c1441c81e1000a3d52005c323000e000418d808f00061b647ce80b5077e149411c8f52800f00ac18d808f049e3d4c00380bb015603fc07e800f0006189c012800b016a111c226889717fe344445488af0bd60f0c4398b0510c211c420b8e6b0eba0e6400b402580562b7431380ab06c60c6c070814f041e2d545d488eb0b6e16e41708b0511661d74359837f073209442778257075d002e01580010d16001c05d80ff01fa003c18d8003011e189c00880df001600541dc83d1035e2d5407284950b5a07d402f8137024e2b4a00ac14306ee04dc0418151009d002e375842d0376017a003cadd0056093c7a980010c620c6c0478323070e0efc05d80ab03c21a9400386fd17e2) (q (ReplayFast.packedGroup 5 0x4409a8003000e3d4c603804f001203840e0800b012e0314006800f003a1d746cb837f064604dc00a80fb1d72255c0c7400d8022001400086d9033e0712005c02b000a000433a8065180e013c008851d063616140568195054e0c8c2ef8ee90d9207140074009800a000433a8065180e013c18d8011000606fc0c8809b0d72003c04e800906aa30b401d8df2800f000400286750006073c0088001000a19d4017400580221e2c0158add000e0384002800301560c6c0a7800b1ea6022c53488eb018a198a005c02b000e053c18d8003015600142d78001001a1d6c5aa88df0dfa335460d800a801b00ac0008003015600142d786c9069a1c3c6c881630a7a306c46f882504da0c8a003c02b00060014003800d02c602ac2d78c18801b001c002800d002700ac7a9800100ee19fc00180ab0b5e1d6c46f8c1b169214f420680110a3a1e2c123811f063500363518000800f00ac00180ab000a16bc04380010caa0d34365816f1556021418d8103021602d40b1800d01ea001a006c02b15ba021c00186d3015600142d78097068600dc29e852b10ee03e442f8dc68017058c29e40079ea614f40c58870800b00ac0438003015605bc18d800b012e093c7a9800501c2053c03780c5002602d40b1800701fa003c0c280171c7616dc2dc82e305c20064081800d050d0066001800104521a0400e801a800f02d47a9816f063603fc00f80070205004e56e824f1ea6002c04b800501c20314037816f029e0c6c001800101560e3c043867f0032008419180ff01fa061471d82e305c2007401480130c1e15b447681af07fa20da00ec14f01c20c6c46f88d9105e2d24574831f0ab20764107401b805602ac6f48029003600745a78012804300ac2579096803300ac008851d000219fc364834d021603fc05440058056000c0058097010e02ac0028103003203f40078021016a058c0b08037050e16dc4518ab910c223846e48de9009a21b2010c02b15ba006407e800b012e093c0028103068605bc18d800301563d4c1c78087004a1074011802111be23644728c1b15d21edc6cc8771058a1bda010c02b000605bc18d80010016093c7a98097071e004400281030686006401083230a3a19fc012840d048e116c1da8457001e1d741bf8377020e0952011c0110016093c002851d000219fc012840d048e10f404380030156105400c8185001e03f47a9816f012e0c6c1e1802311be238446c8b49103222dc58685550ab21db405f81bd0d6500960158add000605bc18d800b049e3d4c04b80ab071e00140818343003200840c2800f01fa0c5c0438025004e00a446f88e518361edc6cc8303058a) (ReplayFast.packedGroup 2 0xcc008878b00560014000867500ca000c055831b000e3d4c00485af0bc23b9c191800b02e238cc5a687731bfe03841dc86fd032200d44738c13087a0622005c02b000602ac004831b000e3d4c006800f0236004c0a74009800600140008675001205c402f400980560014000867500ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h105 h122 h123 h125 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z4084,Z907,Z907⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,(R Z4163 u56 56),Z1079,Z1079⟩,Z1837,Z2680⟩,⟨⟨Z561,Z3911,Z561,Z561⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2818⟩,⟨⟨Z709,Z4011,Z709,Z709⟩,(R u32 Z1482 32),Z2265,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z4114,Z947,Z947⟩,Z1720,(R u57 Z2493 57)⟩,⟨⟨Z443,Z3780,Z443,Z443⟩,(R u7 Z1124 7),(R Z1875 u5 5),Z2697⟩,⟨⟨Z590,(R Z3934 u60 60),Z590,Z590⟩,Z1353,Z2061,Z2845⟩,⟨⟨Z766,Z4030,Z766,Z766⟩,Z1512,(R u105 Z2309 105),Z3317⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3614,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z991,Z4130,Z991,Z991⟩,Z1749,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,Z1163,(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),(R Z3963 u48 48),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 Z2896 128)⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1541 32),Z2357,Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3658,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4147,Z1039,Z1039⟩,Z1786,(R Z2620 u59 59)⟩,⟨⟨Z521,Z3877,Z521,Z521⟩,(R u57 Z1231 57),(R u7 Z1965 7),Z2785⟩,⟨⟨(R u70 Z670 70),Z3983,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1427 u96 96),(R u105 Z2200 105),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z876,Z4067,Z876,Z876⟩,(R Z1582 u96 96),Z2394,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z4088,Z921,Z921⟩,(R u105 (R u65 Z1681 65) 105),Z2434⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3733,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1846,Z2684⟩,⟨⟨Z567,Z3919,Z567,Z567⟩,Z1307,(R (R Z2035 u48 48) u56 56),Z2823⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2269,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4118,Z951,Z951⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨Z453,Z3786,Z453,Z453⟩,(R u7 Z1130 7),Z1883,Z2703⟩,⟨⟨(R Z601 u5 5),Z3943,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2098 105) 121),Z2850⟩,⟨⟨(R Z786 u96 96),Z4036,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,(R u105 Z2320 105),Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4134,Z1000,Z1000⟩,Z1758,Z2586⟩,⟨⟨Z490,Z3837,Z490,Z490⟩,Z1193,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u6 Z638 6),Z3967,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u105 Z2147 105),(R u57 Z2927 57)⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,Z1549,Z2365,Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3670,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4151,Z1048,Z1048⟩,Z1796,Z2639⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,Z1237,(R u7 Z1973 7),Z2790⟩,⟨⟨(R u70 Z679 70),Z3987,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),Z2252,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z884,Z4071,Z884,Z884⟩,(R u32 Z1589 32),Z2399,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z4106,Z929,Z929⟩,Z1696,(R u128 Z2471 128)⟩,⟨⟨Z424,Z3746,Z424,Z424⟩,(R u70 Z1100 70),Z1850,Z2688⟩,⟨⟨Z574,Z3925,Z574,Z574⟩,(R (R Z1318 u89 89) u122 122),Z2042,Z2835⟩,⟨⟨(R u71 Z729 71),Z4022,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2276,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3577,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u52 52),Z4122,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1736,Z2541⟩,⟨⟨Z463,Z3801,Z463,Z463⟩,(R u71 Z1146 71),Z1890,(R Z2721 u61 61)⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,(R u32 Z1376 32),(R u121 (R u105 Z2106 105) 121),Z2856⟩,⟨⟨Z792,Z4041,Z792,Z792⟩,(R Z1529 u96 96),Z2336,Z3333⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3627,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4139,Z1004,Z1004⟩,Z1769,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,Z1212,(R u70 Z1941 70),Z2762⟩,⟨⟨(R u6 Z650 6),(R Z3972 u56 56),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R Z2169 u122 122),(R u128 Z3097 128)⟩,⟨⟨Z856,Z4058,Z856,Z856⟩,Z1571,Z2372,Z3390⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3707,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4155 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3885,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1272,(R u7 Z1978 7),Z2797⟩,⟨⟨(R u7 Z694 7),(R Z3999 u48 48),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2257,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z894,Z4075,Z894,Z894⟩,(R (R u32 Z1610 32) u64 64),Z2410,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3555,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,(R Z4110 u60 60),Z937,Z937⟩,Z1705,(R u128 Z2477 128)⟩,⟨⟨Z434,Z3763,Z434,Z434⟩,Z1110,Z1864,Z2692⟩,⟨⟨Z578,Z3930,Z578,Z578⟩,(R Z1344 u59 59),Z2049,Z2839⟩,⟨⟨Z739,Z4026,Z739,Z739⟩,(R u32 Z1496 32),(R (R Z2299 u41 41) u61 61),(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z981,Z4126,Z981,Z981⟩,Z1744,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z471,Z3816,Z471,Z471⟩,(R u71 Z1153 71),(R Z1901 u69 69),Z2729⟩,⟨⟨Z618,Z3957,Z618,Z618⟩,(R u32 Z1381 32),Z2117,Z2888⟩,⟨⟨(R u1 Z804 1),(R Z4045 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2348,Z3341⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),(R (R Z4143 u48 48) u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1777,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z510,Z3873,Z510,Z510⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2780⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u96 96),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3178⟩,⟨⟨Z866,Z4062,Z866,Z866⟩,Z1576,Z2379,Z3424⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3713,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),(R Z4159 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,Z2676⟩,⟨⟨Z556,Z3906,Z556,Z556⟩,Z1280,(R u71 Z1994 71),Z2804⟩,⟨⟨(R u7 Z701 7),(R Z4007 u56 56),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2261,(R u128 Z3245 128)⟩,⟨⟨Z900,Z4080,Z900,Z900⟩,Z1640,Z2415,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4085,Z913,Z913⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),(R Z4164 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2681⟩,⟨⟨Z562,Z3916,Z562,Z562⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2819⟩,⟨⟨(R u71 Z714 71),Z4013,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2266,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,(R Z4115 u48 48),Z948,Z948⟩,Z1721,(R u57 Z2496 57)⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,(R u7 Z1126 7),(R Z1876 u5 5),Z2698⟩,⟨⟨Z593,Z3935,Z593,Z593⟩,Z1365,Z2063,Z2846⟩,⟨⟨Z769,Z4031,Z769,Z769⟩,Z1513,Z2311,Z3318⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3615,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z4131,Z992,Z992⟩,Z1751,Z2579⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,(R u32 Z1168 32),(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨(R Z632 u69 69),(R Z3964 u48 48),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1392 32),(R (R Z2142 u41 41) u58 58),(R u128 Z2899 128)⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),Z2358,Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4148,Z1041,Z1041⟩,Z1789,Z2626⟩,⟨⟨Z522,Z3878,Z522,Z522⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z2786⟩,⟨⟨(R u70 Z673 70),Z3984,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R u105 Z2209 105),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z878,Z4068,Z878,Z878⟩,(R Z1583 u96 96),Z2395,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4089,Z925,Z925⟩,(R u105 (R u65 Z1684 65) 105),(R u128 Z2464 128)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3735,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u70 Z1095 70),Z1847,Z2685⟩,⟨⟨Z568,Z3920,Z568,Z568⟩,Z1309,Z2038,Z2824⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2270,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R Z4119 u56 56),Z952,Z952⟩,Z1730,(R u57 Z2503 57)⟩,⟨⟨Z457,Z3787,Z457,Z457⟩,(R u71 Z1139 71),Z1884,Z2704⟩,⟨⟨(R Z602 u5 5),Z3944,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R u121 (R u105 Z2100 105) 121),Z2853⟩,⟨⟨(R Z789 u96 96),Z4037,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1525,(R Z2326 u125 125),Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3621,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,(R Z4136 u56 56),Z1001,Z1001⟩,Z1760,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,Z1196,(R u70 Z1935 70),Z2758⟩,⟨⟨(R u6 Z642 6),Z3968,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,(R u105 Z2148 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z847,(R Z4055 u48 48),Z847,Z847⟩,Z1550,Z2366,Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3689,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4152,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,Z1269,(R u7 Z1974 7),Z2791⟩,⟨⟨Z682,Z3993,Z682,Z682⟩,(R Z1453 u61 61),Z2254,Z3211⟩,⟨⟨Z886,Z4072,Z886,Z886⟩,(R u32 Z1595 32),Z2401,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z4107,Z931,Z931⟩,Z1698,(R u128 Z2473 128)⟩,⟨⟨Z425,Z3749,Z425,Z425⟩,(R u70 Z1102 70),Z1851,Z2689⟩,⟨⟨Z575,Z3926,Z575,Z575⟩,(R (R Z1319 u89 89) u122 122),Z2043,Z2836⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2278,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3578,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u52 52),Z4123,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1741,Z2547⟩,⟨⟨Z466,Z3803,Z466,Z466⟩,(R u71 Z1148 71),Z1892,(R Z2722 u61 61)⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,Z1377,(R u121 (R u105 Z2107 105) 121),Z2857⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),Z2337,Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3633,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,(R Z4140 u48 48),Z1013,Z1013⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,(R Z1213 u96 96),(R u70 Z1944 70),Z2770⟩,⟨⟨(R u6 Z651 6),(R Z3973 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,Z2170,Z3098⟩,⟨⟨Z858,(R Z4059 u56 56),Z858,Z858⟩,Z1572,Z2374,Z3412⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3708,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4156,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z553 u44 44),Z3886,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1274,(R u71 Z1988 71),Z2800⟩,⟨⟨(R u7 Z695 7),(R Z4000 u48 48),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2258,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z896,Z4076,Z896,Z896⟩,(R (R u32 Z1611 32) u64 64),Z2411,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3557,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z4111,Z939,Z939⟩,Z1707,(R u128 Z2481 128)⟩,⟨⟨Z437,Z3775,Z437,Z437⟩,(R u7 Z1116 7),Z1866,Z2693⟩,⟨⟨Z579,(R Z3931 u56 56),Z579,Z579⟩,(R Z1345 u59 59),Z2051,Z2840⟩,⟨⟨(R u32 Z745 32),Z4027,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1497 32),(R (R Z2301 u41 41) u61 61),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨Z188,Z3593,Z188,Z188⟩,⟨Z986,Z4127,Z986,Z986⟩,Z1745,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2730⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,Z1383,Z2135,Z2889⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1535 32),(R Z2351 u48 48),Z3372⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3653,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,(R (R Z4144 u48 48) u60 60),Z1032,Z1032⟩,Z1778,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,(R u57 Z1225 57),(R u70 Z1951 70),Z2782⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u96 96),(R (R Z2195 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z868,Z4063,Z868,Z868⟩,Z1578,Z2380,Z3427⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3715,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4160,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1829,Z2677⟩,⟨⟨Z557,Z3908,Z557,Z557⟩,Z1283,(R u71 Z1997 71),Z2805⟩,⟨⟨(R u7 Z703 7),(R Z4008 u56 56),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2262,(R u128 Z3246 128)⟩,⟨⟨Z902,Z4081,Z902,Z902⟩,(R u1 Z1647 1),Z2416,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3509,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,(R Z4086 u56 56),Z916,Z916⟩,(R u105 (R u65 Z1675 65) 105),Z2427⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3722,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1089 70),(R Z4165 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1840,Z2682⟩,⟨⟨Z564,Z3917,Z564,Z564⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2820⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2267,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3568,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z4116,Z949,Z949⟩,Z1722,(R u57 Z2497 57)⟩,⟨⟨Z450,Z3783,Z450,Z450⟩,(R u7 Z1127 7),Z1880,Z2700⟩,⟨⟨Z596,Z3936,Z596,Z596⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2093 105) 121),Z2847⟩,⟨⟨Z772,Z4032,Z772,Z772⟩,Z1514,(R u105 Z2313 105),Z3319⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3616,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,(R Z4132 u48 48),Z993,Z993⟩,Z1752,Z2580⟩,⟨⟨Z484,Z3833,Z484,Z484⟩,(R u32 Z1174 32),(R u6 Z1923 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z3965,Z633,Z633⟩,Z1403,(R (R Z2143 u44 44) u58 58),(R u128 Z2902 128)⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),Z2359,Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,(R Z4149 u56 56),Z1043,Z1043⟩,Z1794,Z2627⟩,⟨⟨Z524,Z3879,Z524,Z524⟩,(R u57 Z1234 57),(R u7 Z1968 7),Z2787⟩,⟨⟨(R u70 Z676 70),Z3985,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R u105 Z2211 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z880,(R Z4069 u48 48),Z880,Z880⟩,(R Z1584 u96 96),Z2396,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4102,Z926,Z926⟩,Z1693,(R u128 Z2467 128)⟩,⟨⟨Z421,Z3737,Z421,Z421⟩,(R u70 Z1097 70),Z1848,Z2686⟩,⟨⟨Z569,(R Z3923 u48 48),Z569,Z569⟩,Z1312,Z2039,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,Z2271,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,(R Z4120 u60 60),Z963,Z963⟩,Z1731,(R u57 Z2505 57)⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,(R u71 Z1142 71),Z1886,Z2706⟩,⟨⟨Z607,Z3946,Z607,Z607⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),Z2854⟩,⟨⟨(R Z790 u96 96),Z4038,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1526,Z2329,Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3623,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4137 u60 60),Z1002,Z1002⟩,Z1763,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z495,Z3840,Z495,Z495⟩,Z1202,(R u70 Z1938 70),Z2760⟩,⟨⟨(R u6 Z644 6),Z3970,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,(R u105 Z2152 105),(R u128 Z3095 128)⟩,⟨⟨Z849,Z4056,Z849,Z849⟩,Z1552,Z2367,Z3386⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3690,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z548,Z3883,Z548,Z548⟩,Z1270,(R u7 Z1976 7),Z2792⟩,⟨⟨Z686,Z3995,Z686,Z686⟩,Z1456,Z2255,Z3231⟩,⟨⟨Z889,(R Z4073 u56 56),Z889,Z889⟩,(R u32 Z1601 32),(R Z2404 u48 48),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z4108,Z933,Z933⟩,Z1701,Z2474⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,(R u70 Z1103 70),Z1852,Z2690⟩,⟨⟨Z576,Z3927,Z576,Z576⟩,(R (R Z1320 u89 89) u122 122),Z2045,Z2837⟩,⟨⟨(R u71 Z732 71),(R Z4024 u48 48),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2280,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u52 52),(R Z4124 u48 48),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1742,Z2548⟩,⟨⟨Z468,Z3805,Z468,Z468⟩,(R u71 Z1150 71),Z1895,(R Z2725 u61 61)⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,Z1378,(R u121 (R u105 Z2109 105) 121),Z2858⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),Z2339,Z3337⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,(R Z4141 u48 48),Z1022,Z1022⟩,Z1774,Z2594⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,(R Z1215 u96 96),(R u70 Z1947 70),Z2771⟩,⟨⟨(R u6 Z653 6),(R Z3974 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z860,(R Z4060 u60 60),Z860,Z860⟩,Z1573,Z2376,Z3415⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3710,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4157,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1826,Z2674⟩,⟨⟨Z554,Z3903,Z554,Z554⟩,Z1275,(R u71 Z1991 71),Z2801⟩,⟨⟨(R u7 Z697 7),Z4001,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),Z2259,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z897,Z4078,Z897,Z897⟩,(R (R u32 Z1612 32) u64 64),Z2412,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3559,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z4112,Z942,Z942⟩,Z1710,Z2483⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,(R u7 Z1120 7),Z1869,Z2695⟩,⟨⟨Z580,(R Z3932 u56 56),Z580,Z580⟩,(R Z1346 u59 59),Z2054,Z2843⟩,⟨⟨(R u32 Z751 32),(R Z4028 u56 56),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,(R (R Z2302 u41 41) u61 61),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨⟨Z189,Z3596,Z189,Z189⟩,⟨Z987,(R Z4128 u56 56),Z987,Z987⟩,Z1746,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,(R u71 Z1156 71),(R u6 Z1914 6),Z2736⟩,⟨⟨Z625,Z3960,Z625,Z625⟩,(R u32 Z1386 32),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u128 Z2890 128)⟩,⟨⟨(R u1 Z809 1),Z4047,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1537 32),(R Z2353 u48 48),Z3373⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3654,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,(R Z4145 u48 48),Z1035,Z1035⟩,Z1780,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,(R u57 Z1226 57),Z1952,Z2783⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1424 u96 96),(R (R Z2196 u41 41) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z873,Z4065,Z873,Z873⟩,Z1579,Z2381,Z3432⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3716,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4161,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1832,Z2678⟩,⟨⟨Z558,Z3909,Z558,Z558⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u7 Z704 7),(R Z4009 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),Z2263,(R u128 Z3247 128)⟩,⟨⟨Z903,(R Z4082 u48 48),Z903,Z903⟩,(R u1 Z1653 1),Z2419,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3510,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,(R Z4087 u60 60),Z919,Z919⟩,(R u65 Z1679 65),Z2433⟩,⟨⟨(R u65 Z405 65),Z3724,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),(R Z4166 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,Z2683⟩,⟨⟨Z565,Z3918,Z565,Z565⟩,Z1306,Z2005,Z2821⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),Z2268,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z4117,Z950,Z950⟩,Z1725,(R u57 Z2499 57)⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,(R u7 Z1129 7),Z1881,Z2701⟩,⟨⟨Z599,Z3938,Z599,Z599⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2096 105) 121),Z2849⟩,⟨⟨Z778,Z4033,Z778,Z778⟩,Z1516,(R u105 Z2315 105),Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3619,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4133,Z998,Z998⟩,Z1754,Z2583⟩,⟨⟨Z487,Z3835,Z487,Z487⟩,(R Z1186 u56 56),(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3966,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u105 Z2145 105),Z2908⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4053,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,Z2363,Z3382⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3668,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,(R Z4150 u60 60),Z1045,Z1045⟩,Z1795,Z2630⟩,⟨⟨Z526,Z3880,Z526,Z526⟩,(R u57 Z1235 57),(R u7 Z1971 7),Z2788⟩,⟨⟨(R u70 Z677 70),Z3986,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R Z2221 u123 123),(R u128 Z3198 128)⟩,⟨⟨Z882,Z4070,Z882,Z882⟩,(R Z1585 u96 96),Z2398,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z4105 u48 48),Z928,Z928⟩,Z1695,(R u128 Z2469 128)⟩,⟨⟨Z422,Z3739,Z422,Z422⟩,(R u70 Z1099 70),Z1849,Z2687⟩,⟨⟨Z570,(R Z3924 u48 48),Z570,Z570⟩,(R (R Z1317 u89 89) u122 122),Z2040,Z2833⟩,⟨⟨(R u71 Z727 71),Z4021,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2273,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u52 52),Z4121,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1733,(R u57 Z2506 57)⟩,⟨⟨Z460,Z3791,Z460,Z460⟩,(R u71 Z1144 71),Z1889,Z2707⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,Z1375,(R u121 (R u105 Z2104 105) 121),Z2855⟩,⟨⟨(R Z791 u96 96),(R Z4040 u48 48),(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1528 u96 96),Z2335,Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3625,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,Z1768,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,(R Z1210 u96 96),(R u70 Z1940 70),Z2761⟩,⟨⟨(R u6 Z648 6),(R Z3971 u56 56),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,Z2161,(R u128 Z3096 128)⟩,⟨⟨Z854,Z4057,Z854,Z854⟩,Z1553,Z2368,Z3388⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,(R Z4154 u56 56),Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3884,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1271,(R u7 Z1977 7),Z2796⟩,⟨⟨(R u7 Z688 7),Z3997,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,Z2256,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z892,(R Z4074 u60 60),Z892,Z892⟩,(R (R u32 Z1609 32) u64 64),Z2409,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3553,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,(R Z4109 u56 56),Z935,Z935⟩,Z1704,(R u128 Z2475 128)⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,Z1105,Z1860,Z2691⟩,⟨⟨Z577,Z3928,Z577,Z577⟩,Z1322,Z2048,Z2838⟩,⟨⟨Z735,Z4025,Z735,Z735⟩,(R u32 Z1494 32),(R (R Z2297 u41 41) u61 61),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨Z161,Z3589,Z161,Z161⟩,⟨Z978,Z4125,Z978,Z978⟩,Z1743,Z2560⟩,⟨⟨Z469,Z3806,Z469,Z469⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z616,Z3956,Z616,Z616⟩,(R u32 Z1380 32),(R u105 Z2112 105),(R u128 Z2887 128)⟩,⟨⟨(R u1 Z802 1),(R Z4044 u56 56),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),Z2346,Z3339⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3645,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),(R Z4142 u48 48),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1775,Z2607⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,(R u57 Z1220 57),(R u70 Z1949 70),(R Z2776 u56 56)⟩,⟨⟨Z656,Z3976,Z656,Z656⟩,Z1421,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨Z863,Z4061,Z863,Z863⟩,Z1575,Z2378,Z3417⟩⟩,⟨⟨⟨Z368,Z3712,Z368,Z368⟩,⟨(R u6 Z1069 6),(R Z4158 u56 56),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,Z2675⟩,⟨⟨Z555,Z3904,Z555,Z555⟩,Z1277,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),Z2260,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z898,Z4079,Z898,Z898⟩,(R (R u32 Z1613 32) u64 64),Z2413,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3563,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z4113,Z945,Z945⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨Z442,Z3778,Z442,Z442⟩,(R u7 Z1122 7),(R Z1874 u5 5),Z2696⟩,⟨⟨Z587,(R Z3933 u60 60),Z587,Z587⟩,(R Z1347 u59 59),Z2060,Z2844⟩,⟨⟨(R Z761 u48 48),(R Z4029 u60 60),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1500,(R u105 Z2307 105),(R u128 (R Z3316 u96 96) 128)⟩⟩,⟨⟨⟨Z190,Z3613,Z190,Z190⟩,⟨Z990,(R Z4129 u60 60),Z990,Z990⟩,Z1748,(R Z2566 u58 58)⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,Z1158,(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1387 32),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u128 Z2893 128)⟩,⟨⟨(R u1 Z811 1),Z4048,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),Z2356,Z3375⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3656,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,(R Z4146 u48 48),Z1037,Z1037⟩,Z1784,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,(R u57 Z1229 57),Z1958,Z2784⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1426 u96 96),(R u105 Z2198 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z875,Z4066,Z875,Z875⟩,(R Z1581 u96 96),Z2382,Z3433⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3718,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),(R (R Z4162 u56 56) u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,Z2679⟩,⟨⟨Z559,Z3910,Z559,Z559⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2817⟩,⟨⟨(R u7 Z706 7),(R Z4010 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z905,Z4083,Z905,Z905⟩,(R Z1661 u41 41),Z2422,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
