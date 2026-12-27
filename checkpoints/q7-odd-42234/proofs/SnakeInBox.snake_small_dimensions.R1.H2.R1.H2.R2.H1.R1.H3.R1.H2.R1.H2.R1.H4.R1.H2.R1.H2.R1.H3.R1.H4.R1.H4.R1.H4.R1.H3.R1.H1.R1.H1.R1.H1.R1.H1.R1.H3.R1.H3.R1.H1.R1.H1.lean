import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438324271) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 51133398278171)) (node (node (lf 86321931657363) (lf 1153061708313116862) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 12101532526851584983048) (lf 53332690034775)) (node (node (lf 120407194837147) (lf 3178789) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 1917034) (lf 103915996995749) (lf 103915996995749)) (lf 5436465223) (lf 9445746397716005191840)) (node (node (lf 10625756950164884652056) (lf 3244369) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8389107765) (lf 119311307530389) (lf 127008828350631))) (node (node (node (lf 13423149193) (lf 1144045712428351662) (lf 13423149193) (lf 13423149193)) (node (lf 128105521160359) (lf 3506559) (lf 128105521160359) (lf 128105521160359)) (lf 11953940561512800755778) (lf 122610245001371)) (node (node (lf 47830433718291) (lf 3293443) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 105784551419033653416149022)) (node (node (lf 6241361947) (lf 3178801) (lf 6241361947) (lf 6241361947)) (lf 170427658059798) (lf 14966972615) (lf 15772459235)) (node (node (lf 87650737709102135901454371) (lf 3359067) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429847708) (lf 52232641372183) (lf 57731139051561))) (node (node (node (lf 1204243) (lf 141303956185273) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369121227842879528) (lf 126458199326806) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 129206509478091) (lf 140202699579599)) (node (node (lf 14832607389) (lf 3522871) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 123159329751240) (lf 6778560549)) (node (node (lf 55528357437477) (lf 3342691) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 972895731106496662) (lf 1117020815994978472))) (node (node (node (lf 14161207443) (lf 140754468700348) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 109963242962996) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 121510733455517)) (node (node (lf 101715631349897) (lf 3211543) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 630859) (lf 1585320401323032608)) (node (node (lf 14966595743) (lf 3178821) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 14295916691) (lf 61029808365639)) (node (node (lf 1026915284316102818) (lf 3211631) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1441185969645944864) (lf 136903762026697) (lf 129207784521898)))) (node (node (node (node (lf 1335443) (lf 13503584176538449985582) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 3219847) (lf 126455515504802) (lf 126455515504802)) (lf 15235375299) (lf 12765570287955625000986)) (node (node (lf 117108525670547) (lf 141304358969569) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685025453) (lf 1523770) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 53332690001999)) (node (node (lf 102815008776339) (lf 3211559) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 2031736) (lf 103916265447573) (lf 103916265447573)) (lf 6375989323) (lf 1859683)) (node (node (lf 88521290514584) (lf 3375445) (lf 88521290514584) (lf 88521290514584)) (lf 68723570810909) (lf 121510599237781) (lf 1044962122311188646))) (node (node (node (lf 1417373) (lf 203416228479026) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 102264782405656) (lf 128105521160357) (lf 128105521160357)) (lf 125907840311491) (lf 999920078253801626)) (node (node (lf 5838659603) (lf 3449251) (lf 5838659603) (lf 5838659603)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 140202833862875)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 1712209) (lf 15504007363)) (node (node (lf 15235063971) (lf 3178845) (lf 15235063971) (lf 15235063971)) (lf 4228341807) (lf 1540282755446259734) (lf 128108608659625))) (node (node (node (lf 5570207763) (lf 140754200363192) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 116559507521576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687899719) (lf 68725987057741)) (node (node (lf 1261025489527668744) (lf 3211535) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11879678120) (lf 138552827412566) (lf 11879678120) (lf 11879678120)) (lf 120410416439491) (lf 9371954918371161194654)) (node (node (lf 2214846487) (lf 3522875) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 6107603027) (lf 125909316706469)) (node (node (lf 10773348923201055662114) (lf 3457381) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866527) (lf 119311441764553) (lf 7449960491))) (node (node (node (lf 1220629) (lf 210015244632158) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 123157382692916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1035941177416278210) (lf 139103322218709)) (node (node (lf 7969822190145161576596) (lf 3408153) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 837768498751226002) (lf 139653010145376) (lf 837768498751226002) (lf 837768498751226002)) (lf 6241755205) (lf 141302345490649)) (node (node (lf 12819095703) (lf 3162439) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 14698569923) (lf 13208364209916567371846)) (node (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 123709622395033) (lf 7181475885)))) (node (node (node (node (lf 1122313) (lf 140203773485263) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 3441021) (lf 57727649128485) (lf 57727649128485)) (lf 55530236715075) (lf 122610379350227)) (node (node (lf 117110136316053) (lf 141304291852512) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 128107132035271) (lf 69825498701855)) (node (node (lf 837756402579759250) (lf 3424553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 139654620758136) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449862223) (lf 6778806307)) (node (node (lf 1335331) (lf 3490133) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 8117540287063797563540) (lf 66527500755045))) (node (node (node (lf 385055) (lf 15168323762) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 119856968712216) (lf 128104984289417) (lf 128104984289417)) (lf 125908377215173) (lf 53332555817045)) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 123710025162911)) (node (node (lf 10537361557) (lf 3473717) (lf 10537361557) (lf 10537361557)) (lf 136351858458792) (lf 1513254010252525640) (lf 8634112179769926238370)) (node (node (lf 12013887651) (lf 3318163) (lf 12013887651) (lf 12013887651)) (lf 516127) (lf 122610110881991) (lf 136904835899593))) (node (node (node (lf 5570256915) (lf 1153058409375531192) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 125355600674856) (lf 129204361732267) (lf 129204361732267)) (lf 12027736546106405347394) (lf 105180088500219139439820828)) (node (node (lf 101715631349911) (lf 3326223) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 53332690051153)) (node (node (lf 4228112411) (lf 3375425) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 5839151171) (lf 1044961022799544484)) (node (node (lf 99517413499043) (lf 3408231) (lf 99517413499043) (lf 99517413499043)) (lf 139650795946142) (lf 136904298930391) (lf 13355938164155175485482))) (node (node (node (lf 46732801122323) (lf 1720444884026638398) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 1474612) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 139103053717709)) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 136354743648356) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 141302345474265)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 51132995624981) (lf 13208364209366475784230)) (node (node (lf 56628003282983) (lf 3473779) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 8265118743802991411352) (lf 8389435437)))) (node (node (node (node (lf 145140367032329) (lf 1144045712696983758) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920940892388331913224) (lf 3383707) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 55530505183301) (lf 121510733439131)) (node (node (lf 954862087519248530) (lf 3195139) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 119311039013061) (lf 69825364451407)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (lf 3422871575) (lf 16040730831) (lf 7181459523)) (node (node (lf 2886000675) (lf 3424599) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 990910679573102740) (lf 66527500754985))) (node (node (node (lf 1433759) (lf 3080313) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276696404162) (lf 51133398294605)) (node (node (lf 117657945956498) (lf 3326217) (lf 117657945956498) (lf 117657945956498)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 140202699612375)) (node (node (lf 12684894365) (lf 3408183) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 123709085556937) (lf 6778806309)) (node (node (lf 29139809902627) (lf 3440993) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 118211661586583) (lf 1117020816129425608))) (node (node (node (lf 12013707411) (lf 141304224522429) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 136350717116456) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 139103322218715)) (node (node (lf 101715631349909) (lf 3227925) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 138553095848026) (lf 417811) (lf 417811)) (lf 1053962173398212802) (lf 1585320401457348688)) (node (node (lf 6375858207) (lf 3547567) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 102157552558725185994768402) (lf 1892455)) (node (node (lf 125905692598437) (lf 3539303) (lf 125905692598437) (lf 125905692598437)) (lf 4228259873) (lf 136903762043033) (lf 129207851638955))) (node (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 401453) (lf 109963645616186) (lf 401453) (lf 401453)) (lf 57729796874309) (lf 9298167940976811344028)) (node (node (lf 10404224882845128286226) (lf 3178785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 1884262) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 141302345441441)) (node (node (lf 2214830105) (lf 3244363) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 1531274456545771540) (lf 131407277777095)) (node (node (lf 10847144907794660253730) (lf 3375481) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 13356277955) (lf 9150593986187708924056) (lf 69826438324327))))) (node (node (node (node (node (lf 548883) (lf 69826438291535) (lf 548883) (lf 548883)) (node (lf 95668787273890) (lf 3506553) (lf 95668787273890) (lf 95668787273890)) (lf 14161600707) (lf 51133398212635)) (node (node (lf 99516071190675) (lf 140203706269886) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023240) (lf 53332690034767)) (node (node (lf 102814874558611) (lf 3227941) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 136355146301546) (lf 103915996995733) (lf 103915996995733)) (lf 6376005711) (lf 9445746397716005126304)) (node (node (lf 123705863954589) (lf 3260753) (lf 123705863954589) (lf 123705863954589)) (lf 8389107757) (lf 121510330785989) (lf 131407143297191))) (node (node (node (lf 630813) (lf 811091) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 3539327) (lf 128104447402121) (lf 128104447402121)) (lf 117111478853827) (lf 120410684874907)) (node (node (lf 2080579607) (lf 3326211) (lf 2080579607) (lf 2080579607)) (node (lf 7449600047) (lf 138551887888456) (lf 7449600047) (lf 7449600047)) (lf 128107668906121) (lf 105785658228184424664121374)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (lf 170428463366166) (lf 16040714439) (lf 15369789635)) (node (node (lf 11208532131) (lf 3391835) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 1540282755446358086) (lf 66527500509225))) (node (node (node (lf 1543675923) (lf 141303956054201) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 98967321215016) (lf 58827831877675) (lf 58827831877675)) (lf 56629748359235) (lf 53332555767885)) (node (node (lf 1261025489527685140) (lf 3293453) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 97318524526761) (lf 128657222615126) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 140202699579551)) (node (node (lf 8117414157133615939732) (lf 3359035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 123159329734856) (lf 13134550210374361710628)) (node (node (lf 55528894308389) (lf 3375461) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 999917878962077846) (lf 1925227))) (node (node (node (lf 12013756563) (lf 16980345020) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023044291) (lf 139103053766861)) (node (node (lf 119309428072601) (lf 3227927) (lf 119309428072601) (lf 119309428072601)) (node (lf 12148170899) (lf 1835104) (lf 12148170899) (lf 12148170899)) (lf 5436448837) (lf 123710025212121)) (node (node (lf 10671579287) (lf 3195205) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 14698602707) (lf 61029808365607)) (node (node (lf 1026919682362613922) (lf 3285391) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 175926021586976) (lf 119311307448473) (lf 1071985919098699946)))) (node (node (node (node (lf 1597587) (lf 140203773485287) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 3375485) (lf 1384489) (lf 1384489)) (lf 8338874188302428700867) (lf 12765570287955624935450)) (node (node (lf 117110136283283) (lf 141304224751841) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 69825498701911)) (node (node (lf 120407194820755) (lf 3227943) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 2064508) (lf 101716973625493) (lf 101716973625493)) (lf 7449731147) (lf 6913040483)) (node (node (lf 123156108132508) (lf 3391829) (lf 123156108132508) (lf 123156108132508)) (lf 95509714816837451367415836) (lf 119311307415701) (lf 1071984270166769830))) (node (node (node (lf 1679517) (lf 1859795) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (lf 125908377182403) (lf 990912328639266970)) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 123710025195679)) (node (node (lf 6241361941) (lf 3375413) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 53331750412365) (lf 15504007331)) (node (node (lf 11476983971) (lf 3277149) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 12617996332616565440534) (lf 136904835915977))) (node (node (node (lf 1812127763) (lf 140754200232120) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 117659019165736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47834057990211) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 129206509461699) (lf 9371954918371161129118)) (node (node (lf 4228128799) (lf 3195197) (lf 4228128799) (lf 4228128799)) (lf 105016045559987) (lf 5704933443) (lf 128108474179749)) (node (node (lf 95119098552483) (lf 3506533) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 136903762043093) (lf 7181459531))) (node (node (node (lf 29138736029715) (lf 210015244632126) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 1035945575462789314) (lf 123709890928797)) (node (node (lf 7969822186296669536392) (lf 3424537) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 630853) (lf 123710025179297)) (node (node (lf 14966579351) (lf 3342663) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 14698569875) (lf 13208364209916567371814)) (node (node (lf 2751782947) (lf 3359091) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 136904298930329) (lf 8389484621)))) (node (node (node (node (lf 40134926082057) (lf 140203773485231) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331929636) (lf 3506557) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 46734412128323) (lf 122610379350219)) (node (node (lf 117110136348821) (lf 141304157634784) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 52232909938767)) (node (node (lf 981871590655615122) (lf 3457321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 139654889193596) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448523) (lf 7181492323)) (node (node (lf 2617548835) (lf 3539285) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 990910679573217428) (lf 57731273498697))) (node (node (node (lf 647199) (lf 2039929) (lf 647199) (lf 647199)) (node (lf 128105521160329) (lf 123155503644696) (lf 128105521160329) (lf 128105521160329)) (lf 125908377247941) (lf 53332555817037)) (node (node (lf 118208171548823) (lf 3178761) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 1736788) (lf 12819226791) (lf 12819226791)) (lf 50033081294923) (lf 140202833862863)) (node (node (lf 12684861595) (lf 3506485) (lf 12684861595) (lf 12684861595)) (lf 136351858458776) (lf 1513262256791076940) (lf 1876069)) (node (node (lf 15235113123) (lf 3342687) (lf 15235113123) (lf 15235113123)) (lf 1040447) (lf 122610110881943) (lf 136904835899561))) (node (node (node (lf 82814444134824463330082835) (lf 2072701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 126455112319016) (lf 102815948431523) (lf 102815948431523)) (lf 113812943986883) (lf 105181121531399715726917660)) (node (node (lf 101715094462601) (lf 3522835) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 1053955576194228418) (lf 53332690051105)) (node (node (lf 6375596059) (lf 3408193) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 5839151123) (lf 1044961022799544484)) (node (node (lf 125905692565667) (lf 3424615) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 123709622509721) (lf 131407411962059))) (node (node (node (lf 29139004497941) (lf 141304358887647) (lf 29139004497941) (lf 29139004497941)) (node (lf 368683) (lf 136351522422836) (lf 368683) (lf 368683)) (lf 44535120453701) (lf 139103053717661)) (node (node (lf 50031738724379) (lf 3195163) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674136125476) (lf 138553766936676) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14832738507) (lf 123709890961569)) (node (node (lf 2214846489) (lf 3490121) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 46734814781461) (lf 131407277777123)) (node (node (lf 6912548903) (lf 3506547) (lf 6912548903) (lf 6912548903)) (lf 6644359235) (lf 9150593986187843240088) (lf 1639368545190641708)))) (node (node (node (node (lf 110512261243017) (lf 1144045712696983726) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 3408255) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 121510733373595)) (node (node (lf 954862087519273109) (lf 3219847) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 69825364451359)) (node (node (lf 2214830107) (lf 3244331) (lf 2214830107) (lf 2214830107)) (lf 4228177943) (lf 13893198023) (lf 7181459491)) (node (node (lf 3422871587) (lf 3473751) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 1761367) (lf 57731273269289))) (node (node (node (lf 1695903) (lf 25233924200) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 1245208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276964839618) (lf 68725718605909)) (node (node (lf 117658348617879) (lf 3178765) (lf 117658348617879) (lf 117658348617879)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 12175328519692063703115) (lf 122610245099679)) (node (node (lf 14832378013) (lf 3424567) (lf 14832378013) (lf 14832378013)) (lf 33539064487963) (lf 1008921229322191048) (lf 55531981545509)) (node (node (lf 55528088969251) (lf 3490145) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 122609976533143) (lf 1117020816129425576))) (node (node (node (lf 14161191059) (lf 17181941980) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 138549740404776) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 123709890977949)) (node (node (lf 119307817394325) (lf 3277077) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 139652607492186) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 1585320401457348640)) (node (node (lf 10805829787) (lf 3391811) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 14430150867) (lf 61029942616135)) (node (node (lf 125906229469349) (lf 3391851) (lf 125906229469349) (lf 125906229469349)) (lf 4094042145) (lf 123709622493385) (lf 130857656139978))) (node (node (node (lf 10182836931263069331474) (lf 140754603065566) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 44535120437257) (lf 9298167940976811278492)) (node (node (lf 10404368998033204142098) (lf 3211553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674136010772) (lf 136354877866086) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 990906280989769924) (lf 141302345375905)) (node (node (lf 53328528777241) (lf 3342667) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 1531270608053633044) (lf 131407277777063)) (node (node (lf 96218610196643) (lf 3408249) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 1794139) (lf 61030076833871))))) (node (node (node (node (node (lf 548899) (lf 69826438291503) (lf 548899) (lf 548899)) (node (lf 126455112851618) (lf 3539321) (lf 126455112851618) (lf 126455112851618)) (lf 15235342531) (lf 52232909905947)) (node (node (lf 117108257235091) (lf 141304359002361) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077006856) (lf 69825498701915)) (node (node (lf 120407060603027) (lf 3309861) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 138554169589866) (lf 99517816152213) (lf 99517816152213)) (lf 7449747535) (lf 9445746397715736690848)) (node (node (lf 123705863954585) (lf 3342673) (lf 123705863954585) (lf 123705863954585)) (lf 8389107741) (lf 121510330785941) (lf 1071984270166999238))) (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 92369177608216) (lf 128104984289445) (lf 128104984289445)) (lf 125907571876035) (lf 999920078253867210)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 139651399532616) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 123710025195735)) (node (node (lf 4093911069) (lf 3244337) (lf 4093911069) (lf 4093911069)) (lf 1396149972701069334) (lf 16040845519) (lf 15369789603)) (node (node (lf 11476967587) (lf 3440987) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 1540282755446358038) (lf 136904835916005))) (node (node (node (lf 1812111379) (lf 136904835801273) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (lf 47834058006599) (lf 68725987057749)) (node (node (lf 1261021641035644936) (lf 3326221) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11879694508) (lf 1753174) (lf 11879694508) (lf 11879694508)) (lf 129206375243971) (lf 9371954918371161194702)) (node (node (lf 1302559) (lf 3391803) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 1728595) (lf 128108474425541)) (node (node (lf 55528894341157) (lf 3391845) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 999917328870719638) (lf 7449960547))) (node (node (node (lf 14161240211) (lf 2089087) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 117659824472116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023109831) (lf 139103053766813)) (node (node (lf 6789122479188201341064) (lf 3277079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 136354475212896) (lf 12550824099) (lf 12550824099)) (lf 6241787981) (lf 141302345490653)) (node (node (lf 12819095707) (lf 3227973) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 14430134467) (lf 56631493189671)) (node (node (lf 1026919682631049378) (lf 3309935) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 175925887369248) (lf 136903762026649) (lf 8389484645)))) (node (node (node (node (lf 1597603) (lf 131407411994831) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 3391869) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 12765561280206010400794)) (node (node (lf 99516339658901) (lf 141304291885304) (lf 99516339658901) (lf 99516339658901)) (node (lf 846773498580123812) (lf 138550948364346) (lf 846773498580123812) (lf 846773498580123812)) (lf 110514274869385) (lf 53332690001951)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 2080894) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 7181475939)) (node (node (lf 123156108132504) (lf 3424597) (lf 123156108132504) (lf 123156108132504)) (lf 103916399665325) (lf 121510330671253) (lf 1071983720075411622))) (node (node (node (lf 1679533) (lf 1859763) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 116558433779736) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 999919527894007962)) (node (node (lf 10256777031044749778962) (lf 3514795) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 123710025162959)) (node (node (lf 6241624093) (lf 3391797) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 53331750412361) (lf 15772442819)) (node (node (lf 12013854883) (lf 3342685) (lf 12013854883) (lf 12013854883)) (lf 8523341883) (lf 122610110882003) (lf 136904835915945))) (node (node (node (lf 3422740499) (lf 136904768684216) (lf 3422740499) (lf 3422740499)) (node (lf 96218878664867) (lf 119858042454056) (lf 96218878664867) (lf 96218878664867)) (lf 56630687883331) (lf 68725718556749)) (node (node (lf 101715094462613) (lf 3260687) (lf 101715094462613) (lf 101715094462613)) (node (lf 434227) (lf 123159932829786) (lf 434227) (lf 434227)) (lf 129207314800843) (lf 9371954918370892693662)) (node (node (lf 6375612447) (lf 3277117) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 5704933395) (lf 127558718603460)) (node (node (lf 99517145063587) (lf 3539301) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044462) (lf 119311441764505) (lf 7181459499))) (node (node (node (lf 46730922074131) (lf 210015244501054) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 126455917625396) (lf 3288703019) (lf 3288703019)) (lf 1035945575865450695) (lf 139103322218701)) (node (node (lf 7969822190145161576584) (lf 3490073) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 128658162139236) (lf 33538661834773) (lf 33538661834773)) (lf 761933) (lf 141302345490641)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 8043744303020015894674) (lf 13208337187768711561254)) (node (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 136903761928345) (lf 8389484589)))) (node (node (node (node (lf 145138219417609) (lf 140203773452495) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920940888539839889416) (lf 3539325) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 55531042021443) (lf 122610379350171)) (node (node (lf 810733705035423890) (lf 3162371) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 119310502125705) (lf 69825364451415)) (node (node (lf 981886983952629915) (lf 3522857) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 14027448519) (lf 6913024067)) (node (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 972894631594852500) (lf 57731273498665))) (node (node (node (lf 647215) (lf 25233924200) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 954875284611965122) (lf 68725987057755)) (node (node (lf 118208171532435) (lf 3211529) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 140202833862815)) (node (node (lf 14832345243) (lf 3522869) (lf 14832345243) (lf 14832345243)) (lf 136351858360472) (lf 123709085573325) (lf 7047258211)) (node (node (lf 8338730055520019054755) (lf 3375457) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341871) (lf 122609976631495) (lf 128108474212521))) (node (node (node (lf 10134659219) (lf 8389369917) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 128654135607336) (lf 129204227498147) (lf 129204227498147)) (lf 118210990497987) (lf 123709890978005)) (node (node (lf 119307280507017) (lf 3178773) (lf 119307280507017) (lf 119307280507017)) (node (lf 483379) (lf 1785946) (lf 483379) (lf 483379)) (lf 1053962173398221003) (lf 53332689952801)) (node (node (lf 4228112407) (lf 3440961) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 6107586627) (lf 125909249589412)) (node (node (lf 125906229436579) (lf 3457383) (lf 125906229436579) (lf 125906229436579)) (lf 4228358193) (lf 136903762043081) (lf 131407411962027))) (node (node (node (lf 46731190542357) (lf 141304358887615) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 138550545711156) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 9298167940976811344076)) (node (node (lf 50031738740763) (lf 3244315) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387141674136125460) (lf 139653278580836) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14027432133) (lf 141302345474257)) (node (node (lf 53328528793625) (lf 3162443) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 51132995510293) (lf 128108608643271)) (node (node (lf 6912532515) (lf 3539315) (lf 6912532515) (lf 6912532515)) (lf 6644392003) (lf 9150562459341049888920) (lf 1639378441197944876)))) (node (node (node (node (lf 11275534473) (lf 1076488969238724782) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402149) (lf 3441023) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 122610245066955)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 128107668906181) (lf 69825364418639)) (node (node (lf 1946378261) (lf 3260715) (lf 1946378261) (lf 1946378261)) (lf 170428463464486) (lf 14966972619) (lf 106993846205060452603936802)) (node (node (lf 6644097059) (lf 3490135) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 52232641470487) (lf 66527500738633))) (node (node (node (lf 1695919) (lf 25233924200) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026937276964864197) (lf 51133398294557)) (node (node (lf 117658348609682) (lf 3195149) (lf 117658348609682) (lf 117658348609682)) (node (lf 3288719401) (lf 123159664394326) (lf 3288719401) (lf 3288719401)) (lf 113813212455107) (lf 140202699612367)) (node (node (lf 12684861589) (lf 3473719) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 114912791199944) (lf 7047258181)) (node (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 999917878962176198) (lf 1049465172316979368))) (node (node (node (lf 10403111059) (lf 17181941948) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 139649252048936) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 121510733455565)) (node (node (lf 101715094446217) (lf 3326229) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 125359358771296) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 12986944728738600452128)) (node (node (lf 10805829783) (lf 3457347) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 14698586323) (lf 61029942616103)) (node (node (lf 125906229502117) (lf 3309933) (lf 125906229502117) (lf 125906229502117)) (lf 175926021685296) (lf 136904298930389) (lf 130857656139946))) (node (node (node (lf 10182981046451145187346) (lf 140754603065534) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 368677) (lf 117660227125306) (lf 368677) (lf 368677)) (lf 12101532530700077023300) (lf 9298167940976408625308)) (node (node (lf 10404369013426501156891) (lf 3277089) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973740197) (lf 138553901154406) (lf 101716973740197) (lf 101716973740197)) (lf 1695823) (lf 9445746397716005191888)) (node (node (lf 6509830173) (lf 3178833) (lf 6509830173) (lf 6509830173)) (lf 4094074925) (lf 12544200348022960848916) (lf 128108608413863)) (node (node (lf 127004935774371) (lf 3424633) (lf 127004935774371) (lf 127004935774371)) (lf 14161584323) (lf 52233044189267) (lf 61030076833839))))) (node (node (node (node (node (lf 141841429446674) (lf 13503516619794991923246) (lf 141841429446674) (lf 141841429446674)) (node (lf 126455515512999) (lf 3187075) (lf 126455515512999) (lf 126455515512999)) (lf 14161633475) (lf 12765570287955625001034)) (node (node (lf 99516339626131) (lf 141304359002337) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 53332690034719)) (node (node (lf 120409073885339) (lf 3162407) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 139653681234026) (lf 103916265447589) (lf 103916265447589)) (lf 5302214727) (lf 9445746396616225063072)) (node (node (lf 123705863938201) (lf 3162451) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 121510599237829) (lf 1071984270166999206))) (node (node (node (lf 147339658756124) (lf 679987) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168319113) (lf 98966247473176) (lf 101716168319113) (lf 101716168319113)) (lf 117111747289283) (lf 999920078253867162)) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 123710025195727)) (node (node (lf 6241394717) (lf 3260721) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 8781650092566125297862) (lf 15772475619)) (node (node (lf 12013838499) (lf 3490139) (lf 12013838499) (lf 12013838499)) (lf 516155) (lf 1540278906820018198) (lf 128108608659657))) (node (node (node (lf 3422724115) (lf 140754200363224) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 56630151028807) (lf 53332555767837)) (node (node (lf 1261025489527685128) (lf 3162383) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11879694504) (lf 136353804124246) (lf 11879694504) (lf 11879694504)) (lf 129207314784459) (lf 8265145767599913156766)) (node (node (lf 2214846491) (lf 3440955) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 5839167571) (lf 128108474425509)) (node (node (lf 10773132750418941878306) (lf 3424613) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866543) (lf 123709622509781) (lf 7449960523))) (node (node (node (lf 7748434236364146507923) (lf 69826438225983) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 119858847760436) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 963883583378350274) (lf 123709890928845)) (node (node (lf 7969714099905612644488) (lf 3375385) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824083) (lf 138553498501216) (lf 12550824083) (lf 12550824083)) (lf 663629) (lf 123710025179345)) (node (node (lf 14966579355) (lf 3342661) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 14430134419) (lf 61029808136231)) (node (node (lf 1026919682631073957) (lf 3342703) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1597507) (lf 136904298930377) (lf 7181475917)))) (node (node (node (node (lf 13020446866) (lf 131407411994799) (lf 13020446866) (lf 13020446866)) (node (lf 57727112241189) (lf 3416479) (lf 57727112241189) (lf 57727112241189)) (lf 46734143692867) (lf 12765570287405265141786)) (node (node (lf 117108525703317) (lf 141304291885280) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 69825498701903)) (node (node (lf 120409073868947) (lf 3408169) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 138555109113976) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731143) (lf 6778806339)) (node (node (lf 123156108116120) (lf 3473749) (lf 123156108116120) (lf 123156108116120)) (lf 103916399665309) (lf 990910679573217476) (lf 1908841))) (node (node (node (lf 13691617436) (lf 1728691) (lf 13691617436) (lf 13691617436)) (node (lf 128105521225897) (lf 117657945423896) (lf 128105521225897) (lf 128105521225897)) (lf 125907840344261) (lf 1810525)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 140202833862871)) (node (node (lf 10805813403) (lf 3424565) (lf 10805813403) (lf 10805813403)) (lf 101716906541208) (lf 53331750395977) (lf 15772442787)) (node (node (lf 15235080355) (lf 3162463) (lf 15235080355) (lf 15235080355)) (lf 516143) (lf 119311441748167) (lf 128108608430249))) (node (node (node (lf 5570224147) (lf 1153058409375531192) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 123156577386536) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 68725718556701)) (node (node (lf 119307280507029) (lf 3293455) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (lf 129207314768067) (lf 1843297)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 6107619411) (lf 127558718603428)) (node (node (lf 125905424130211) (lf 3359079) (lf 125905424130211) (lf 125905424130211)) (lf 139650796044446) (lf 123709622509769) (lf 61030076801067))) (node (node (node (lf 46731190509587) (lf 1720444884026638398) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 128654940913716) (lf 3020251173) (lf 3020251173)) (lf 1035945575865442498) (lf 139103322218653)) (node (node (lf 7969822190145161560200) (lf 3522841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 1867876) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 141302345490593)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 1744981) (lf 13208364209916567142438)) (node (node (lf 3154452519) (lf 3424627) (lf 3154452519) (lf 3154452519)) (lf 6644342851) (lf 9150593986187843240136) (lf 8389435469)))) (node (node (node (node (lf 145140366901257) (lf 140203773452463) (lf 145140366901257) (lf 145140366901257)) (node (lf 10920940892388331929608) (lf 3359103) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 46734412161093) (lf 121510733439179)) (node (node (lf 954848893111279762) (lf 3187075) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (lf 128106595147913) (lf 52232909938719)) (node (node (lf 981886983818403986) (lf 3162411) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 14966989007) (lf 6913024035)) (node (node (lf 6644080675) (lf 3408215) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 990909030104334484) (lf 66527500755017))) (node (node (node (lf 148439304618014) (lf 25233924200) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 126454038577176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026932878649893058) (lf 53332555816989)) (node (node (lf 86871620378770) (lf 3227913) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 122610245099727)) (node (node (lf 10805813397) (lf 3359031) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 123709085573321) (lf 6778806341)) (node (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 122609976631447) (lf 136904835670185))) (node (node (node (lf 10403094675) (lf 208915598639164) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 1376296) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520195) (lf 123709890977997)) (node (node (lf 119309428007063) (lf 3195157) (lf 119309428007063) (lf 119309428007063)) (node (lf 417827) (lf 136354072559706) (lf 417827) (lf 417827)) (lf 1053962173263995074) (lf 53332555735073)) (node (node (lf 6375596055) (lf 3522881) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 6107586579) (lf 127558718357668)) (node (node (lf 99517413531813) (lf 3506535) (lf 99517413531813) (lf 99517413531813)) (lf 4228358177) (lf 119311441666201) (lf 131407411765419))) (node (node (node (lf 46732801155093) (lf 141304358756543) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 139650057355316) (lf 4094042157) (lf 4094042157)) (lf 44535120453641) (lf 8265136760400524181660)) (node (node (lf 50031738707987) (lf 3277083) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387137825643986964) (lf 128658296356966) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14832771277) (lf 141302345474209)) (node (node (lf 6509830175) (lf 3195211) (lf 6509830175) (lf 6509830175)) (lf 68723570860085) (lf 1531274456545771588) (lf 128108608643239)) (node (node (lf 6912598055) (lf 3252619) (lf 6912598055) (lf 6912598055)) (lf 97322144410151951708749891) (lf 9150593986187843141784) (lf 1957999)))) (node (node (node (node (lf 13423018121) (lf 1144045712696787118) (lf 13423018121) (lf 13423018121)) (node (lf 101716168335497) (lf 3473791) (lf 101716168335497) (lf 101716168335497)) (lf 11953868503918762827842) (lf 122610245066907)) (node (node (lf 1677910035) (lf 3260675) (lf 1677910035) (lf 1677910035)) (node (lf 4228243495) (lf 1638472) (lf 4228243495) (lf 4228243495)) (lf 119310502109321) (lf 69825364418591)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (lf 170428463464470) (lf 16040714443) (lf 15504023779)) (node (node (lf 6644129827) (lf 3539287) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 47834326425623) (lf 66527500738601))) (node (node (node (lf 13825851550) (lf 141303956185305) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 68725718605901)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 125358687682646) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 140202699612319)) (node (node (lf 14832345237) (lf 3506487) (lf 14832345237) (lf 14832345237)) (lf 94902964506261946789871642) (lf 123159329751244) (lf 7047258149)) (node (node (lf 29140078370853) (lf 3260771) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 999917878962176150) (lf 1117020816129196200))) (node (node (node (lf 12013723795) (lf 140754468700348) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 118211393151171) (lf 139103053766869)) (node (node (lf 119307280490633) (lf 3162391) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (lf 5167996997) (lf 1585320401457250336)) (node (node (lf 12819112095) (lf 3490115) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 14295916739) (lf 57731273252903)) (node (node (lf 810742502202319010) (lf 3342701) (lf 810742502202319010) (lf 810742502202319010)) (lf 175926021685280) (lf 123709622493337) (lf 130857655943338))) (node (node (node (lf 10182981059645553156114) (lf 140754602934462) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 499757) (lf 119859250413626) (lf 499757) (lf 499757)) (lf 12101424440460528091144) (lf 1826911)) (node (node (lf 102815008792731) (lf 3391779) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 139653412798566) (lf 101716973740181) (lf 101716973740181)) (lf 5436465227) (lf 8302034753247350751392)) (node (node (lf 6509830169) (lf 3211601) (lf 6509830169) (lf 6509830169)) (lf 4094074909) (lf 1531274456545656852) (lf 131407143526599)) (node (node (lf 127005338443943) (lf 3449251) (lf 127005338443943) (lf 127005338443943)) (lf 15235326147) (lf 52233044189211) (lf 69826438324303))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x281c4ba439f87f613c421d439d873e00a41ce4d338aba189a698ca0b1a5f22c450b8b389a5b017c05b4d2b89ea1d32694c2010f11349e5cd84d09a4b13e421a4d2395ba174455f4d219a422a5c2e88a929a4317542f38abc9a3f13e421d4d179a2e2bba68ec71f0ea5346e00980c89a332b2c2e58ab89a2f2a7c3d08a569a2b345454d87a114a534563c98795148d2d463328b509a27116c3c24cd390561652496ccd31259307e2e68c1e976707cc5d94d11874e0f7a687c67f199934360e78d0b8e4a1d3a453c8a7136e1b6a684c82b0e9d341e4fd88369a0b2874681cc5f106925c64f489709a031c7c3a64cff8e1233f60f4878c99f71a0436d4cf9887e1e3267bc42b0e9933d60ea874e99e719a4218859899e307a418e4cef877a3212676c29707c533ae5f589fa915b264441b88ad140533a6145802e99cf10fc0f4878a99cb0ecc4354ce38e1207a43c34ce18656212a66fc32b10913376393878499b72f845054cd986d2217266bc8a7125a2ea266ac8b1142e3212669ca0f121d33463458ccc999f0e045ea4ccd876621b2665c68b190a33265de85a2933327fc4cc4cc796be168a662ca191329252e504894a99870e5c42e4cc188921da265fc7210fb932f6390883090c319644304cbb8116043c0334cb9872232de32f8862996b1c843a74cb386e20d0a658c5450b8931be2818c6e935f281c4d748d19366229601b88a511a132be1bb8342995b153c655c6810c1132a641687dc994f043c3164c6b8ac631aa652c98b141e26da651c8270af532861fc8468993f200c4344c9d8722218a64dc10f06cd24564578914922327fc4884c9997c2270a64bcb2b10ad32562ca830b0ead324e50b88b113861d0a648cbf51741323e01784330ea92cae595892e991b2cac4c64c8b893e1d5a644c70b0ed1321e385876c990b1a2c4364c838d82320640a887a98ff11743c24c7d97c226d263dcc6d11d131e6159803e915322a44dc4b5596aa285a63bc6350db531d64a983de98e731b44a94c718d1e1b7c637c50510d131b6507892c98d71a942df49c5941e2712476c9bd11d931a622e85c298cf1fe43b84c65885a163a631c93718c328644a84c5f915227f2478ca0711e131764fe89ff12a9316e3db8be898b321b4288886a98af0da442f4c5585be0d82464c03701f62324479ca0911e5314e625892a98a3133c3154c4f90722f8e5f1886c989b168c2878868989722c450b886c98930c1c3a74c4787220d82622c30d0ea9310e0ed87b50e9d3106219802e987f151c2bd4c3d86e2215a489c931042a22ae4558912987719a461cc88710b530de414892b143227aa61ac6b7099a18b2619c4270b1d30c649588b1142e21a2617cc2b107130b641d8c2b90ae30a64fd8c27941e2832612cbe11255308e2e5884c9843172c4254c1f8ab6170260ec5d5108d306e59f892a9833229c4e84c178d0a21b260ac67f0b7d304e2ad85c718231abc2df4c0f8e461d525d9cbb30429303635d85c498170e4442e4c0983b61d3a602c55d1809301e60082f2980b19543134935915e24d25ffcbff1315300e17b8c01925a2ffe4538bfd93f620e25fdc83b13f6283c49682f697f315ec5fbc8ad13212fd62bd89c9939227a44c74bf385ee2fc64c88bef937a24ca5f6c96d17d7283c4c54be9865221325f3cb6712612f96218875697c727e45f0ca19142d2f7e41e8bdd8ed22f6e5d289f897b31d0c5becb7d10752f5e35c85c497ab18d442b4bd3888e1da25e8c86b179f285c5e6c8b1179727e441c490b93ee242a5e4c341128722c44a14bc788ba2ed25d9cbb312252f163d2884692e722b44b94bc38bc2211a5e0c66910b52efe22785a30a221da25dec99913fe28725ddc45d0f112ee638988288d27153c349844f0b452ede38f8b1a976b156c2e485c0976722ac500883a976322c45d7c9f910752eb641d8b7b96f624b25d5c8f7123b278c48e4ba9859e0ddc1794ba7859a07cc17b876d12562e9650c89ce974713e40174ba188361d0a5cfc8890bd6212a5cec54910512e6e279885a9733156c2e585be972f0b3450b8a1d116222a4495895112760bd41ef80c1063d2e562918b8a9727205c5c8c523007d2e3e12f87e2971b07f43d6878897170adc01f4b8983d206d25c3c25906cd2e161a7885e970720bc1a986269703093c1b14b7f8e4a20c25bec9c516f7283c4fd4b79815602a45984b77946601dc5344b75863a1dac5b9c93d13ab27a44ea4b7180d215e25b7c05f10612db61e486c311052dae1b0816d0c4d2da6087862696cf22ac4e44b65814e0c7a5b1c41b0aed2d860f9831c96bf2d544ca4b5d914e24b417a4b5b8e4e20c25acc8a7131615e25abc0710af12d56458898896a71d543a687b303bd2d1600381c516892d46331802e969f221443f48bd9192226e013889b11792d3644a800696971cb426787e0969301e45a3c007168b009c44a8a0711752d0e18e8b4193f22cfe50c893692fb231c503897c967b0e4c4314b3b899a1af43124b39877a21aa59bc45d0b792cd620d8a9688a7114c599c4c908152cc60fa81f7165f001c01b889914122322596c8c9006d2cae4548a10965327ac50c89f8964f0ffc1fd87da964b07f43c44b23836e1d52590c42b0ea92c7e0458594963b07341894b1b88621d3258cc0910b292c5e5848aef0f222be258ac131005d) (ReplayFast.packedGroup 6 0x1fe4434497d92fa00da77cc25706c53bde3428dfc9deb097c1af4ef385be0d7a778c40d0e853bbe212874c9ccb0b9c7324eed88aa16f2775c6b911053b8677087689dd31ecc4244ee78f6e3772772c4cb08153b8e2a78aa89dc3208c2d34edf885e1d3276ec7270fb937ae0328dea92d3281c4b44edb85aa0ef41a14c618c5e197c36d868114cd0f3e0b4816d17310f361e78039079926560bf8d9107be31844ca4ed98f2e112441a8dab0b513a2e50889b90c963a2c42b4ed7878a1a7c4364e818ede274e74089d29dab2dec1794ed38ce619c40174ed18cda19bc01742278452089c2574ecf8d121b7c28085a29d9b00ac016839a97b720dc5ed876c9d970c4c187813d012d3b261b88a869d8f0b54762c3a706393b0e4f688289d8311cc36c4b758e262dd2752c1cf0e9d2e760f98ea50ed126464c88b9d137a27ca75fca7b14f229fc75ec54916c53aee0e1841b13913ae6144839a9d6f156c2e585929d6b05a42e24eb380163ac60068e58880f189c314840709a53586385870d15ed262e6b0898b1b21231e50388c69d5f0fec2694ead9052262c2d14eab912621ea754c2cf05e527262bb89c90e853a9e72f85a29d4b2dcc18e4ea382fe0f7a750c88510f537860bf8de10db53a7e18587529d3b265c6aa4e9b8c2e20c274cc25f0fc13a5e6468576931b27fc4c64e95899e1f6a73ec80b10f5271e4ff89c691d727fc4754a1f9cfa287a749c7d90c593a461668e871a713a3e413857892df27fc4b74e278b92389a746c7f719c938861d28e209d17049436d4e898e261fe46ec4e87942224ec18f494192b225025eecbdd1af53a163fb8e8387662f42740c9ff143a21aa73fc7210e992f763858bdc9cfb27543b44e7b887e02742e24e79801601746c34e7783b61d5273ac7d906cd39ce03181109ce3002c23180b70b8939be2b188309cdb0e0417a4e6b883615fa734c83513fb27f44ff8e67943a3392732c05d06c1398e2248e618b461da472fc9d513353976682886c9cb7101472cc2e91061395e6d0885c9cab373c4344e5383fa1e1a506ca0f141a34e2615c369185539461d98d509c9f0b7c65e4e4d8f4a1e1a725cc29187936fe6df883c9c93069c3aa4e4785be20c2722c2e31061390e4ff89fd107139062ad85bc9c7f1c7c0ed87a90ea52fbe4c88bef05e938f63ce841b115b22b42bb4e3b814e36441d98dbb063d15b6004800d0ad938e659f89889c6f1ea43a64e3586361dba719c825063938c618f8b790639232e4658036985330a441a4e2f82fe1b82716c54f0d02364263ecc7d0db538ae1de82d510da38a66e8831e915305fc45486da937726f44dd4e278ab62cda712c00b021e361a711c4d10fb5388604e831e9c3f20bc267862d06ba2d2a70ec74d0ef2102a70dc82d0fb538662a78d90992f325c1794e179422215a70ac7a51c271c7c3a74e1186ee215a707c55d106138360f983209acb1c2c6b24e0b999a38261c08dfe9c0f215c0e18e05942a24d41794e0390421f6a700c09101dd37fe66d88569bfb34144344dfb8db6215c6fccc27136d37de3898768971f1cbc5c74df5859a0bca6f6c0691bd937ce1d287f710f937c6045831487af0f5c36d4def8662024419a4ded881a16526f5cdb9106137a63ea83669bcf17646704de5876621ba6f1cba5131122a645488349bc3285c4da4ddf88ba1eac2ea84ac9bbb17544264ddb80ee0bda6ecc1f30ed5375e5aa8ccc916322c44f582cd105130660f988290ed630644f64dd5876633346e9c31d1ba3287449dc9ff1275373e50e8dcd93fe274a6e5c1c305e62f9c5d04dc994422fdc2bb4dc797fe15e26e2c7270fb5370e33f8dc1907236fe4fc8a179162285c6664dbd86d60d0a6ddc99d137a24fa6dcc00900161cc24c5c997141e27b2453c8a713152d7e2a384490836168c5af85769b6f05fc41c86db115322a44fe4db586d2215a663ccc71b1536ce053817f0b4a36c64ca88b1136a1b6a6d2c5471b4936be0bf86da9b5b151c2d28bcd979a26526d5ccc513f136a62a38d909b4f0b3417a4da580ee362c6d1c989014e22c44ca85a49b2f365c17a4da187220f2a6cfc6a90e0536762a385769b371a0436c4d9998360c7a6cbccc5125536562b581109b2710fc2544d91814e16925bec79d16fa2e826c7c36910c5363619488489b17151c2bc4d8982ea1b7a594c829165220ea6c3c4d30c593616398883092af288c1ef88af915e255a6c1c4d30c5536063fc87689aff1a2c4344d7d85aa0c7a6bdc791106935e6224876c9aef1e3c41a4d758ff21daa6b9c79f106935c618e820d07b935be2088441090135b62a888969ad7029c6b4c3a7063d34460bf8d109acf19fc36d4d6583e61db26b1c54b0a9a2d1a49bc30310c5239e49b8a1911cd358616a88289abf221442d4d5d8cbe216a6adc17900e6030a44cca09113135660be88bd917a00da6abc43f0b4d355605385a69aa709ec13a83e49aa30b3418f4d4f8ff233925d8c17707620f8a4e7cbb1139d353603982f4987f01dc61f4d4b86d60f7a6a4c2cf06d60bca6a3c7af0f0922ee45d80269a8b19fc3814d43801a134a6a0c381185d34fe61488389a7b151c5a6c0770af1225e44b8b4c9a7711242d14d398702215a69bc07705e930d62b18c34900f00dc40388cf1362279269ac243048e182430380f301ee12dc25a8b4692eb)) (q (ReplayFast.packedGroup 6 0x3fb239dc2cf1f8e1cec55c8aad154e2adc554854f1fce26744d0870f0e221c3442d862f0c12181c07a80f7113222744bc90010b46257c510886d10d20efc2858b2ca003141c27084b88e770b3c7e3873b15ba2bd455f8acf0c62153c7f38beb133a26842bb8d8b0c0e0fbc03884df2006168c80090078a0e4016210896112d2225c38b8450a007257c5108f92a003168c23986d9136a3fae5f08f929fd3238c465473b859e3f1c7f585491fd2293c52e86311fce2fac4d085770e763f927ffcf931ffb268450d4fe9838615247e38fe91fa22ba45738ff91fcd3fee5cd840b09f2216a7fcc2cf17d631b44d0870f0e223fd27fbc62f10b53fd616782f71d5201e4038836906e6227442f88bf0c5e3f827e8c5490c623fbc4cb89b70b461b6428081c30a923fd4387871112d626244c98959126a18243038ea901e603dc26e8fd092d71c44387870b0aee362c20d807112d53fd62a48ff3859e3fc6414893513dd3fbe63689ee9fdb141c4b5c451000e25aa7f4c1c30a922b2c7f48abc9fd73f1c56d8acd149a2aec2a381c31fd33f947f3ca1b1f253f961678beb18da268417b8ea90e1e1c4403c807106e6225c45d8fe38c863f8620e85769fbf1c2c4d04fdd94d23f6e533868114c93f665558aa90d022a9a7ebc70b0e1a3f4c3408fd595be202c5704fd39586202c5604fd186e62d1a7e7c3ad18a627ba7e6c8f316593f2e2a785a49f932f3c7c949ef86d627ba7e3cfc71f922b3434a8abc9f931a143458aba9f8f2ba4565868115b53f1616a831c9f8709443ef4fc195ca18d456b4fbf8d823ef6361803e9f77145c29084ac9f73003c20285c09f6f0e9c1b883dc9f6b0e9c1a14fb3814e16a27d8c16702253ebe15882b503693eb6100878c9f572a2c7c98b109f53097c3ee4fa78a3a1f6a7d2c5210a3a102a7d1c16b01753e867c98a289f3f145c2a04f9d8a4211ba6bac7131ae93e6e0b381109f332c1c3f28af49f2f2c047cac7e515dd3e4e1de886c9f230ef41a04f8f8d8a1494365803902d620843bc85c09f1b14944108f8b80721b327c4c72f0d930b8441846c58d9200ec3624f878abe1cb44184f858846129a7c1c16b01793e0639487849eff0b8441881a9061d3df6188831705c207827bdc7211d293de656e8635159d3dde00681b109a21f8a7bac72d1ed71cbc0074ec38b2a04fc2c74e7185c6158441849ff80120b8c4ff4e238f0e1e3424987c094331c2c0f9859f93421db42cf8320937b06944de4a0f8656344451d4a0983862ea2503c6130fb527fe04589f786260c4414581e093eb157426784c70c2610dc2c749f38bc227c63d5884c93df0b3c0e182f293d70e9c1ee49e98e42157421589e3899e102a4e0c5e1137f1ec442649bd8506077a4d8c2d5074e07cc18e89a798c60f724d1cb270e4210cc711494f8aca39c2152c2a51ed5009e4a78026800f253c00348b9929e22e246ec94f11b900de4d88036914326c445048cf93c6233a460c9e31181228e4f188a2913f278c44f498393c6260a493c9e3124d22764fb889c920727dc48148e393ee238a46cc9f711b122de4fb88b692ef28244bb49199412246246bca0911ad15665038558922f281c48b4907940e241a46fca0711bd256e4ff895a9343283c76148cd941e23320d0ca0f0341267650789a2928b283c4a248ff943223fa4acca191341014e4ac8052929325644a448ef92b223ba462c9bd1189261e4de89a692bf26f44ce43f793d20fda414c9f5105125764f9882892b727bc41448ff93d620a2469c9f110511c764e0871c919f26fc38e4559930e15621fbc95d07ed23364ad83f6918b257c1fb41a191fe0682029c8d300a500de46780369183233401b4027918a009a45fc8bf004d228e4608026800f228c00348a19142001a44fc89f000d227644e80069ee71e3c3cc8a5703b61e5c5f28a9e9b971e846e54e1d8e5238727b8c83915c937ae0318dea9cf315ac73c4e258ad638927a3c7211e8d319e3898c66909f0cb44274f0b865a3c2a623c2df188d34a63958d28971b1cac5c64f6f8f623772788c2831e213abe2788eae9edb1ecc4264d5786460c7c0f488271aae1e2a44ac70b0e2a1c5c00381c9112a281c4804f6b85020b127b4c1410cfa3d9e01683a29ecb13343124f63899a1f827b0c6b70c493d7e232878c977320347ae49ed941e27b45dc4f5d899a1f6a7adc4cd0e4e20343ed4f59899a149a7abc5630b793d561fc87889ea7173c2de4f51878621aa7a7c01b01dd3d36179892f93fe24ba7a5c69515513d260ec874e93b7283c4ed4f478fb63d16278874c9e87059c1b04f418a9e2a9a79fc25706bd231e46380369e7b11247704f3b8d5e21fa6fbc4491bed3ce627887549e6f192c79ac38910ad3cce15182a106393cc61e28f2f8d2221b2796c12b05e93cae28d87da9187009c4d888c29e531a542a785a29e4f18d45544f25859a029c1908dbb0b513c8e20087da913322640034f218cfe171278fcca906bd25964fb89649e3b0a54149831c9e3709741af4f1980d20bd278bc8271b21258e50489629e2b1edc424484f8f6e17b44274f1380ae04c404c4f11834a0792787c1ad03560d7a786c4890e993c2e00d85ed01d93c260538a2c9e0f2ef46c84f0585060d7a781c78903d20c82780c36305ca098a77fc1f50e2e1daa3a8c1cf0ea13bf629c86fe9df7) (q (ReplayFast.packedGroup 6 0x3f1c19c8a5114d62bd46b8c2cf067b3e4c50e8a23125e24ec45783ad06d635c475443398d8a0cdc19c833c9ff30f041df88bc99ab30044f74c6190720eb466a89f886733f1c19c8acb14963f3c532433986722b6c5268fcf14cd25ae03e889f11b50ce64b5854f067229dc53a8c61077a32147f8ca1d05aa256a630c54f0e1e1c441d68c85143628844ce89bb10b618bc6308ed30c0e1b64304817d04d613747f7c0f7168d0ce62a782cf067229747ff82cf0ade1c3c38883ad06d6321450e8a1b144624bc4a288af06863a8c7e8c0f301ee225c46a807d05e90ce6167854f06723f447f88b13190a28747f7895a9fe30b3c2a78ff10a9e1c24386885b1fde21b45838ed313de24ac42e8959050a181c7fac4b10fc13fbe38687110e1e153c50e8a1b133226748004fd18c5e216c7e78b1286730b3c2a7856f1fa223fc4ae892b12be261c2d28fef0386153c30483391d513fbe0e182cf0a9e18dc3198d9101523aa417b807d06e63f9646c88be9fa33f441de8b129fa33fbc388870f0a9e265c4db85a30b4a05547fb86d90a0227bc1d4892b165a256444c804b0c113afe3d5884692d72ba45278fcf14d10cf619e83a512d63f445408a7b148a2a0c52f8a7f14fa2a3431885490d023afc545879f107222b44fd89f9083610545f58cc50af201e40388fdd933a182480886069d7f3a847e98a7b14fe152475f8fd7859a268275fcea11fa629fc5408a7d0d0229ec2a48631132e26dc2d185a50db21b6c166850114f629fc2a48a810c6223fc4ae8989130e3afc2bb860908e2107439d88f71307260c2984fd38e161c34542880b150d3f467e88fd91faa3f4c7ee8fd7159a2aec2a390249faf152480f8681158e408c5254fd595ba2afc3408ace9fa73f7416783a51fa62b245258abb157a3a840e185490c623f5c7f288ff1272262480b4fd3859e0e942a38fd30d02293456c81c31fe93f4e16783a515ce293c7fc8ea1038624e47ea88ff131224ac7fb8577082a401a7e8cfd31fa22ab45788add14d62afc5679027859e151c318883913f627e45018beb1342331480dc9bb0b46402e80286d89fa33f445548aa714c62ad42a782cf107227ec4d0900910f53f467e88ac714962aec5328abd0386152480d4fd18a8e407c7e88a4314e6299c3cf883513f627e45018beb198a26ec2d1900b0b493f462a38fd1204b293456b90238386406e41c8fe513f53f4616785471fa2296480d902191fe2f2a80dcfd1203621ea80fcae514d20b3c41c89fb13423f5443d4fd39fa62bba80cc421000e259a802c3f30a0215e42bb807108e6138c8024fd39fa629245548aa714c62adc2a782cf1d423fc4804c70b0e1a2abc4058ab09fa70e948048ac914962aec5328abd1d42070c2a482cf0c623f9449c9017131223fc385870d1fa5405e2bc857700ee106c5178a930bda211c3d58b61158140261d28547201229345338ad903860b3c7facea1202e23fc414898912563fdc2bb84151fea07ac4a0831ca02f1c2c3868ad110162b4a804c547074a405c80c8a751d421fdc80f9009203b0b544d050098c62151c4cb89b713a2168c2d286d90db6140480e898917ee2564304860701e603dc1f884dd2012257280fc70b0e1a29b44058a6ea03b15e42bb80430182048c20d8415144e01ec53085ed11aa211c4b488970f1e3bfc22850198c62151c1678fd114b63a8480d89a112ba3ab449c89b717ee1b642809018a0371c2c3868a531016295280cc5470af215dc03b841b082a289452385ed108e1eac7188a52a02f151c1d28ae7149e29a475081c3059e3fe449c89970b463f544ae882917ee261c49a8ff70c0e0fc4803c31d03d63fd27eac70b0e1a3f524b5c96b200d402e4ce86310af2181c8058576a02b0b3c4d0500d90722b5a803cfc7150229ec5478a8314be29fc53e863110da40342a48a1d17d626744cc8ebf1b3a362c304860708e2105403c8071202125ae7e3896b15722ab45548aa714c62adc436854f059e287450d899912b6267438787110e1a216c31790018c12181c07b889d12f240042d1496b9f8e25ac55f8acb14962aec5328abd10da070c2a4900692d7151c4b58adb159a2b3c5268a6710da070c803cfe5143525ae2a3896b15ba29ac57a8631059e21b450e8a1b144226344cc895b133a26ec2bb8d8b0b460fcc30386d909be11cc038900692d7151c4b58a7714d221b43188a1d143628844c68999133a26ec2bb8d8b0b461694303900b8db6106c20e84150246010c805496b92d621b45748fd114b925ae1678547143a286c4c6899912b626742d18ff90c62181c283896a9ff32b9c52781c31ff10cf643f8fc7067a2a0453d8a8f1506297c53f8a7d0c6215248068beb133a3afc2bb8d8b0c12181c238841500f201c4808895f198a28844da886d10d21b6c0a5850b0546404e7e680f8a023168c2d28fed029e268407c82d1201f227447a500d94f62a0453f85490c62265c4db8a1b0b46169436c86db10da21a4280814905462294460898511ee1cec30489a5131a3afc2bb8471083a14c239dc1490096046c07c433d9f8e1cec53b8a6314d229ac5338a650c6215247f38beb133a15dc30486070836107420a80f501e603dc80585a312be28844368869077e0cf42858b2d13421c4444c500b8a0e3fb44d0900985b622744bc88bf0fd212e27f6c70b0e22) (ReplayFast.packedGroup 6 0x9dc8358cd4a0db191c321889a9a4f0b3c693457385ee208c2b98742a0d73c74834d0551f25419e60d89ee97e701dc5f98b4ca0cb06943aa50638f4a3472830c54b0a9a225a7e7c643205d33565268a490c62152434282cf0b360eb41b5886d143a286c511893b12b625144ce88af06860d043038ea301ee03d40cf83f511322384239c0ad063d084613b84730422293c5668add14d23f3c66a8ae49f9f0b3c5278ae920b6418457083ad13de0dac7e7892b12862f841a1834110d6181412087f711fe1c243ee50618f1e172c1678a4f03862ba42ad870d1bda24e450d8f93077a0c7c82fc67f013a2e62108c21114e1366682889a10ab3155c44e4211961a11cc13b82cf0ab2366466a8acf0d0a0eb41b5886d143a288c4978c5f115e0bcc10888369fcf1fd401389de9b33366456786851ae13c7650e8a23125e24ec45783ad06d60f74754820d1f8936667e782cf0cfe1a1456b8b99013a0eb46cc89ee8ab315641678b0d08e615bc5288a4d0d0a0eb41b5886d143a286c511892f12762514457834306823a8c07980f706d60b3c1ee8ea905ea09d478e81bd00fa092448e88da8ab3295c586847304ee41542ac8fe70f1e416c7e78af0a0b7172c4234fe79fce2bbc0e1870d059e271463689a10e860fb417b804903861c343f487e718da0b3c7548375117e2274123903b83d606822acc2cf0ade166c81d8685159e1c340e1879f106e27ec4e28c6d13421d0c17982f700921f9c3f483ed06ea156445d503ba0b617247f5878f0f3e1e645758e27178e40ec0b587290e561b2c0078fbb0162007282ec1c31bd9416e7f5879f0f462a6282cc09d1ad137b64e28c6d0e8637b417b447395c611cc82bcb0d20ab1a1456a4d2f9a5e27e2829c7f91671414638c904f8aaa2682826c1f103da2cba239c4731619411e1b582f4a03717342c74fc9836e3522239c4731f922c2a7f5cfeb106d3f267e4901b1f262874511892f1b9a317c457883914b20eb41b59045208d412e319902ea08f0dac1d68a5912ea2c0c1ee8ea9041a35d2817c52f0db1406e80d83ad10da2874511892f18be22bc823871f06d640ba823c36b14a63f44822cd49042308441ee503b9c4e2f1c63f852502d61b2a813c40d0e99406e3c783ad201721b4800ca1d18be3ffe41a8b089fa320dc57d43398672164a693c37312d306fc179496192d22582239c2770b96211c3d2847315b22b9c52d8b1315fa1a147e8447388e62c34630cad518af1a14571497592ea13fe769885a88e729c458682cf0b96211c3d28f93143a286c510892f133a26ec239862f1da609ac4ba8c5709fe2b5262bca4f1fa22b7a27fc2cf1b9a24ec3c785cb0ab61b6463084ff1046155c2aa8b010ff235d43b4843f0b82027418f850107820efc596889903da295a4bac72110ba0a2c14287550fba1f84215851f1a4d13fe4ad86070c12408c38a84dd09fe03cc25c8975117511ce75b833980d2315c17a42779f8e0ce4399827708e62adc56c8ae714ea2b245898631059e3e4c7b8c547143a28844c689992036256a239c7331f8e11cc7b88b1115d22b2c55c8adb204e29da7b8c4731f8e40042398fc71ee23f267e48a729ee33f1c2398fff20163fac7b8500b859e1ccc7c9854f143a28844c6899918be256c4dd85a310722ad4318900aa007216c42e8b9b208511ce2398b0c91bb251c4d28d35068111ce56287331f8e40ec822900314de298c5348a670a8e18c47c98a1d143628844c68999133a26ec2bc85770b46169430386090db21b6c02183e9096a03cc23980c1084201ec46e8966a0070b3c8228fc7208e153c8018ae120462b7c38f8f93143a24ec4cc85a3087e1e240f49049877a3f12823cd711499400e16790451f8e153c80190231fa22952822c72110b621743a684f92087050433b50039f8e400a81ad0350405239644f88e4a06b1c7c81f5003a006153c39985a3087e40d438f8fab0f120ad4820c203207f068c3a75035859e2abc31890351f2540ee81d8ad4a07b2ef4434503b8a9e1ec46309003206e168a81cc0770c6215e281bc449153d40d650e8a21131a256c4dd900a98c31e9457c4277867209dc6305033990a3a8c818c8af14453f467c983bd03e63f4213bc277161940be754833d836e1d3a13bcfc7067a290c5348a6704ee29927e8cdd11f8909de2a783ad190a28745108a23133226ec45785a30b4a3f4413b502d83e63f1213bc8470bca17845138a6102fe029422286db07c60f7c31b863304ee0af445e4fd18f4a1ec4536844914c10cf657182cf1f8e3f4419e8a4a9fa30b3c2b78fd1075a0dac6428a1d1436288c4978945115e40ae17a83431d460f7c08d8045028e40a607d807d11b223d2812c3bd063d3f46167856f0a9e0eb41b58c85143a286c511892f1332256c4a288af0b460d041a18ea307e6067c7e850238e261fe44d08a1b10d1407e46a807ca02f148c233500d88621ec43a64fab8e3e1e943c24c619f5629dc5348a7318c229927d5cb0d1f8e3eac800cfc9158d3eae7e38fab1f9229627d5cfc720023e4c50e8c5f1ee2403451188af1f56251463682cf0ade0eb41b58ea305ea0d0c1a08ea907ba03cc07b8195037e0af403e88d5122e225c38c8248a0231e9c3a650078abe10ac2055001859e3eac4d0854f1fff3f2456b4feb9fd627e27d5c33713f6286c41c8faa8673)))) (q (q (ReplayFast.packedGroup 6 0x309c4a28ea905ea38441a1834104de06540228649117e230c4518903123e23dc0e480fb0fca00c412450ada10a0b3c1bb86910d1e42b45088a0b125e250c5f082f506860d044358045119142b63458a4b0d1e1a4433f9085059e0ddc708862f0c921b44856883914b2172c75b905b0b1e3904034878f081a10fc24582f5148e24c44b8847ca15b0b3c4fd89f918da25145f08ea9068221ac13e90aca20b42148825101a20242161678377210944162fd82cf06ee441c5088a0b125e250c5f082f5068621b4022869101f623d446c910500f9441e2fd9101859e0ddc7088649179244044368a1d14362884475892f128a26ec17a83431136228c02290e912fe236c019814f028e01f436f80c7002614c283ec2cf06ee41f4842cf371422282c4978943210941f62fd82cf06ee41f44368a1d143624bc49d8c27128a0c7c7088343029e1924874507d8bf60b3c3459101220a2a9c613907d145944163478691059e0ddc8808a11141624bc4a18be105ea0d0c1a0886b220701ac46451018d1e1a4416783771c2219245e4889b11862cb44ee910110d6287450d892f128a43a41a15101859e0ddc400829d06821fcc4a3892f14112f261678bc8a1ff3f9403e50fd942626ec36d502f8c9240ba87dc0430aa6169287cc0691d6d43de2e585e5145d43d63e68248a1e710c42c750f19d52349c877c1b9168d43b62a9804b0b4943ae215858ea1d30b3c69382f511460114873c8f701f543966008d26a1b72c3401a83bd21b62b8a871c8f11175438616783771182231c47b90e11c22193432788bb1793349c1398bc9125543861678a11141624bc4a190d90685437e3ee8ae0a1bb1f3c12450db8c8a38445058be110da1a3c348886b06ee0b3c4a18341053a0d0c508892f131a17ec5ab88c1165a23dc07d807905f215e40ca90c0a1b30b3c84482f500e203ea5abc54d16ad435e4ea88d2a1ab212c3d885f0989b1a7462650d38a1e168a868c69d1992327a867c2cf06ee27ec4fc8c2718da25147088d271d52422417a84ed037201c42b888bb117e227447f88f1122e1c6407d8249068d429e34790a68827231c2098b2c806b00d453850cd80ea03226bec09d1af9104e45d84131131432e388870f11314326345908a806b00d457150c78ff22b82862c36b075a0b3c495893318da250c5f08bf712a60d0c1a0886b10da0f7c1ee8153053a144408d82bf118e2cb445288f9117623cc4d9818101f61a8403b85531b1613a42bd4035806a2c2a861d06d169a43062a5854d113142be49988ed17ee24c44b88b6700ee004c20d90af1a361b5c24250bf918e2cb4465889d117641b420950bd8356098285dc92b18da2f846428ac920fb158c60ac5d9042324e450d831f10da027460a4035a0fa00d410850b9916e07b400b8214806b00d4586509986d64262471c5ed11c542de2a38acaa16b2fbc6c550b38bae11742e050b181e2189a857c41b0f4215dc4118ba0a15b0a7445e50a9907227ec5f590a8a1570fbc4d050a9918e232c59688bb20da104c44e8f1d8a9a01c46e344138a96104c2bb437398be251a01ac5fb006a0dcc85486910d1e1a2c1d68f1d10d60b3c1b59099059e42ac4958b3f12860c7c7f4804b068542ae167908905ea01c47f490ab12713fa618f8f331fd202b2855c945068623241a050a98bf63c747c950a798de1b6278eca1d125e349c84482cf144622bc50d8945075a0dac7e683dd06860d0475482f5057a065403880fb123b23d447b889d123a11ce84e824886e70b3c2fd8a59075a0dac1b9883910d621b44fd86910d1e31b44a2908905ea0d0c1a08071119100d62398f1d006942562ea8ebe942f285c4954f1d9e3a3e4c19b885d10b63b34332839b10ba216c332836910ce1a2c33f87f7066e429c63689531d464252853c85d10b619941b487f7059e0cdc17a807721292eae07d8bab0491425651d90951589428e3868ac291c71ec442344739672428c3458691075a287449790891436251449d82cf0bf621741b482f5068601c403b80fb11ea238c23950a5829e0c7a851c0351e3a21a2850c5ed1d7d427e2ea84aea13b152c84dc71912b500d6846867f0d16292c42d8b510cca198c1678337006a1fdc433836b212a289484cc0771d46425e63982f4a12b158c2ec85bf0b7a02cc05881110c5a146c20084d32127003c848c72f211f09543ee4035a11a216c5a8826b0d2217ec1d6803510d542361d6886d06e7288c4578a1b128a2874497836b075a17ec7548fcd06e600d2845c5470b493f361b58f9182ee0f7a1b9c373059e09bc7c84927814e289201aca1d125e422451188af1436251416783ad06d63f341ee834305ea00d402280fb11ee249c1605089859e0dd4843c07905e93f3651188af1436251450e892f059e0eb41b5834306820bd41ee804501f60a447e6508585ea04741a15083937a1f72840c7210ea941fe0098484a0f30b3c1d6836b20f12eb60e1879f175a3aa283ec21120fa2c2a815ca23115e286c4a28a1d125e0b3c1d6836b205541f66ae8ab2a0f70474464c29d119141e617a834307ba3a8c1ef804502360af483bc07d11b2232a814c045205141d628e8eaea0e741ac1a14211842229c2838c80110d53f8631c8fe084230844571506f8f4a1d32835c949144533564c6840d0af508461088b0c84ef0fe42e242118422) (ReplayFast.packedGroup 6 0x1efa89ec5cd0b25441e2ca882b0ea9440614a8216a1eb157432f859287770eec59650ada27a060201ac03515c542960cf90f4a11b0b3c31785ff1d6e0d0c0349106a05724bc17a50298e9e06dc5d442998bda26fa01ac2cf0532214c1bb9029006a29243228e111422282c4c6894317c20ef48528343068221b46428c5910d6054c14e867f14962cb44798a4d0ac603c452486270c5a13cc33e811916ae03ea01ad02905320ddc01a82cf077a4294815886d190a19fc5258b99013a0c7c7488b3f0da625441ef502b8ade40aa83ec78f0e9940a614c8377006a0b3c81483bd214a42b4852907d155142163a787550f6210d2595cb2b1c2140a614c8377059e15bc84686850d220ef48b2908522022844505892f12860bd48148342a2cb1a142b790bb220145862ad855d1f8d42ee50a88af222942362b783bd214a40ac4364a1f9006111c50f8c9e9bf310c42ca4d4d8aa2168a69ace111bf21b6248ec6351c2123263d2884c853300d4167891d075a0dac14c8a491a6a19fc342868f0d1629345258563213228942ec85bf013a084418f8c6d128a250484488c9144621aa69ac36b075a0b3c4368a1d143625144ce83410482423452685490c62256c3038d350e1212c43f08a54853300d448e8a5b066e0a6433f86850d162934525855d0cbe172c5cc86270b26058c02e9139011e044214cc56f123a0eb44368a1d1436288c49788af229e353452682cf06d60eb44a2834301ee03cc1a08dd51d520bd414c819904de42ea89ac54f134135362b785fb2055247601a8d4d123941e62ec884ca0d3151c2d14ff58f5631fa48ec91d059e2acc56a90690d0a152431883ad06d6286c4d08945133a1c241a08d350c0e09047fa8b00923b17ec83c9135143a286c5118945115e24724f8c5ed13e143660f48fc4923b24bc1678ab3075a0dac7e683dd05ea3aa41a183411a4e0af402281b9123a436289ac5fb059e2acc51d83ad06d621b4642886b18b22b142b185d9042231b44a29089119144962ea8b36a0f344945594d4d9a9a41e2881c685199941e62b7907920d2287450d8a23125e22bc4a282cf15aa0eb41b583df07ba0bd475483430682349c0be82bd008a06e485dc07d11aa245c44b9051049141e68a890689a9b00d42b785fb077a4584815855d0ade0b3c4368c8518b219fc3488ac90b962e6404e8d4d147e0c7c10890bb167e25144a890789a9b21b43488c5910d617ec167836b229e44d44aa8953125e25146a682f522060d028b0c3bd0bf615bc8b0902b10d5458601a85fb0ade0cdc3fb91612056157432f886d190a19fc87b86251a66164c2c784f107f644e40478085162a044401d800f21223aba8b1cf9b0c55458632f85fb0ade40ac89a886d01e219fc699515f8bc243ca8aeceb7227234ca89fd13f0c49456e46c807ca223191488851598eaa455e4de87e0a2ab191c03c8d8aa2a7052418f4035912200d28a3c637228d454651188af229f0eb48a6c36b1d4541161b59044a2971cbc418514984820d028a3c0f30c1145164ce860e99f307a467c5143802612028a0d1390c5544fe0b3862aa27b230447e513b8dbe139436d51398262015c04a51378262165a89ac2cf06d63a8c1a19133928a254a896c0f1225944c63cc81f3106e2d047e2512f80d2363c17a4375859e0dd2896cd8f068544ae0f98af8a2431e9c63f48c9859e0bd41a1834100e2054c4644f2d8fee44821bac3751e5944a67218946a24f13b444d491992320922892c3bd2131353616783751a9942661679098a2470d04890c2410fb9447e1bc82730681447629684450905446e04e902585aa409288cc3ad222900d601a8a70a22f0d041a282dd01f52d0e3cc81f3168620da88ac3711d45444e16a8210a21b191461e50e9907227ec793cc27187900d601a8b0c88ff1914793403595c611fc01a83bd214a2b52870c55b0b29436e09d80eea15b19147088a0b12862f841a0886b10da316414e869121c1429631a86851c22418e66d886c88ff436c8568ab90aba297457485fb059e00d41bb83a7210a11fc4958935167e250c50a8343068238441398649114623dc18f896f829e012c07d447f957244345889085059e0ddc75482f514122bd423f8a111416284c49d896f128626ec1a1911320c642948745113808a01f446a88f1063e053c07d447f86ee0b3c17a8069210a384431786491d6e164c2cb8acb0bca17842068a41154a01ac00990f10aa2110423f8d271186247c75481b9059e0d0c1a090e90062054c87a8eaca21b300488691119a7e3842886c377059e0bd40348d2715722eb457a90850c5e19247218597117e251c21888d9068620e455290e9008a280c0a7814700fa23b400980c6a0c7192403481b71572443468c85e1154a004c29786e10182418c2068485041e0c82831d111090611248318afea2231e3c3cd8d1d15fd44362ca840d08622a94009852f2219443e0ac868916594436242878f108d442e38587950e8511fe4a3896f133211fc36885a2a15b42b45715109859e0ddc70884ed17924414090812b0686441e17a892f128d441632888a3135526a660082f4919f13b416783770ca226a44d689ab11e2009c69382730fda24ac49a8347140a03ec41b8001000601443cc88cf11fd42b686d85fb006a0ef48828a490aba0b3c1bb9085215a21b450e8a1b125e)) (q (ReplayFast.packedGroup 6 0x55c4365267808a03e2932c3c501460c7a931c8391b5736ac2d352618cbe497e2ae8596929b228c4a6525d92820c828e9c54923a5496e05585a4a4b32cfc19052578d7e18928e9c07723a5495647f89f898331c4c60c4fcd87563f32797c3c11e5d494e2a48578a4a30f8c09283dc89cb138c2728d9ca49f49341ef81270246362a926c12d0252362a925c5d70b7d49266c783dea48f06f4860524586a20982921c6a910fd490603882f4a47f07141be82f2a47b0f0c799886aa47709743ee523987660c7291bcbeb13421cdc2bb523582da059c1b1523382fe48c61ef8e4312a9071e8308901038d48be07780eb0166062a916c70f0e22225a857c1c3215e0bda8d7c41b17420bdc41191aea4572fbc2bf52298bb2489e196884aa44b00ec2344d999b320312911c703107e1bfa6cbc54700ee365c6c852218d2a333290fc0ef01d648760ae818aa43705fc4538d3ca433202c43e5217807a0f2a90ac7870f1a484e3d58466a42301e4907c41d082a2d1a906c8ff1415482e417818b02b648143134e618e263982904c51d0c55481e0b283caa40b05840c550458b8e41128b5c1f30e2a45ac190520381220c42900c3690629397e72f876c87b307cc05384490f36004c6aa899b133e22ac4778941042e031c1ec8322a3ff11342278b2ea3fb0e5c1cc802e9747217442d839707322e8a8fdc85d10b61d3c0a08ce889ff0e4c27f51f9874e47ac18f51f78b4e47d64d08996a3e7152481c51e9851647a28f8c54700ee2fbc2bd51ef87f211ba8f6c6891f6547ae4d08938a3d304cc1d14b5d96ba24e28f3c3a7151d47961668e6ca3c70d841428366a3c3056c37f51df863e471c1d888c6a3bb209417951db8aba234432a91390c4e27d431551d982c206228ebc71105a2256a5a2c1bd1689475638882d11341474e1bb863b17e30bd45f88578a3a31b048e7c815110547360b180b6a3971ca48e4c72b001d471e18f829f064147162a884410b4d470e2c98595028231028e0c74b09f546fe2169168a37b19a437e51bb8d32327a8dcc551113144262e08521194143c62918ca0a1cb2f9c88550cf8d3221a2862c5490c11426e02a8094a11b083c52b4f9388e60d025e4c07713512dee5bd82f488e7065413782488673065c0e4420f867245e4239820e919f04848824473919e0ef45e485dd08e62aca5e4cf9308e70ddc1678bc91422282c497894317c22ea417a8d2706820d0c4358c59037201c40a9829d119600dc44e891f08e52f261bb82cf1c2219343278bc91186226c4ee908d0fe62824495894317c20d041a1886b18b2054c14e8b2ca11b0b3c6b8892f213a0bd403890f09ae3251c50e8d709f272acc1bb82cf0d9e3e4c5088a0b125e250c5f08ba905ea349c1a0834310d631640dc8069008a054c14e88cb006e2274468891f15aa0924302909a9f272acc1bb8e1122121a548468ac49b3323bc4cf48cf86ee0b3c36783bd10da287450d8c27128a384488f83410686048427688c313ba22fc4978377059e28245d482f50fe606e402287cd113a366484e9104841f0ce48bc820f06ee0b3c3678b09175a20e487289fb13f2309c636894517c238441ba84ed118627743f988cf1ae30d043e4886a919f27ec6138e1106ee13b46368375128a2eb41e083bf1ff21a6486788ce841f083c19c4c0192922852107cb0918022ea41de8f93143a24ec62f8fc5041e20da679c7090e9d0ce619c8a5692332fdc4ae433999e645e46b88b0b059e1b3c1b583390bd617742e88a3b15662b1469b869521890ce61b583ad11160b3c8d38ad50d321a6c34a8ac5067224ac636894317c2254c1a0834310d60f74302829d057e23fc59687cf033e246219cc88b06d60b3c4f78ea905ea2bbc0dc8bc506722be4559854900e226c40f982bd1f8a2cb449c88990e2a26828dbceb70b2a199c8dac48b23670fe421b48d18aba19542c946a191a21a828d8c4010a36119a19cc6690ab60ce28d7cbf10af533ce6798a56a3371ac4356803e99e733cc8cd51ad838608528d5c1370e0d46a633490458ab6164a679d179161633cc58483ad1fd621b450e8a23125e41128d3c65910b546964598016a34719643528700a343009c4c2519f8c1e181c07b80f30c722d1a808c71f2021448638f9120a33b357456a519ba3360b3c5848a9f075a0dac3d1883713f627e4636894517c2349c6a482f506860d0462c886b0372054c022811d053a00dc4608b2d1132247c47b824920a203ea8cdcb09153e1e8c7f55199898e14f2679c2cf0d9e2c241d6836b19e6466441b89fb13f22814636894517c222bc17a83430682316443583df0246054c14e90aca3332c241d6919899e72c241b58bad15de0b3c8cd883713f631b417a8d3700d22acc2ed8cf2a3372c248ccc83913f628146369045915e41128cbc0770af546562ed86550aba43ca59bc5cf166d464e22491918ed2208c2d14f919f222cb28c7c64b231b0dec42b518b8e422c6a8bcd17914e146260bf83e283db1c5c0f6876aa30f163c8c2c3fb230713c421b51818c4e44e42cb517f875a3a8a5dbc7a7176d45f638c87f2a2f7226c0bb82bd1659334e2f087b10862334c3a95179806a2c328bbc89b221d45d645b88bea2e715242bb5171888235328b7c17d02561b6a8b6c43122d145ae054889ca2d3156c2e4858ea2cf010c05651658e3e) (q (ReplayFast.packedGroup 6 0x80a92ed25d13b1507e0d281e0929b25341c5541d8bc6164aa0dc069062d5066048831497af158c5eb5417874e445214ac3df07ca0a5416054158f6e12baa09c2cd06415046402886b053e5002615cc2b1069503e1668b64a81b002c04a540b9bfe21aaa04cc6d05f5501e20e88aca80b09e413f83e4a80713b427386e0a8031c2c3b553ff83ce06d29fec1a303c14fee1d9870b0f2a07cc4e9876aa7f3363c76a53f79a1e189a9fac40108d14fce2b38830a567266495953f1824e0f7a9f7c0a71e794fb675b82cd1e314fae2a786951a754fa60959104a7cf441409593e5824e4c229f1c86d27c305542d253df8a8e22b29eec3850c9e215a676c18119da21aa9edc64d082e15da9ecc0691b8d23f647e818107c54f5e5ff8d9ca7ab2cc43b653d38e9a1d5411487bea7a31e9442453cfa46e1082783c3ad1e0e21b29e6c3d103560d9a9e5c56910614f2603b8381059a2d749d853c7937a42129e2d33f07bd26ce45289b30d454f0e210889d008e15ea9e0c0a50d3e1692869c51121a531366628be118992da62b58b68a77f075418a53bd876a201443553bb999a4ee650e898d276f409c2bb53b5991a4ada9d9c38307b94ec61d98b64a75f133c31253ad87fa20c29d5c78d0f0a08843e053a985aa35a2651cbc900ee328a9d3c40508d14e96202846ea74709e41ee53a1910e217a9cfc86306d2369a924c17f24914e760878364a737153c7eb539993f627e44ce8be10c0e1f1c4344dbf8cfe36fa9cbc0850bed4e560919393a34214c29c8c97f0a61398e2a38e62a71f210c11e538da5a60f7a9c5c6cb0b7d31f60bf8c7ca7130ffc21d5387821e18aa9c2c3ff086d4e0e4d0893916c94e062a78ffd25c12dbe787820280c301845b7430b86161d3a9bfc2d703d648e29bec35510c54dee5938436a6f303b4077805501794dde0488592a6eb07f411c5373895a47bc2574f2388de1014791537188521f6c291840a9de70e447795183964e460a9b7ca8f1d122a1a9b6c13f1a4a002c04b536b85be0c3c9b4c38d071e00ba9b3c78f19694d9645289e6a6c70f1c4098882a6c31eb45f45191974a33148c8535f86520cac00e535d930e28829abc55b26ad4d6e3928754a6b315ac35d810b0c4d4d5e2e5858e8ab315542ac535585be480a9a9c12f02254d4642d8ed1269f0e4c42e50138c1e181c0a8812120254d364e3892f23ba1d0a9a5c1ff0f0d40be81786d90db614b409288bca693389c5e3934782d602da9a2cd3f10ae1b4e3699230a6870b849a0c2e3001d4cfe4358c5925aa0a5c596533da5920b5c44e533b804e277c3f953398e72477267ec3bd16720c743fb8cfca41315749048d32a66f01e49998ca51b154cd6166831ca66705f432386daa66304f404a532fa65a0c7418f81f3014e28da996cac1205a29f2861c49d1a49353611c884504690fa61f48d4c803301dc0bf930b25fa032486188b500314cae0a0813506c54ca634a8868a64f178c04a532589e21342922c28524894c8e14482c4a64304cc088531f8e26256a98ec26905194c6e1418260a63304d40894ed5859a3b5441b53178e4e202c3c6531586220c5419481e0a6271c9c3c653118d3e0edc437530f8d161b625a2c41d082a2d126a2c5a70a1a16920e0c5a51a8a030a0ddc1c103762d1a986c5470af6070c985841505ee0bec169924d113a09fc45f530b837a0b4417b5309814e030a983c5e71d7d33ae675857aa60b151c5fac07717e92cae5958ba8a4771c9c407923aa6071a547f5530182c6044a5fac7a108362fd48d752ff8bce211a97ec37d038a0bea97dc44925f3153c34085a2a5ef1aec2df52f588d21712979c2bf0382084a978c69b10d94bbe34e8c9ea5d3153c97451af838646bc4128ba0a5db1fe443552eb88221c3c3a152e98d2a1692637c17f018522ce6378532802b22cc00a421984f20862973c64525cd39ae7fb8e6aa5cf49fc4138b4ca5cb1774444884aa5c70edc45e52e18d2a21b296fc54f0d02169296ec6451b394b6e31292d98a4a1f6a96bc8110d7a220a96ac14b029a21b2969cc2712a54b463e48340a59b0a7c96652cf8336064c17952cd85260f72965cdbb0b4d4b2616c854d13414b1e2808532a58b064c18e45038dc2140c29852c380862d1a960c40f168d35160b88d449aaf24ec4cc8d56a57f2874053893b06454af61c88314a57718ec42b52b98e1220c295bc5490c7615e2900d20107bd4ad649d92b3943a3342958cbe119a125a61be8968a55f0df417992ad84ea0f72955c1ff0f15014e0388052a553221442e50e18b9a4382953c6451a7145d68ba8014a54b14343b452a3856e0f42950c25d078e0d9a94fc38107660b3450e8a23253b24bc49d88af05e60c741069298a0c718ec34a90631a714a6e44591a6a5330e041ee5297859a0ec4055831ea52b06fc877508786fe421a949c69d088a168a6a5c3a71a954a4644391a6a51f00546b7528d81d603bc945c15d01794a263d6884ca50f105444e528590da3164350528387022f22940c71312b949fe1c080770c8a49da5f7c07717de34f293ec84b108e1ecc197527b9116216a93cc381059a01dc93bc2f5125e49d65088d389b47152469e86951b4542be03b90aea4e703144738320a4e307cc937c4491e4946be0e187a1235d49b61018786a4d7080c3c652698ffe231a1e2c3c5063e) (ReplayFast.packedGroup 6 0x26ec1eb8c84ab1718ec3065589807a00bc163828cab0f15243188dc6a5874b0c31355858aba34cc961c625020e131c017490787024b341ee82f3255e08340fc89070391449e1d987630e2a4b0a13cc38112aa284450e929907be34e413c933f024e449aac1c93b12b61c5471855818ad255fe2b5800eaafb337c67085ed0f7955ee2e58e409e7f0e4c79f53a18cd24e82abcc8871e75476638391d90df955de42e885b0ce247f2961c381059a21ac50e8a1b144624bc49d8c27115e0c7418f8d39255e0bd4967812b09da4b0aabac28504c955ce1a4834505b60b741bd8379168d39563fc8e551ae955c66138bd4aadf07341874bc191162f0280bc787202e1e22ab6c1d50ea955ae00e84a684b7096c01f50d9874e4362ab4c241074e0b541a05567928e0d02ab2c82f03a2558e1cb8314aac306ac132803d1f5e557e3c687870f4e119aaaec81710f9556e41b89f9167e4cd2647d55b072e0e64647555b905e0c542c28862aab30d940b28112aaaf00f41e8555586be0d941e48112aaa70b344f655518f4e344aaa7c82b0eaa10cc2c1954d90c6552e1ca9549872600ba647c82b191d551e41587dcaa8b21741c98ed2aa870c3c6f78314aa83156c562553f9056205444185210f19473e35991cea74721ac62c8806a55b09fc9d1427b84f64ab2a9ec9451db554ee089802f02ca0e4ca9cc25306bd54de43e887f056254d6292803eaa670214a0e5531aa6229443cc8aeaaa631e443cf8a52a6330d941af8165263154be2a39020aa5b152c2a68b30aa57116c3c555298cc219740175527905e157c2b08313039a003aa92c091027204ec901882f0b25548e14581e4aa431c8c392800eaa3f1af4a8ec6bf007d546e33f887eaa330ecc58655178b763e8aa8acba5167e535c4128320aa2707cc56f551187660c7aa87c7010e0a13dc29e550d8d5e3cec43d82b70796524c0af85c309221c12a85c6af1e7621ec1e48b950b7a170ca84c567016d541e5e792e0aa0b0a2ca81c141074145be36c916f272554063d584a9094a17b400e54ff874a220aa7ec5bd0b8a175c05b54fb872a0e4c1a7802f16a2131c3144d9f8c7619145268d9f149d53e628f94f78ac618b45eb862529eb04d4a4654f39e8616fc2ad8567012d3d0e02a80b6939b0f1c1af82b1110524560b68f4287ab111c2968482842707cc3ca870b03861d0c4e189cd167e245449a831d04260f5417954f1905a1e247c094ef856a080a608c5d1182153b62c985970bb610daa75c6670cd600baa74cdcf2801539e32e862aa9cb1f843ed82b104c1537e3ed94df0fbd538e1d38e30a9c3235c47054df8e5e0abc13054dd8cc6536e8fe885ca9b304fc18854d783e61e6c3b654d58e9a1d5c25787250036077aa69c51b08021342a68c4c7005e196c0808626a99f1eb43c34bbb8f5e2eeaa66c2e729970b9400754c9902e220aa46c1632919531e09b8188a97305b4a5c54c58f3a106c23e54c38f4e1e1aa60c10706c952fe12b87dca97b11642de54bb80364de2a5cc1650c4d241e4838900a96f006c2f952678c1a181c0a99266a96b090414652558a8e0b5492a54b3816a003aa58ca11131a3672a57c16900cd08b6116801ca95b029c51354ab877a0b5419254a9815e003aa53c53d0df952962ea93f4a94707f411d54a18ba216f2a4fc69f10da05542d5549d99b63332a4dc7f927f5142e5f0895910da21a430382a30a16201aa4cc4cf08cd525e16a8a5ea92b13cc269549382d20f2aa48c62d0c4a04d4088548f805219f2a46c05d0221518643f946110f5522e513941714bd52263c98a9ea90f070c6fa54858e161da43ca8a56a90711fc555863b15995206346904ca8ff51f43168625026a13dc33e547d8a2613bc29f547b873e18b4312813509f219f2a3cc0b30b7d51de0bf88a7169931be03b8c6ea8eb04f41d154738a8e3ab4414844f089a25047185471855e1f72a37c6c128db204443d546b856e2072a34c2cd014e01dc0bf8b6511ce030a0e0c2cd0a8e029c03b8b65127224fc5f588ed12be15e431781c096bb2d745b25467895612b427a843aa8cb1f6c7cb5463855208f2a30c16917294dc6444887aa67b006c11e508d856a00fa802d27f145d28663ca8a1899fb0b5467e4d9790464012107c20b041d206e432908c806b0bac01a44bd8e5a12f240cc2cd1b2d19e640c803d103519d633a802b0cf13f762a78fdca33f15248cf51af904a4cf2107c865041d1e863d091aea15f1e84857508d85d6423201ac865006912f625e9370a3a70b3c8e94f77905a3dda7f6c3f51fd946a62928fa69b031c4c6c04fb990563ee27d6c72b1f593a663978e98a14b171c8d4427384e64292803c723200d42f615690bca7eb146c9fa52458362491298dc1a52635473602e91cc9a27344c01f545f90161f72a2ec6451859516e0ef8754a8b323bc4c95457874a21aaa2ac64528a7409c6ce545180120754765544f870237d2a26cf550869512e31a8c3ca8930ff42ad8434a88f0b944184d5982ee3562a22c55b1061510e2b18624a8831a1431a86d8a87f2fac6ce543d836e3b52a1dceaf0c4950e63f588bca86f16bc423543580120252489c0131226376aa19c7b3284d50c63478c9ea85f0244a16c327062538161c08e04a857119c59254299d6e01545cc54278bca5096196884ca8470ecc99a5421835a))))) (q (q (q (ReplayFast.packedGroup 6 0x6d412a87d7005e21ec449886323fa0da409e8a7101ce58c45f58c6d2d6a2ad48cb8a3cad6b0b3441e82f5140a22bcb4a96b500ee2d0c52456b596862892b59ca8b14f62f2451456b1856e51c2b57c3a52d4e5abc33f816d007e31e415781b5105e0b2c170862b025e5ac4b59886d143a317c41e8a591516083c53956b394ba2bfc5a18b10ad6305b435c833126f25a32b57c629020200fc63c82af036a20bc31256adaaa6003421d839f2d5200ac01f82b70fb65ab41e656758f1e59d2b56c009022218a443b885b2c595aae0068439086a1c943a5802b09e25a9eb5396a982da059431456a7801200fc63c8111055e18ac41781b4ad4b45e454456a3826204426bccacb15fe35e455256a1893a164ab4fc2cf195d5a763c681ad1061554eaa9969b807a00ec1e54ceb99d620d2b4cc0eb01da04dc04c56978e261daab4acadf150a29b48a68a36ad272a245388ae3213228eab48cab32d1f151c562568d96125a2e562883513f62facb43568995621c4c5575513aa26293ab43cab314e230fc51d568594fa151c53d5683893a122c2de563dac7a2ab2b40c6bd0c5159fe33f9678acfb11246c0567b94de070c52a56799f323974b3b56759f3259d4b3bcb0315e21f945875675acb220dc4fd89f9138a2f843a1886b2ce72bb43fc8aeaace321b450e898d18be20d455a8ae52cdf19142bb564f96222c4c55c964f15d159b6b368afc9f333e64589566d95be2bec55783d7158159ae3d99654aadf0ca4ab7566986520c3ab33caf315fa296c53a8213859a084ab32cb1315921a2c5735641ac822afab31cadf0d162b02b30cb0d158a1a2c5715553aaa6595ab2fcac51cc32c3457c8b01206e1fe4730565d961a2be472a8b00acb716940538a3aa06f40dc57c56599ac22bb43898aeaacaf00f401d83d0acab081c0da5653aca62b2ab28d6511615594e57492dd157159465598b0915c6593e32288acac9b3a6433c8526ac9706d43da8206ac932b1c3458ae4ac8f1cac41856458d4e58b4b21c89110b559063458adcac7f218cb16563d8c8a2b72b1dc30f062a0c9c04b563596022bbc58495898e1a2f62aa9c2e5007a003435e963b2aa6562439287b10e961e943d98831040e15740da843506b613c431455898d7a58ecaa982e52c6a48242ae835b069e041c3128831097e06a49c287b72b1158d635e96352c7758dc25f954cac6f18a4b17c34f10c5556e00687b908721cac707555385ca58bc3928e0f2c5e1d2c39286bd05ca00f401d963b1902554c3da8207036a0d6cb1b8628aaa71d2c39282e5001a00241d2878f086a1efc01584f109ea3a6431286290a8a158c1ad834f017a06d40f4822104460c3c04c95530e0605c4538963d1615554e2f780eb14e258c4aad8afb2aa62c0ab1dc74b0e4a1af4172803d074a1e3c43a88931062158cb1d849d09361e9c3da842f0dfe081c0b881b5069a094c0178137062a29c4b1e8b0f15fa296c1668b42ac7b2c2441b8a05115e573ab1dc74b0e4a0b94006843509e213d4314852706b611acb1cc77d036958beb1796350d7a157431296378a3e21eab1ac39f2c673a64b165631927227ec41a8a3d281e2b1ab17c6bd001a21d4b1786250aba10ec21c84f50916149ab17c4cd2c5b3e5c585562b8aba10ec3d8954d111958a61ca802eac4f1aac0af86fe8933126427a8434ac4b131c3ed54c1a6d25302b11c16902c60d9ab10c16300ba02f24b9c4490a8e11f44b9895cac3f03bc7b68020939f1e444e79400ac3b0b9c1b353af8ad24eba1ddc3b90775586e415871f0b8216fc29093a682eb05d436d8157018d58663fe876aac2f13d427c8706a57b0b7c95e56158aba4824757862aac274d0c18a49a98b2e01a44d45611a3061f6ab07cd9d0aee152455d54a3839a528ab06c2550fc1582e16e88feac13202c4415607a68620c2b02c06901dd580e4168312ac031c7c3c2878d0f52080aaffc567016a1712afec71f0f523a92afdc1db0f521d3aafcd5410b9a4ddaafbc5cd2be202442c984f91da647f4afac1d7062d57ce0be817f22e957c604890e0abdf1e343c5871f0f8157b638f87a90f0d3fbe0798feeab4b1174ad255eb8566080aaf4c39f0951579e7df8e26abcb02c403355518e3e5542af1c8f101f1578621595df8e461d32a5ec5c9297957760bf83810529576e2ca8ec3012957660db8b2aabab1ba4aea55d78c5e163aaeac6e50b1d574e3d7952aab3300fc22f9598aa572054a9555d188c6003a8cfc40f233d573e1c083deab9b05fc57455cb88c61e327d2c40b1f4a1352ae4c8a70af1571e371885aab8b14940b68b8a843309ec10c50cd82f24332ae1c5670aca003aae0c80f101a00faadfc903117d56f626794e4ab77119401f55b9912621faadbcc3d068656d631790b0aae30dc488a957112a556ce09f8096a58f12049638484ab6308f411d8287058956be4088882ab5b00bc219858eab5300ac09b95a8ab5704e40a095a98a7a1bfaad3c729001d56963d7878aab47145423355a18bbe53ac2c9559f83aa0c4aacec815102e00faacdc1dd0ea956667df85650b89565e22c85c28df3008407580e50df217baacac0eb01ca04bc0c586f910f5534635594d0ab2706b40d38238ab230b84007558f8a8e3ab2934c80124d136ae2a38dab10695636046831087af1a2c3228d3f10ae20e44fc8a0317c2) (ReplayFast.packedGroup 6 0x460e55b8ac927be2c3a6cfc13502ca04425c2cb851b3e460cb6787452d625c7c21596ad2e4e5c3c00757278aba34cc1ac8cbcae3f367cb6787452d62460c5c2972702da5c3cb8f9723884a003ab8fd72702da460c6cf96cf0e8a5ac4b809722ae374da418a56cfad9e5ab48c197272e365c3c6cf8b852e3e5cb6211800eae3f4614ae2971eae571af401f571bae4e19fcb6796ad0aba460c6cf8b85074a103401e82b7078e0abcb58923b2e365c7c416810f098e46141b2849d0916126ca9993690b263d0c0448bb5005e1b341c991d9111a1edcb338b0d10da5ca652b929f14e15c9e8c18d9f170a4ebcb92cb69001d5b3eb679182ae4754d4b8f57218f562082b8fc7db0fbe20ac1ad862aae370adc593800ea307367c8c187452d625c6c0b691a9007d5c760b6803eae37367c8c187452d622e149d79719001e3d962b58f65007d5c660b29711801e15ac31356f5ae025bd421a5183a3062e146cf97112d5a0f4c5c28d9f2e225ab48c1855d167600fab7bc55d0c4a189c8c296bd2d41460e5c28d9f2e225ab42ae840d056e5ac4b668b2723061c24263800f093a122c2c996bd00aa34cc5da96f707995c5e8158a1cae2b397458656f781161574a9982a9055e0e943c7887710b65bdc0db81e30f6e5c4c5788a730e862714b18571397b22bbab88c39f2d525b3401f95810c4a46a42929389005a537ab7ac02d29c95b3615b8fc329bd5a9e6e792ec9b3f2e14b53874b1b3e5bd4b6656ef96d25b9431256cdad9a5bbc1e856f5807a0abc15495811d5e4e1c315800f069e041c21496f4ae1f00fc28e9386aca7594c58953878ad64e1ab66c3c72a3e0f1cb778b692dca5b32b86d2cf120d5c2e41b8b109be30b8c6f85143953a295457b8ac3228628e2b84cb0515fa3a2452d570790ae191455957058b8a16f42ec91ccae070c5cb5e862aa6df2a149b78a44ae0313c41fd8434adff20d4b7eca8b1622206c539532da65a292ab7dc9191b39367e6cf83ccadf32a2c53982cf06855bde0458089073a5bd6146802eade72a34589881b14e9450e2249142ad932c445818aa1158e2bec97684491b9e36026cfd6a70e8a2e146cf842b0aba58544188063001d367eb7796a70e961d145c283a52d9221dc35e88790d521ae442d8eaf18f214ecb6e878d2de61ecc3d89581106218ac165806301e25af47cd8133025e0ba418b832b16162acc4a4968514fa29e45428a4507b228a24a4c3710686251c4a4893b142a30f49978d9eade75b24b53874510f25bbc35e8c790d725b743c68eaf10ee216c33f8b852b0220c4315806301e25af47cd813305d21d1441882cb0e960e943c7800f084a0c5c58487bf064e20f458589fb13f225146628cb32de35a1453e8d9114515bbe01d8eaf2d5136f61678dbcaddb3414b5b4ffd8e263ff497656eb8e2654bab74ca7110362a22b73d179151d5b265c295810c4e18940b29217a42e3abab5cc8310c4e189403196e4ad4f5b24b5396b8adcb0fec00756b9ad925ab42ae962d2c2a216cb5e90f5093a4614b5c8624adc757442e056e18aba18a4b5e8592adbf022c00756dd89165b6e1fc8466adb32c143fc8afcadaf0c9c188453b893613d429d56d58f5a49aab69c35910615b26b6496cf873e2e14ac0862b021e0d64b67800eada324ec6a856cf87fe20c2b66c03f2d971af4ac08624ad930e7c5c295810c4a58b4b5f83ccad8f37acb62d32110c5402e8058b0cad875234b60c13310c55afe43b885aad7b015cb5156b990ee0f32b39c49b09ea10f2aa9c02b005a0e828b1c48b07f210e25c2d553170a5ab401f91632d7a59ccb5c56bd8e4a1d2cb1b56b9a2c62e14b53d615069e58fab3ac8411efd458eaa98b852d5a00fc15782b718f2157400691630e4a1d2c21887dd036a59d475782e12c2a1894b5380f1026619fc43196bb1f5a5ae43d985e50b9649c65388af914ae2a7c51d927115895ae663c803f055e1c940da82e105961e3cb5c56bb8b62119ab5cc3a52d5f2c2c5448b0914e220d41b98caead5b05b40b28d32acff223c42556758aba00242c996a32c29458e8b196738e5e5ac28b1c039170a157400680092c2a0444b51802b2d4210da5c2d553001a458c5c287250e964ffcb1b803f021a05b43148eaf098e097c21a87dd0f4e2082b1bc2e50566589e12c81b4a7ff0f1c71dc3c9007d2e168b182e52aa600341d2840d08760e7c21c802b005a3a6424e84a10916589c0b6803f18f209641e39637170a1edcb168c9d2cfe4ffa5c2c16d007e0f1c12c8c790cfe3a641728009074a1e3cb3a8c9d013259fc0da81b703ce08a45c280bd01d62acc5388b0d2ce620dc5638a3d0a8e0b3471d5673acb227ec4fc89c517c21d0cb39886e970b158c352862b11222e12b3fc82b10c60d3c31556758f1e0e9474c967eac6f096433f82e50f1e1eac39581b5036e402c57a8b072b122c42b13ce9905ca0e943c796370c521894086835b105600fc63c82b7078e06d47d681b72cea1edc7cc96592c4e2bb65288aeb15da4bb4b55cdcf1d11589e3a189c317c2465e57c92ed1601458e0068009232e20ac3a2843b073e00ac8b18624a32f554cb55849b0916128424e840d0f1e5ab43a587a70f6a10bc3d896af1d5e5ac401f962702da5ac401f816502d2170c313919707995adeb30886ca32f20bc2a296b1007e057c0b483a5040e)) (q (ReplayFast.packedGroup 6 0x5df6087800eaef7204401f5773858e5d561a588309eaf1ae47ab571b85be5c6ab9bcb851ec60f4c27c878f1a3e34943a2874b09361ed4b9b97552ee55d9eb5882570fba1f842668820aeab1964317977b0cb20b7c9b4936b2eaa0c54446976706695dcebb9977caf0b3a64007578386b618b2bbed77d2f032d441c9977f91222172bbec62f2ef72c2c5849779907a27ecbbbcc272eeb34e4538577389f20b7cba9867d2edb22445d1534fa69e2d42b9bcb850f1e5b34b9b434b86ae0d2c146576781b21c12ba7c253001d5cde206862f24dd5b3635c9766a4df2c24b4896cca1872a045228a8f14be29e45428a7d145207cc345926ea05b184c3ed852510413d8e2c390c287a70f4c1e6457d9afe29f21e9c57d07a61d14b58874b170a13e4317902d2d9e3d8c3d990850aba197ca94883105964d041d2839d058e5d3c146502d8c2621e43ed4f638afa0f4c3a28b8509f218bc206878f1ec65b3cb9b865b0caa19640178d25218612843d387b5205a15ac30b87e104aa003a816c3a526825db40b4815f066203b4898902d142248acbb7cc3d2e4d5db6b5883caaed30c3c18b82e3012d5cde5c2857d2d9e3d8c1e987452d6218bcbb484310b1a161c32f976d2ede0e943c783cb29265cdc0af977181ce08cc074576f8afa0f4c3a296b1170a18bc1d2878f00425cdc198949301d55db65c2857d2d9e5da41e9855d0e8a4d02b67c5692d9d5da62be83d30e8a1d2c5c284f91a4a430c25087b52ed25ac41d283310796524c0af80ed2ed75a4c5595769a68220bc30b97530fb61f8433e802f10ea0a1442e534190623e249a04f638afa0f4c3a296b1170a158c41896cf2ece161ca9485bf02d2017c7b1800ead9f002c26796ceaecf3494861848b1ead5d965748ab914ee51dc520457d8afa0f32bb1c65b005d5ad60b686b718f200fc15b878c8afb0f4cb5a842b084a0fe42be816d170a19fc3a2862f081a1ae443c86bd18f21e345598ac50a8e36744c48cc5206e168abb0c78f2e7b2c2441e972713f63c9c58556b5879a2e14b5a865f0b0e163433083d3086219542be86110e8a18bc35c887710625d843d9884b004205b4902973caec31e3cac8975f96125d7641a89fb184e5d6e5859759aeae2a22ac8ce712b215ad62be8b8507a61d2c3a284f90f1e3494861908509421e9c3da96b507995d563089606ae732adc2a38ac8ad6b05b4308862f074a103435c86a910ee20c4b9c866510ba2e8c90283692eaa017c02c833114e20394b5a5755874a02f41988a712d325ad6b188c6d2d6a5d52b9cc6b916125c9c41a89fb17d6309c9a19757156e3674564457d970a15f400585692e715d5e7088a70a4572a2c539837724555d5655a8a8b16062b1c57d8a730a8e367438982cf123148ae55a8a8b147a29cc03b82cf24555d4e09f814106295d3653e80a714515d2e15b887a8afb2e141e987450afa1d2ca94865f0cc21574b9a83cb007a0abc1548eaf051a18b41ce8e71022115f61e9874b0e8a2e143c78d252186128424587a70f6a15f2b99d6fd22f25c9e53d968511595ace0da800ea42f29ec55c881b14c515f627c90850c5e10347ab857d16a2196433296b32e4e485ab59c40d2d665c9e58485452d995aceb9a83a503160f2c01e82af05523abc146862d06d247f4078948d14e2039c16696b306862514b1856cd915a2aca2bec4f9210a18bc20696cd00d2485c2a29727161615f41b88a8a8afb20dc4fd8beb0af9485eb9a96bd242e18b2b93d727156e22b4587572790ae28444c6857d8afa2acab66c4f91eae5c9c32d802f0c5e0e942068b0b2e9620bc58488372e6627ec4fc836917d62cfc18a96ccae975cd458583cb074a0abc154828d06d25cce42b902d14215c9e27c862f074a103433e8b09027e04d40a08b0b106a27ec4fc8beb184e2cfc42b96cd062a20bc17082e32e3f5b9431656cda65a3674538837714f55a3600481b5017a0b84073968c87a75ccc5c283d30c265b340b683ca87a70f4c1e64f6384aa00fc3978f6287a72e14b99971f2e4e108c2c684a1093a0f4c2ae878f2e961edcba682b710ea0f2ca49884b02be0594073832f0c5a3e243e997519ce2003aba6d5290cbe198432a855d0c5e0e94848887b10825d340b48165001e019c4ff882d05961f74ba7c241161629c454483771c2230041a0574d83160f2c07796b12d9a003c05d882d0c36019aba5c65f0caa157431783a5112621ec15b83cb2926057c0b280e70c5a1f4cb9b97499ce25d1e7c4800eae6f5cdc5468ae7161e29d451f836b24655cdeb9b8a8114522a2c52f838124655cde1b888572e6e309cb188a72ae8b019c0075131951a2bf4587913114b55d0e61e8a82a05b24ec62f8837151629648168afaae3f13e4b8f843c87a72e1427c91b50ac60f4c35c974287a75ccc5c2974502da184cb6683d2ae8b158c5c284f9236a5d0eba1849d0b795d0e2b184f9087a461433085872e815c7e2ae91852e3e10daba0c5c3291a18b2b99cb852e665cfe32f962cae7b20c4b9f8e7100be5cf2b9fc00f017a0b84b9ec0e7065d5cee384878d2cb15ce61fd96ceae6f20d44fd8c2710ae2b9c9198a3eae6b00ec0b28eaf0c595cce5c284f9073e347c9c4800b0ad2367cb16862d079a15a4006800b10ee2174b98d1fd1cb15cbe16a952eae4f347c2b4839f2e3f002cb67cd9f0c59) (q (ReplayFast.packedGroup 6 0x609c5458b0f2c920ef4b385827906a27e45f0966110d16086088825b0a4a18a2044c0892a6a608435597a70c4e127424d91e0b0430224bfc878f30426096584867f3039608e3ed82b10fc1608604495350c4a5bdc1cf581f96722a0abfcd5350d525e9c3128627093a126c1cf86ff02b65bda044c78f2ff219fc0448b09303b604441a581394363332c08c9f92fe72f847accccd1619341e68f843b073e00ac016862b227e52347cd80090b823e3436682618fbe00f41304089ac5a5fccbfa87b909165fe435f849b1eb20d3cc088b091a0e20b404495292ffe00fa044c78f2c5a5fccbfa87b9093a5fe4245849b1eb20d3cc088b09085a1afc2c998130111341eb1697f32fea1ee41a797f90916126c7ac98110d7e341ca948613007e60064098fc29a0f1e3cb1697f32fea1ee424e848b09363d64bfc86bf069e604421698010b2602260348089005e341c1a78c6d007e204c161825105720874146949706d2606e17a8a7081130224c0cc03f302f204cc0ad7d1001d6006c09862f0b1a6004a9458138b26022c049802f007e204c84958118d7e0e7c01f88130fbe224ca9b580f95922adc53a8c3f147d5fe6b1697f32fea5fe458487b928f610b424e878f301218bc2c695292ebe4d0cc00580d839606d2c05c03910425f3ac04c625099a164cb7b97c3300f00e44105805906a27ecc01cc272eb160060eb831506260da4193883713f6309c42b8a8d15ce28fc1d39232afff204cbfec2510fb95fee085800eaff30d3cadc57f796122bbc4e7c9cf15f15fd63d78f5b0e4e5fb48c284372f4e1f6ca73880f02ce00fabf9d62d069e1f043dd848b2fda5fccbf8d7f12c115fce3dd87272d4a5f7cba857f18e4e3d6c90c86bf10e64c5c3ee82ad007d5fbe3938f5b0b7a1aec01f95c10fba1e3412890bcafdb1c9c7ad8d1f08760e7c01687e1227e096ca7257eb8c521bfc0ad8110afd3205c0ff878cafcf220cbee8624afcb075c18757e38d4a3902bf0c88d0e06056c0c457df85c2591aa2ed45d2c2a5ed42c957dd8a3e3ababedc28506295f665478b1106e720d416a8372afaf0ddc1a357d58b825f4e02a800eafa31cbc12d87dcac1b1cbcb0657cf8202042cbe6d093005d5f2e0f989ceaf9300bcbe3c089001d5f1631297b50c555f0e3138b1500ae424a915cae5156a191491557c182fe0dc41d39230af7f5af418a57bd874e2d0abddc3a70691525e1669496af732b0c570975519095edeb0a90f52f6b059cb5e528b81de27fc94580eaaf672d045b257b1893a126c37e57af8c4a51741cf5053951a2bf48298b04af5b171c63557a9875a2a0abd3d185086e13e43125773875a2a32baac3ad150d5b4e0e18a74accf197c68f55358caa347a898ca8d074e44c2a2ec6252dee00ec757437386e60d1a7b1cab128ba2b82764cdeb02211dde13382b90eee20c25c2d74310ae1f9476443d3a91629a21a7c78f170a13e41e9834f1ec615a41fd83ff2a6a5cd4b33874b0f4a1eccb6997732eaa0f42bd2caf90ff22c02bb9c5690c5e0e945a8802f020e04fc316971b161a19fc4368a1d1436373461397752e11599e1e98f632a6a2e14b9f83d31ec654d42b4973507fe0fec1a78b8509f210f43db85692da6599cbb9962caf3f1a9c293577387260f445f181e31061599e5a8962c9ec70d3c1e98b8509f23d8cb3387450e961e943d990850aba54a49129766accf3d8c5c284f9069e0f4c31783a5081a46d421d84370aba195432f952909361edc3d582572ee65d9c416872f2f3e184c30d957b06ca0da49b49667161a37fcb5b579f8fbe0adcb908525194f329c0075773878e0f24bc34f63970a13e41a783d31ec61d143a587b3210a1574a949735244a5dcc1e85795af3e55eabb9c34f170a13e47b187450e9642142ae97a52a5148961e397729ec72e1427c973f0875078e16f81e2869f0f4c5c284f91ec615a41fd83f92a6a5cd4bca874b084a0d3c5a88659072621745f1803f0a862244bc488750a4d0d3e7b1979508561d2c1e985692a6a5cd41ff83fb170a13e4206878f2f4e196c01796d32f522c2432d802f0ad21e3c1a783d117c70abc154828c869f18bc1d2834f0c5a20f433f8be324495eaeb438ac4af531a94316835b069e0a3415483d0ada715a4bc496d2af4f15a41d2867d020e18b433f978920155e8e31681350cf95e561e98f632a6a2e14b9f9794aa6b0ffc1fd85690fc25ac4593835b0c5a05b4a9a5795970a59cc7b183f907f615a41e997352c5a2d441c997952f372d441c9977f8cb25dfabcac3c7007e1af4293887510b95e261e3972aae6f095c3f056d3ada618b2912cab927be2b2a7b1cb85074a1e3c7b197370aba1954a9497892f365e5421887a92f464894bd2c74b0e8a0f4cbaac2a92ea95e565c297372f1213e47b1878f236a197c32a962d2f2a0e94bd1cfff13f22f84b5b8b0caf2b54a4bca82b71f86184c72057a195861a2c570579f8d6e00fabcdd7370aba0f4cbc6979aaf3b0f44b9ac16d2e695e6e5c283d32e6e197c2ae87bb2c5a5e66393978aa147428c55f5225af2a48941e841e385ca078abcbc82d0e5e5d12bcac3d102d205b42e15793984e5e46bba8b0aaf1f1ae47ab8b9510f55e26b9b97890aba0f4cbc6c7452f1753344185789970a5cdc1e9865f09f246d421b849b07920f1cb169787807e3d6635e88111eb1) (ReplayFast.packedGroup 6 0x9040788b09292e20e44fd894527de5eec54653ef93f62514a4b8a89074e0dc419f52578f6a10bcb2a87d704aa18a4915c101005d09963bb86bf0c4e042c080925709e200bc1a780892ac25f3c3eb87f702c6056c078960900761d2c3a2878f106221fc9a082cb04ca10c4234853d17ae224c37f839d0bbe0a3415d922b151a2c3c5648a3f106e0e9cbd9522ba4562a2c5638a3d06e20e9c4d38b64a45720d44fd8a0113f225144ea8cc5306229e45428a7d27de28a2132c40d0f1e5c041328099093a128424d80e70dfe5dc4915883d13f62fac61396af2fce0ddc5408a7b25ba29f2bf3ca6514c64b7453456af90ae5a1cb4655618d7e00e401d874b0e8a3abc312882f0aba158c2b58883001e20743d3877b086a06d401695608eef02243a2834f0eee157421996af0d5234ccbf38b3b303260ce01f81052ffe00babf3c6a92fcd60c61d38cb2ad5f5abc1a78893305f21fc43e88132a3d5abe04487770aba585407887451062018c165878f001e0b84b57982d874e2a22bfcc8172a3d5fd619880e4afdf29f41d3932c8eef02243a58745069e1ddc35497ef0ad6220c80597f50c52147c01f57f5822200ac0978435093a126c37f57ef8eee1aa404487450c4a189cb80849d09361bfc0978cae8eef1ddc2b1840d2f871e3c584883513f62fac5858ac515c64b745595717955e2a9c69d8a90a01720bc7d795808eef02243a2840d0f1e09948058777167659c43da97169c1b2abc7068a48aee32c3c55b8ac914ea28fc2a3976f80ee33aab8bd131161220e44fd8c2715662b8c322976ead1b2af43228aa6ace35c04b1ad823007d1dde1a78089081a09943c7900b0e961d1444997150c4a18acbe286bd0eee39cc031887d005604bc846881d086a003c158849d09425a323bbc26516121e3c41a89fb184e1d2cb1a9671093a12843da877716155c5675797dd0d7a22023bbc6250c565f1433f80f12c420c5419880eb0eed59c6584878f2e0210d42f78b0b0f7e189431597c5005619fc90280f1291a0c54bb88776ac6b0da4a56cb0b2e0e2b8a805c7450f4e5c0421a862b005632be73988308eef525c41a89fb13f228144a28cc5115e5bc41e983a7195d099635c86252d065c02044c0892cce1ddc2ae856b10b610ec21c9673073e00ac24e900b30522244805803901121ddc415855d073e09943f0931b0ad6003c0d582412cce10ec21c84a110c60da48b18563069e1e3c35f97f10c521eec766932301e208d419394ad15162b1c51e82d5074e0cfc5b2893b128d52b61b98a88a3c333ac09588ac84cb0224b3387770ad61574b39839f087600ac21c849d201660a4007882f1056590c01c802d04ca00ec1a7840d0f1e1afc441881d0ef606d40db9634a0171ddc2ae843b005a00ac1cf856b10560224b33900b0fb61f84c1094e4a01702243bb855d073e599c2b5843b00560444314867f0f1e4784354900aa3c302243bb855d073e599c2b5843b00560444314867f0f1e402c04487770aba0e7cb33856b087600ac08886290cfe10e4250849d10c6216c8b185630a8a1af4439818b1d9a2ebc58491e1012e0c249bc51e18f1e20d44fd89f9198a2b142d2809d01ce5bc4b2c901c975f00fc7d6800e8eef0224b338777227e461424e849b10b62ebc44886ab23c2189a5d7c0892cce1ddc89f839f230a127487a806900763abc263886306d247f48da8145069e1e3c35f97f11eae189cbe1810b0fee1f4c0078a7110620644165899515162bc457d8ac70e160bd4498892b13aa2cfc3b587691ad207dc5bdc0a923fd26565bd88368eef0224b33878f0eee2654bfc8baf10c6216cb7b83690dd219fc46880692f8a131c8fe9497295a2c445399717199952b6b8a8f07ace22c32764c72f2fa52ebe4ca97f90112599c3c7843b08720e7c015849d0942189431597c5291a19fc352885b0dde039c5d78a8b16222b1c55a8a3d1b53151c7834baf975e2f846628ccd15962ae46d48a40932b1ddc0449667069e1e3c76487b9093a1284245899510c610b487a885b2dee0da48fe80692d7a04f4448839b24121ae44398289050a5f443ee9497295a2a2c539800f2a660e9c17a8c6d2c6152b67ba9533007e0ae441e81e913f627e46368b3f05ea0c84a568a64932b599c21d839f0056189431597c5291a19fc68380f10d7a1ae401f88130fbe218c12083690316039cbf78a8b15ca2b1c55a8a3d0a8e0e9c4ca57ef906a27e466289fb128a5bc4bf6c2d5074e0cfa764c7770112599c1a78f5b2fda5fd43e096f7093a122cbf797f10d991dde04496672f5e1ddc3538eaf0c565f14c17843b305a00ac764582faf6e1ba442d582d887610e4015802d093a12843d78e7302225234004885b10c61bbc1cd80e730570cd44fb47778112599cbd787770f721274bdb843b073e00ac764862aa0172c348059671877a2a22aadc81914791dde3bb80892cce590a3bbc0892cce5ebc1a786bd0d723abc31597c50eee218c87a885b026612742fb88731ce600fc21b87c12ab620c40ff802d1d9a099c19382b9044a580a3bbd6dd087610e401f802b005a1ebc40b8e7305923eb43bb4089869e1034b168089105615742b58d1f087610e4b39839f005600b424e87db0fc2608ca7298212ce260a635597eaace300ecb3888210d7e56e2c13c64515bd59c63fb85630aba15143c7880b2c9e)))) (q (q (ReplayFast.packedGroup 6 0x1ea4132818d10c6616cc1a83690f1e5c045848a89161a20d44fc8be1199a19fc31480f1106a54f44fd567196120994b38878f307a2c32b38cb092fda02243d48265031a216c431985b0e8a1e3c448886306d259c4c1ac43330b15f663fb8b38ace33d6cb8096710fb61f8435587f7048218a407898352fb15fb60448265031a218cc2d87450f1e5bd42198b09161a157442d886311225fb49fbc837106227e4c1c8be127ed616e3da842f30b347f4829d6e91619373eb848dcf20a535e6053902491a72a3c5838aff14ba42dc16a81f30e2635e4469583f950e2c14570911914715b26b648b10aeab0eb453c56d18bbe4dda7e8d6d11fa220d45818aa1156a2b1c3fc87131cc55b464fd89f917d62f8443494430ff22bf45608aaf25ba2b7aa21cb0515862b8496e8ab09ec73d8c58252db90da5d543fc9846831b4b6c0c6826501125b44c1f9442b0af27f441a58558a4211a2c1fc74b0e8a1e3cc1f87a9161a612e7ff89fdaf4a27f2c1fc78f16122c34b7485630b3657e419a883d13f22f84666867f2d72550c189813d0b1653caa21d6d130aa510ac0ec5630d4a1892a21c78f161a510cbf0c67f3039510eb809442af63223435286290dfa174cbf056b985c25ae2b68d8550e961e3cb6887a9307d5b46c2b843316125b445868dbf081a5ec4294853d0a265b842ef984b1069615eb808435005613d458496d1161a22346df96e90dfa1c0c31485f501b6038c7398312b0ab2c243d387b5161a5e943c78835140227e44ea985397c22ce49b75851a98e1c02c27c81b14e1613602e800eb09728044b88a9f14ae41fc51d4d7993aa35e2606c563181961265468a810c8a29eab27d0b72c9d611e1d68a84a5b7063401d8eaf04ca4b6c2ae913eb07f2c34b64983daf4a60d641a89f917c260c659c8a88adfb05acb7e5649ac922c42c0ed00119995bfe0b185c4ad932a2c1de96c8adfb058c31452db80763abc96d843509ea5bf285bd0b715715bf63c7888d053644fc2b196d196125984c0e56538a8a158c58488352c9e558656289f92f4a2f846bf8ae2a5b7126c01d8eaf081a1e3c89f888d0ac60a6cab0457d967215f4540418d84ca02243a587450f1e60c40c687a70f523d6c96d84330a7a594cb7f96f32dfa27e45f096d12f6219fc7ac56d1a2f22a0452f8a8f1eb20e041d99344aca74d0caa152db881a5c0421a96710fb613d43fb913f0a8a223414d964f1cd22c2214dc6ab0c52056c381418d84ca60c4044874b0e8a1e3c14d87bf2dea15742198f61031934460978e728dd75b4450e418da5b61bac23496530d9a383c9a18d1100b2017c01f983f183e0632688c55d05d200fc0d881ad2fa20aac1468d11005e17340478592b0170aac146565388d24b6c375855d1a665af42c996532ddb17348e685c4aca72c24b76981c8dd71574b29853d2f6220c49a1980b00b200fc2c986eb307d602e2ae82e9007e06c40d697d105560a34688802f011e5682bd8c88d307a177c37e52db8076602cc128d329ec3133496d429b811210c4132840d0f1e5ec4584829b0ac660d42668f60b06b0994044842f0f1e103421887b52f622c2414d983530621d2c3a296a526860c3c18a8335011a020c017803f04a2559ac22c5632d05604612d9566af63099404487b5111a1d143c797b10cfe1aac353984510624d0cc0896feb08b1874b1a52d9899a4b62b76cb0d2dda0eb4c21ca810d1629f2c20d80b2d7960fec118621028600bc12882c3051960f64468d330e0604bcbf0583b86ea4412b7ad701086a5bd43ed87e1304600ac004982100762082c1cc1331ce560c61ce955301121d14c188435306f4d0c7075831873a099444680890e8a10343c78431306255849a18e6eb06b158c01d980b0d76189ac18c089093612741ce87452f621c1c09c83a1050a1f8430e9340afdb594c355980b0c4d594e26686a70c49559e3ee908d2d655586584829b906a27ec5f5829b2ca532be5aa92dc853720f44fc8be12d6e0eb45468a8114f60f5c53e426581121d141a7826510c60a6cab395612f7604cc65750218e264082bddc6270c561af4757556785360224132886306d2216c3a297bb10e620c43ee82cb04822a2458483a71c86559abf3c3470682054407d57bb85360994431878f0c4e189407884f123fa2c24bd9c83d2d5f27ec4a28a8914e20e9c6de5687922e0922688c01f066608d214dc08904ca216c431874b069e10343c78545105e15742b1856b0536344499096550cfe1af443996dd175e5a1c21a87bf1d9a2c2441c89fb13f23314b8b8ceb00d250b4b7882d52d5e268438997719582364451b56af9586364451c5687881a1e3c24e84a10f6a10bc8fe8b09107a27ec4fc8beb167e02f419897ef2d325a1ab2ac8832fba18a2688c0890e961d141a792d70eee1f6c30e88828eef402c01f429b8112099461c85630aba15ac417854510c60da43a58745069e10343c786bf2ac2003c4419609053610d43df97011d9a1f84314824101e22c2441c89fb13f228144a28cc5115e1ddc688942d00d24fbe6758ab29a23495c53e8d11145d495e51d90371aa91ddebf68a80853700e4417874b0e8a495a132c0890e961d141a7877700721afcab0960904ca20bc2ae856b1106003c92b93ee84930d1c1a1829b04914fbe044874b0e8a10d43df97010056554c3f086292c76) (ReplayFast.packedGroup 6 0x614e44697b123b250b4034969127dd61063ed982310416026044834f1a0e4e1c64e920b0f7e1d2c16f8435005658ec1b484f50f1e6024584883513f652b661394acb0130d3c68387bf0e960b7c206878f0d52189431486ff0a8a04340c4942d2b2301a49f7d3ef1611482e3a582df085e4da4b8d835f18aa5d3c58a4d0785be13c41cf93690e960d7c62a971b021e2c5412996e48113103404490e511a6341cb33885b10c6222c9058ecd086e1edc3d58a7122f24dbe5418a4504262a12905c0891a0e234cb33885b107e218c8fe84f124161574be290f4a417341c46996670112218c1cc91fd09e2490c1cb885b1116210487284390f6e482c41897c530fe580a905c7ab0f6e2c343c7882b0a8a158c90596592cc2333450e8dcd12b60b549b74debaf522bb2683c8d321ca022468395911bd61eb4b5287ab230a10dc01584f924861eb42ae98210b162114b2389f69f1700f47c54debab22022468388d321ca60248c28437005600b427c855d3042172c312862b227e3e347cd86cd001209846f558218aba5f142c9580981121edc87295912d4a4394ac88d07301218bc585855d30826084b309841961a60a6c388cccb0131274683855d0b266024c4458218cfe5a0ac04cd07085a12742ae8593012600bc045848b2b22234c872980930423e24bea5821801e3e3484855918112341c2ee88d111a654d42ae95912fd74614be25591a1ca02243db90530112341c2ee88d10116157446997472c59482e3d598231c061f6ca7287e10ad65c8401d98209a0f341c04488d308721edcc454d078112234c21c87ab0f6e127421d802b22c60e7c68f90e52416564441586250c56341c6f58f9aab230e7cac856f59422282c6e69852ab2300b4015955330fa5642905c08911a610e43d587b7093a10ec016802b073e59cc68f90e5069e554c905959103520782905cd1f073e10ec016802b2aa60b24ac881e1034a068c00487e130525fac33c86a7057200fa469d0e501121d143d287b30f62008446996f50aba197c6ae8863086620c441f8841111647f41658593311204f402c8f61005e482c0078095308203b48488627013a29c458687f70cfe62645228a8503e637941d9989b9ba24cd2c4ccb39143a625e49d8d68adeb02243d887a50e961d14872878f210a3494b80802b2dea490c7378b0d15125e9459c8a1d312b2be4c48cdcd160260de6c096b9a06e2b12469c0890e8a439446996b9306e6242c49cdd31671624632a87b32d493a061d98e80b11f2ce450e893b204962365858b0d2f4a15f4c38d8711435290e6ec8a42ad735ae404487b33117439482958898aba5f14b0a8eaf310f00ecb5e5883819a212ac3bca6d30c2290ab5cc8d30aba02243d2874521ca5ae47019876adc314f401d85172dc161de2ae874b2c2a44fcbe298773072164cb66c845062d380ec118f611c055ae63a288d30aba5b34757851d2d7261de2ae97498e8a20c2b66c55d2e91234e04487b10f4a1d2c3a290e5210a3494b7a87b12e0234943a587450056490caa9959110621e943d887b30f1e158cb7488d2ab23490cb0983150ad65f12872c089069e564487287a50f56461421b8439005613e42ae92432f8a20c42c9877330ed564604488851aba216c42e84f91a3e2d441458745210943961a780892d9a56448729882b10b070c59558838aba461421b97a7005613e4a7386bf0d7a5f147cd803f0b2637ac4099877907e21f2872c0892d9a56443db9877081a2a2457c8aef14ae29c40e190e513dd61de2ae9877230a10dc3de802b09f2554c19492432f8a0c42c3bcb0b0f6e2a24c3b862f15f261bc52b587f835227dac3bc49d0aba51742c9986d9f125b7aac8c0892d9a15743a288310f665644c3b862f15122c2c57c8a5730da5d62c3bc0892d9a15743a287b310620d3cac887b130ee20fc2f285cb10fe19fc93858778aba164c5448b0b00d20b2c1b88af914ae29c417a892b167e6182c3ac813007d5b361a78089081a1e3cc3b8d1f087610e41cf9163093a1edc7ab98752d9a2accc3f8af315fa296c5648a750e16070cc40c547139161febac8a11131a367456256cdaaa600ac921802d2d9a20acbe2831503524c52b66c02d106215acb66987d83c206943f0962cb0ef103404487b10e8a3494b80874b210a00ac92188310ad65b342a2987730fa15dc559587d931a61ee508975ab0f35c9c5575877869e0224c3ac18d30bd5a36b468ac8b0bf2accc13cb0b2f7b19145715727b04e2bf2b66c02b2aa6584e18a830f0656025a921c82f0c5644fc739418d9112490a044c089031a617c32f8d250f6a584c32c96a50cb25db2b09c089031a617c32f8d250f6a1e9c317874b081a1e3cb66961315162bec52c8ab5158e50fec30943f1271584e5a8865f0c5e5c9c41a89f9167e584ca4b97ef27be2abcbde8a48ac270e5cb09806913f627e45f58b3f0afe2abcc308a48b0e727ecc38cc2704c95fe6449887f2ff221f2c37cc3d30db284449d9860b0d7527461e4feb951a2c4c5648ae70d163faac34ca8b30cf34c461e586588d2170ac31ce4b2e4d617ec2f8b08b0c307cc763585f831a1e3cc2d585d9eae3bac2918468b0b718bc41a985993f6309cbf6583586e20e0452f57ed84ca2c2ab38c857151a2b2451f8d6b85aa35aa92cd259131130a66148265987a2a220c6c0892ce2)) (q (ReplayFast.packedGroup 6 0x158c417854510560634b2a829b107e21040c5961f19462b125f6d14317da510a651c7b10f662be454f8a5707b228ea24cc71315f10a6e43f887d0d7a3ebc40e42258f4a1eac21c422381121574111839f0ad65e1424c82230f76022414d855d22c60e7cb39856b01b60d3c0078ca32c8619e4746979f0fa200fc78882251d97087415c4ca3881a036c417856b0446158c24c80890536003c3dd886306d2157421d802b013210e424e839f10560d3c3c78c392d0259540c58ecb036a06dc1148f4f14e23b546514ecb8f761e3c1108f4f14e25a2c651cab5158e28f416691f08beb5b4c52d44998aba088c21d802d22c60e7cb3984390112036c3d781e70536218c24c85f52c851df691d803e8eef070c76a45f59d1a15ac415800f0eee1a9c76544998aba10ec01680db08721ebc0f39163073e15ac044834f2fe217d4007429b844615741cf856b1fa20222111c56b001e0a6c3be80890aba088c24e97010ac617bc74684990e9615ac06d834f0f1e3a642fa96dd0ac615742f78b090ac62b1441a89f9198a2f8462f854519461fdc538979f087e168c5858f05961a219c13c4ca3961a276ea8c886a853715ac00780890e96088c24e855d09325c042b185ef1d1a1574b8080891d32328a111c56b001e088c3be855d0f4e10d427a802b2e021d2c4178089069e103474c85f5053615742a289da9d973b2c417882b0c52149c1aa96389d9720bc415877b0a4a06d41aa86288beb20bc41596550bea3c3ca9f96268efb15ac007808910c615743d3843509ea5c043a5856b105e20ac1a78e990bea590c74696dd0d4e18a41aa81b50efa1decbcf45f5905e20acb408367036a187c3bd888284471d2c2b585f50446003c2ae970101123a64746843509ea328e2b1846b0f1e1efc3e8979f0fee2c2441a8a0113aa2c0457c8ac50e2640dc3b442238aba088c2a2840d13b71e3cb2842238aba17d421a84f50ac611acb80874b0ad602241118c391d1a1efcbc286792f3e003c3e8c82f105661c2111c56b001e17d43a5855d2e02022474c886306d2036c2b5843500560264417882b069e10343c787bf2c865954b40818b06ce06d430f81e90442088c44180ef0fee2c2441a89fb14022fac4ea8a7116025a5c5578ca3146d17d62ae8089085e55343a28089069e1e3c765856b001e158c2068f052c9e59b42fa8e992ca517d620685632c9e20bc25886230bea0d841b38fa906d2090458497a5106a27ec7b189db0e261f42782c82f2b72187430f8e9906c25a041b34ecb8ad6003c217882f0e961d14044834f0f1e3b2c78286a70d56187c5c3803e9e0b126c044962b0df93b2e41786a911061fdc2fa8e990c52041c0178253036a07a4584883714022754580969715f117d641797dd0c46038e12f836681b702241a782df01b6038c27c858d2a524da4782971a81c7036c2ae808905be17d468380e3093a162c4229185062620c49c381a9001d038e06d855d0b260224683834f01c646147654aed87662bb2765c55d0b26022c0078c9d2c65341e16f97488beb022406d85f5093a162c7659185270e1ee4007855d1a0d3b2e3a58e8188665c6a2fac0db0aba164c04485f50116003c683c2df2c8d17d604480db0aba0d3c2fa4cdb85be1cac0e681fd2c4d038e045809305be038a2fac5930bea022c04982df0f72038e21680e28beb022c04982df0866038e9b4802f2e9e0d7a06dc089069e036c27c8d1f1a4a4da462a810f2415036e1a780891a0e0b7c64e93871d02127424c84390e8a39bc66d87a50bde17d474691cf111a003c16f80db0e061a9cbfc40db81b6038cacf4cdb81120b7c1a78d071d02127421c87451cde4e1c21a802b0e96327476585ef0f66584cac8883106d25604b598cda9d973a0424e84390e9602241a78d07270e0b7c9f788450bd63b2a9f7c34f0112341c740849d08721d2c3a28499081a60742fa846b270e0b7c3c787bf285a01a4bc2800f1d1a4fbc33c979f30e300fc0fd9626a7df1aa4312854527dd60263228ab0acab043435f9654aff30b7c39598089ec73d8c581549b9582292ca4d8ac2afc32abc524949b15613a06044834f1a0e3a0464e93871fa358cc0074e8d821a1aac3144e8181120d3c6839387193a0b7c3a2874b1d1a1e943d987b1210a00ac27a961306d23f44bf097851062336e2b18ac516162c34bd28e812a2635fc66d9706afc30b7c41895912b025aceb4096b303695a061aa82592caa5a04a8e56b3840e06ac7d783670c3e220aac8d3872f093f469c382df031a6074bc295911fa218aaac8d81d08d6063433c979f05be56443558e8103d2589cac05591831a60749c382df0c523f461aa8e8103d25aca740c78f161a5e947408ce5143a37346ba8af89d032a7457b8ac308923a02746c089069e32747e88d072ff21e3c58697e10f4e2c349c3874b086a13d43a282df081a1e3c31286290a8a56040868b09106a27e45f096dd1d1a149c3be81b506aa564418a56dd8ac61d2c3a296dd0eed5ec6ac08cbc85371d2c446874501124e1cbd886fd05361a9cb6e87771061589eb13803e8eef1ddc5d757f9aff2473e35491cf0c525324c29c10d007d602601f825906ce187c4184fd1811232743a5834f1a0e4e1c16f840d0f1e482c3df8435005613d4c0498532f0a2c34bd28b091fa2158c312867f1bf93f4658696611fa1) (q (ReplayFast.packedGroup 6 0x4c84078818d0a760fec35c800d0e9610ac3d287b32e9225245855539b0be09924a4c2cb05d25c0c420832b15662a241d3894884cf5fc411183fb07fe3954b90834f2c5a627c1fd8569001a002c3d987a50cf218ac7cd802904ce0b24a9c589f8cfe622cc3e98918d6e1aec01f57958d765e52c45c525103d609635393eeafe3609411183fb0ad218ac083913f0cfe0ffc72a9721069e4814c4586bd0d7200fcbf89890b13b391c5385891b12258b2c4acaa3156e296c5798ae7215e28fac48c74b084a1ecc2149749004200bc16f835306ba0a34155887d107e21049bc8da489331264906588bb04a088c1fd85690cfe0ffc72a97212fe258b43c787a50f665d2458682df199a287450d8dcd184e5c24571987f94e20e04b835809b0122b82c3ec3ff07f20034b6a8b0d2d022874b16878f084a6252c38cab3158a206451d582584460fec1ff8e55069e5c84c1298378f6658b2c12c56907f644fc353803f031a18ac083867f2c5a604600687a5085219e45868205005e333412782b905122c2c1af82df2e515fc6215962cae43088c1fd85692e421892b3cd7f10b793faeb3b88351fd627e45f097b9302259e43f29640b0235ea43f29772afe3174c05b572184460fec2b4800b2fe25c84315913f2d895fe61d38a82a5b74b6c4344ab5956a398c56357f1ae42088c1ff83fb0ad218acba7d74f10c5552643184272a913d867b08a9cae43088c1fd83ff1caa58d435c86a92e4258b2be1d7e90f815eae0539412ae9f0d4c4185721881a10acbe1566b854e0a32b26d36906bd58d63c79824aa73081415c4f6195622bdc5618ecb8a8e34ea73ac24f1d960a3272ac569227e3d84b1a4da594e22b14559985f1b4a28ea111ce550446022473a95392c9a189431396ef2ca62e0c75783552c8e0e4c145803d2c5a1d14b35564daa720da473a8e550446022406d834f0cfe41d49c3862b227e041c1a983552c9a216c44288312e921c240079647035e19e4b9086b7007e0ae415d8b0d2f4a21a451188af2a320f72b90c393005e10343c7972108721edc57c8f632f4a2bb4559949b0a8e21a450e89991b9a256c845831928015c8621696d396022be458697a510d228746e69836ac9b022411195391cea41d431583532e9258b2a9cce75044602241a7964d2dde594c1729538ac9b5934172835f2cdb06cc4184e7584460224b368e7516d2189431392c31706043414584cd001e1cbcc084e75869e0224b69962b069e0224b6982231cea54fab36c089069e3bd4b369724adbb2084b9087a523095a2e1ae87e0acdb0d3c0448ef52d1658aa7b5c7e106ba20c272ace55044602241a78f6b2da65b74b368e752c555b761a780891caa3dacb69962b1caa0d3c0448f6b2d165b4e74c862101c539d641686211ce93bd61728ef4acdb59b4278964facda188407191f106ce095c12e802f027a003cb27970ead676104b45c62123e20d82b36c62b2cab0d543f040e385ca038ab27c16b00cd559e35f82e7021e4a84b874f6b9caa088c044834f16d2189431392c3099a095c7b594cb06bd3dae12b810d16d22e0c1458f6b2acd556ea66835e9e9f07ec15c4e55acaa58b4431808904460d3c06d8e552caa593cb368f4f20ea18ac08387b9227e58b41c9802f085a0d541b484a1093a19e43dd840d2c86002404c867f0f1e1a9c352803f03f6588415c822f2d320624aad5681af4a21a2b36c08904465eec083810d2c9e0b9400496551caa036c1a7840d0f1e1ee424e84a109163d5c7a7867f0d7a1aa401f825906be0da4b168393005e062c21680992ab7588453880e72d162ad4aad8ac69e9f0b947a79652acab02241118745288e593ab29c6250c4e13c4083802e9e0b0b943c78fd103d22c24b2e8837140227e462f89d517c23c14b28d7a519c93c1657f8a77160e2c4c7829696ac9f022411196ef2c9b41d4b15d387001d3956044834f1caa3d6c91d962b05ca097cb22c03f2c7304341b3562b9caa022439382232a7f003ca21c2e710614fbe355803ea41732f48f8c2e7001d46e659685532371395611180891caa58540879163001d473e29085250f19458e39594469e9f094c1af83932c59395672a82230112036c21d8439073e458c01687af270e44fc31281e71e9e003cb22914385ca1cacb138201007d3d3e35e8f4f105a0a6a7a7c00f0e56589c3bd8bae9cab088c04487451caa3d3cb0a4fd184a606d27a7c10f053539563d3808904461d14b8093870537532c4184223811215742b5829b073e5e1414d855d0876036c11184390f6e128424e802b073e08942b58563081a39547a7885b1082222c8a196fd2d323f428a1c099031603bc7e8caf91ec65e94b308869143a2634bd54f6395ea29741098a769e9f0a6cb164e5584460a6c6af962c85371574111856b01121ec4b8097851056088c2ae874b210a00ac2b182250f625c043d9856b0a8a022406d878f0536216c442883f1082222c58080991e9e062cb0f8ca315f2624450e951925d9328e57f8a5d154a2b2c1ec8a40853720ac111855d0e96421427a802d0056158c11287b108d65c0404480db069e1e3cabf829b0cf2158c2a28ca3160239547a7c10d1e9e18a272ac5450ac62be4586882f105639547a7c67f2cbd3956b26962703d2598472a4ca3905e20ac746979f2c4e0e8c787429b8aba15ac04c87b10e96) (ReplayFast.packedGroup 6 0x611601d981182ba543a245c2230932036c469856907f609dc3d9800b0e8a18bc3c7862d026a044401d9841161a373c13297a52de909de1118c010c5e10343c7926f0446036c46983fb091619942b484990c5a523413b51e7877a479abfaca87151e353c542576180425fd2245c0db11a60fe41fd8c010932088c317848b29ee5b262069760a307292c5608ac303e65a5a683d8632305122e06d88d307f615a424c862d0446300421283f90c5e10343c78d07164e1fdc245918330c661a45884d078c5a18bc206848b2306618cb64448b826a52342e240db8e961d146008499044613e41a78d0701b61ec4842818d10fe5c042b488852f45036e1a7822301b62d44bc384992f2a186c2455787905e18648f1448b89161094872c499310218b2245c0db04462d4468386590e961d14600849909f218bc1a7840d0f1e10d43df856907f249bcb80862d021a09ac1c98bd71cde027444182cb05be0d743fb828d05760b0c01f84fd16122acc57c8ae314e220ec4fd8a0113f2281463689d5167e22bc8438eff238e2ec485440db9a0e3004111840d0f1e5e1c24e848b084a3d5c06d862f21c95e1e683874b1802126411184f90c5e0d3c206878f2e0210d43df800b0ad20fe431681350cfa5c7c872936905be58eab8fcf3b0de23d5a683c74b0e8a300424c822309f2341c3d987b1210a0084b80800b0ad20fe43168135021a00bcb9b97792e3e19641c9818b10ba20fc420970526f249c2651d0b7194549c6b309270aef34da416f9612ae3f18bcb85cb0b2eea282c5f096e1aca22c32683c2232f36126411184f9069e341c017810702820d8441782e505ce5c7a9b1c4cf001d341e1118d07084a036c60084990c5e10343c7984521cb2c24bbc91829a0f088c60084f92e0210d43a297370ad2341c317878f16165dd48728a112f4a317cb8550e58f1e5dd45088a0b18be2f844ed970a9e0b07cc5244c018932088c317834f0f1e15742c386610b1a54a432f8f05302221fc44188410fee62149b190e500160fec1ff84230c5a20c43de80f1291a0444165803b0072056c40e80e91696007c120828505020a0c18b823503d22c2c6008af92802600c4e84c0194d62a0cba18c012fad4d8e24c822309f262148da9811069e197ca94855d313e126c21196e12c5a04349b19786b13f46149c2862d1ed73dacb16589d925e513ac4ac1d70625604624c8223310a197c330855d3022022400583fb07fe18b4088803b308258b2c08c223310a197c1a7962d2a52604412b8b4ab10b088ca94855d09320d3c21580892f2a6206087800f05ca5d22b26d71b05be0a0cb26587d8e163302782cf05044612641a786550cbe56e2782c2230cbe0d3c78287b908460224c08962cb04b07ecc065811aa525b4c416872f2efa478a782c2230cbe54a42ae8499069e1d143a5842b0112036cb698f052efa5e52b69d6d32e6d5e56316826723c60b9cb7256d38c365b82b1ac7a50f5610f27c1c2850fc11266b1a82230c2619fc27c878f09321ae435b8f832f2a1ec43db87ab27125b4abcacf8309321adc35c96350446184c33f84f90f1e10f43a287a50f665b4ec20965cacf72dccc30565d94ae2be40f9965ca87f34e4c4e4f83844618541a795291f06108cc084f838446197cb1a84990c2613e4c4a91b5270a627cbca4bed94ae2c2c5778a890c2362145384499ac6a088c30884f9287e12645a8888510ba0e4c872800b001a0ffcb984499a87e1afc35e82230c2613e4b3d84992712627c01f4499844613e41a79635287e0634b3d867d028204fc35f86bd0c261844317840d0f1e1d143a587a50f661ec4ba490850016003401f98231f062c2c16582e9062e0cac5598ac504ca2fb42a384989f07008409d813f0cfe4cac16f82b11f0621f441f80e71b4959eea1f9895044654a435f86bd0c2600fcc00962caa6b5cdcb16543fac6a088c30a84f90c5e0d3c206878f2a6a2d4432c865f304a3e2c00683ff2da610f43db87ab205a59ec13482c72d4a47f414681b715f25e345658ab914ba50fc547578dacb237ac5599881293559eeb2c867f0f1e478c62382cb15f23d8c5768ab32936151c811967b13915b4e11195352c6a1e9433f87b10f1e19645a8982507fe3e2c81696d2aa6b58d4111867f09f25e34a9a8f8b314610ec9c4843d0f563e34816987cb1475e34b1682232a52609433f862f1696095cc50cb0d30522c2ac12c2230c2a0d3cc085535af1a088c309953507fe6094c4fd8232c595e36b1a82230c2619fc27c87450f4a1ec4bc68f8d1f161f6cc4a987d086962561118615069e10aca949811adc20222bc6d6350f621e943a282230c2619fc27c862f069e195432d86a70d5610d4c20803f161a5a0450d8c272f1a5fb2bf8c28505715e363d99810ae0729e45239861153558d6b8186b92c695db615882ad0f195c0e11197030c5e5c86206878f24dd2e061c98b80ae075c84b81822308565cfab99d76d2e655c86b8182230c260ffcc1192d9007e1afc59387f70cfe1e3c5868dfd16115c0e111834f011213e430897032f1a10eab81c6152a525b8613391f123c5099e172825306cd088e111800b0ad20fec1ff853b04ce18927cdc5dd2dc21bfa4a4d89514e914ee431862b227e20c41a9932084cf088c1fd83ff1caa5c841a797f104ce58b435e86bf0ad25eec0058f9b025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ae38b916aa20307c488044838902120c2718532ab2305e445e54578aba1954b684b1187662c429a7d5291a654b665518a910c8a2a5a8e0d70f16d13d8eb9983669b7f3d8cb654a5981124b6452c87210eaa593c57d8b5110c60e540178b03898e564257dc72105165d9cb698862956b4d3c42d4a59961a2c2452c92d90f1e2ad4bc09642956b19646df8b692a412966bd292d901121e3c3aa945715f62c0c3898a590f6a073c0ec8aa116a2216cb218863072a00bc8e0800f0ad62da4aea867f0d4a2ad252cd45716062bec96c80890eaa1e3c52c96fb2f41515e96c80890eaa515c0e781d916a2216cb218863072a00bc8e0800f310b0b9cbc6c56b106147062b4978d09861bb48e05457a5b202243aa96fb2f4a19e43c787bf137a62140e981a316a2590c4318395059200bc41b853913f213ec5f084bf28ae5c72c42c7552df6077c14597a3aefe218abd0ca731d1307cc74482cd16e648e2b31cbe11896598c97697a0ae3b0b941b382b930a54e76173939cadf732740ee8b50ac9f15a4c4052d9af461c84b7d92d92c9e5aceb58971cac9f4b64c2084cf0c42187430984c701c6593cb5956fbaf461c84b7d85690ad65e1426686232b02097c07187dd2d622082b7dc0892f46420439098812df65e14c4284c7099a097c0e987dd258600bc41096b126555bee173810f2e822da431697672d62131c266802f2df600fac42c089001e6206267840b0fb6148cc2058699d32097c0da84cd0fba0ad441057a3af462c32c31d5290b2d341e16f810f1a0e2da2c25c45508155e8e3c7984aaf3715a4bc6c6270c4a041c261802eaec707643aa5741821e2da48f183610c5a54a4b1a814109e619f2b9ec723001d5cce083834ea3d347a41b357218aba54a42cb93270b1d114e229800eae3f02243aa42238eaa26f411181deadf705a409f8066adeb1fdc84856c9905e0d9ab39d6b11e3558d632b9762aa6b171405985f8a91f4fd42e253898caa163a98ec38710ad43962c78597012217da800c805118d3fae16f855d0012043c5b4808b1a0e19747ccc1dd2e353dae8f195289ec713240074deb899200fa6e7c02d291d341e31684f326d2300662a8365169f0abc1314913859a234e0f9891289335484418434f85160e8a13bc5630c5a043c129824f001e117c245422385160d8a044c22309f2036c04487a5093258d432f834f04ee10eeb04962c84ef036c044822309f258d43d2849904ee46d4abd86550cbe18bcb3098a0858f1e94b16427781b6022411184f92c6a15743d287ab270a461424c862d0cbe3daa044c499044613e4317840d0f1e09dc32f80892cce10f42b4968324dd02260448499069e036c43f82770446216432f8b512c12220cbee881529921d2c3d387a91a4a0b1c006848b263909de1a780db09320224b0488832fba20543bc887f2992088c317843b04ee53dcb648655112509de2458d1f0aba09da245c56904ef00fc086862c8113036c11182770cbe13e4469843d0f5e1964245808907f219942b4849907f618b4a46800b02223034317840d0f1e5cca469c22304ee197c32c80db091602241fc86650ad212641fd862d291a002c0888c0d0c5e10343c787a92e65122e111979b04ef126411184f90c5e1e3c21d91b504ee0224005856907f618b409a948d022230342458b270fee5c8432a8b0d200215f2245c4f9236a15a41fd862d026a52340058111181a18bc3c797210caa3fac7cc4277844612641a782770aba54a446982770aba036c24c8223087654a4316810f2a6a0ffc8e442778876088c27c827688771264111834f08761574a94842b0112122c469c61b2f29122e21d842b01121574872443b81b61e9c24c822309f218bc206878f2e0210d4005856907f218b409a867d087652340888c0d2e7910ee2b4862d021a49bc2de85d3129d036e24c834f0916234c5a7848b11a61264600822309f2036c21e843b0ad25a0c3db839f0c5a19643328b51001a002c9c4862f081a1e3c6838111007600e4c2082c704d25a948fe8831051a0b2c0db8dcf2cb21d0c4e188ff2f1a42da6e7cdeb15e9341e24c8c01044613e406d843d087615a4469968309161edc1cf8b51271218bc206878f2e6e596441882cb05be2be47b18ab315da526c2a396fa91a7300406d822309f210f424e91b50c5e10343c788d31eae49ba469cc0101b60e7c11184f9087615a424c848b0cca10f424e91b50c5e10343c788d32e8249ba469cc0101b60e7c11184f9087615a424c848b0c5a2d44b399389236a0d3c1c99737021a1eec33c8527007e0b0c73a448b844613e460080db087615a424c834f11a6122c0c6947a8917122c600822309f2036c21e88d30f6e10ec2b4800b27120e7c24c862f0f1e51ec316865b022200ecc208f991b9e5e94b7a8b8491a7300406d822309f210ec2b491b5093218bc1a7840d0f1e51ec469971f09165cf2469c22309f2300406d843b0ad21264a3d865b073e18b4005843d093a4e248da862f081a122c0889741007661043c78d072ced122e11184f91802036c13bc43b0ad21264a3d865b005e0e7c9c4953481b712641a7827709162d3c111848b01b6234c24c856904ee19941fd862d09f21ecc005811100720b1c006803b16a21d2c3a2984104d25cc4146448b84ee036c46983fb0ad2300424c822309f20d3c245818d2f45) (ReplayFast.packedGroup 6 0x649612b939cb247552c42e5733855a06ac104414d96120534b9958578bc6163a0a6c14d16115076aa593c58cc6216a860c55d283942c61458289046905369e290c130ae053452c87b90f1e29c441b89fb13f2317c4a28be101b642c4b21591b898e552a858c3693236552c5449919075a0b3c6668343105619fc858577f86d62a229e2c14d10c64306c2b814d0f1e197c5a8977f06d20e4c57c8a7115662a243858835075a0b3c4fd89f9140a15cc4d08be1115e06f486093c531dd5dfebbf814cb23b0a9416187dd0fc2147c4105919875a0dac1678f2cb0af615c584576983ae5da2c2bc14d32321e3cc2b8a590f7264740a659218056630ac8fc4bf098611bac8ec6590112218c32c91fd323714e4c5a5919912262cea6e885ab16334148cb414d829a2c329c4d263089a2cc419050018aba043c1739000a5c754a42c749ad8dfe126c9c44653804e26b4329450d84be06d20a6ca5916121ee40a698b115de2be4585878f15c662cc538883713f628044fc8c5f0a1a309c3f789d517c209e464f87f11e6e504497158b38f1e20d4238878f0a1a62cc06d8f3d147562c60a68a5916122be4577878f15662c2c571883513f627e42868be1193e62c20a6ca590f72053406d9388b16321a4436880531622c2ac8bcc5f076609e2c8ac38114e1053657c8a59029a2bbac89c13702720c420a6cb090f1e20d42fd878f14b21eec58486cf029a2aca776ceed268505364fc8be1041633340a68b0ab22328a461e8a3eb21f07d444b590d809201f2c85c5e326ed642645d960ba0c2582c44b58bb83c206a40d294c092ff22ec44d88c712fe05dcc5d4fd185ca3f42c83c347075603eac82c25d2739640e1728364b2031d0c5f38df4b1ff0abc1b058fd859e23fac7ac6272f4e63d26cac6251b2a18a2c7dc24f06bd63e64d098f792720c72c7ad13924bd5026a0489fa8ae7271463685731341510e6dc9442b1e72d44309861531e30e4c12b9737105a0d92923c9c51342491c3a158ef86d60f72c76ca7d059e2992c75ca81059e29a2af2c27d1fcd464e0788dbca05f049c14a45a9889218bca94826b199a287450d8a211332373461389bb232616a442b86db100a0524817557388923eca8c6c50f0a0a5312873c64f2319400604295e49ff3106c38587ef0c8a1fc48738ff91422282c4e3898d1b9a250c80050e788361c2c50e8a1b138e26346e6894520032e842bb81c70a96064c0ca940110ce1444ab9815321cd358e2bf857700f2358a7fcc68f0d22463c7fc88bb200221aac74c55d0b1d639e0c296bcb1cb0e340eb82df061d439e413854d038e064c0ca940110ce20141a483411182047c87358e3aa524d3c31284c7162a497aa0dc1b7283556f6006872d2b7963860e582550519637e3179758b1bb020ca1658db987a2a12c6ccc3d14f5635e61e8a78ae83131c74c54af85ce5d04a57803ea983530426387e0a9830b7ca60802e8dbb20ac30b97368a031b6444d850112fe1b72c6ac2cd12b5634e3968e94af075e0c3ef58d181124e22c67c563021e0b9cba08c3506ce633635d98cb84ba00fac64c72f1f51631e1739740b15f0ed4c574531804e226c4c285309b13200c22787688a632cb42988d888dbb2cb429881770db9631649c9860ab0b54a4ac2584b8e5a133cc2556a1aa521574b8780932d4162ce6bd8db713f2280c6fe864b0c922f844dd8803100a62cab51cd33275e520492f97cf2d454e563178b510af21b6c36c826b272958a6c5f8f3f2c51630e8fe8862b1671fc4c594ff9a31e3fe2c60d36905be62fe1b0835f020e62b2c5eca03137605fca01450d93f628044fc8c270fde27545f094110fe262e20a6c83713f22f8450089d52822281445789fb0fde309c9ee87f10a1a230c44d8c5912522cb4160814d07c562ee29886e093c71cb44f158b98d1e1a44596889b0c960e1442b41f183e22014a0058ad84ae00ba9f8ca05115e27ec613838527e2215a286c70b13f61fbc4fc8be114022754a088c2717d6219c0ac87690a1a62b435058b796a24b0ac5ac4c709f54ece15f93b2b167009c44d8985165a14c496a86dea71315742ed93889f23226c4a68f90a83f0a0ca0f58b1984e1fc43f798afa7ba4b8ac56c69f165a226c327924d10ad62ae06d8f3cb15304bc0c458a7a4be178c89c441f92ce107ac52c09d018d5fd657c8d7516015e8e416875494b3296458654818116497a9fbd8a7314934be207948094b32c2406d8d2f2fea1c843aa964f14b21e3cbd181cf03b253945a8886310b622445a8800f0ad653449fb57a381b634bcbfa87210eaa2964bd196e9314f0a2c39081d523fa131ca7258a583ba628e5a88862b1432ce452f57f596122964bd2878f1a0a2ce4bfa589f80761aac203583d90c6131c8fe4d2f9a5e2c3288dc721310134be6978b089e7b178c58c4d2f9e7a296406d878f151220d4c1e89f917c234bc66688670fee0b544fc8b3f13f62514390964f0eaa1f743ed81dd03aa090426383492b02003c01780f105c6021c88d8066b0c71c543b44b198aba2c62bd0c5c5092616fabc0c1cf0ea95b4e63696d29e7b5ccc52c878f2f02525c3908835077a29c45858c5f06ee3cb271ac4491c6a3cf2bc0ca5915115cce3c79856ae1f15740499862890722944c28482ada72c8c5d44f2d928e28741a08f2d10d55b2e1bb82cf0681)) (q (ReplayFast.packedGroup 6 0x1e3ca9a883532e766444fd5763a9f25fb49d385c4996732cc5854e77951239dc41a89fb2b6b5b4c53855358caa6512659c49101b60534441969b196654d4ada85692f0156d60b2849101b60ee431397632c6954d6248969b196631e4a9a882f07960abcac081cf036954d6248969b1966036c1d2878f151239dcada4cb389220ee41d298050f1e20ac3918725151256d465981652e3218b432b84d299671c8c41683a505aa32cc26986572aa65efa659c82b2a6a18b450580f1128632caadacd0314e20dc44a38a1110ae56d4b4f5805b2e644c40a699af10260ee42488721332e036c3c7803f300a15a42b5800f0eaa07542b4856b001e204c390878f0eaa06dc98d81d30fc258d42638623005e060c41e839d13f6050c6368069292e0bdc53858058e4220c4a6890810506069c0ee8b4b001e042c313862f300966f6316960d2ff55346b1a94d10c4965ce1dc84910e42036ccdb9635275e65ccbc0c56b2f02003acd7c14d0922036ccd75973829a0ee424880db336e58d4cb9862529a261d4cd7597381b600f44089972b3771c4cc7e59ad984e617cbac54f98a4653e2cbcc83532fe2a22c71c45529f95fb602e8e790c5a13cc313556b8eaa0754bac5535905620b43a3862d0c4a5af4317885706d20c54bac43b9877266b40a6953528d656e2a9ac78f2a6a20d44fd8c272fd954d601d80db0f1e616cca2510f8be655aa1dcd9ad0fee443c57e84912a6a1ed452d878f106a28044ea81ed13f22cfc0a68811102600fc0a28a8d01b6638c56482d503e62d0c190876f07722dea887d10f092254d43da99ad029a204c408872101b61e3c41a89fb184e00fc3aa931b169666ec2b5800f03aa5d64c2496d332f166ee4189341034e003c0ef810b1b9e189acdcd3af1b9e56f2c71c7210ac6612cbd08831007e02d4b50ce49001d443e24895350f6a66b40a6881310221c843fb80db0f1e6174b508ac915fa2a34573803f14b6051416a81f3107a28044fc89d5167e33146ec83211f8a208c05483b9221d5a860a6849101b61c84cd688132a6a1e3c41a89fb184e1d5498d87e1098e638c0ee96a0b1c71574bac862f21e6629c69958df85062d2ac2ec55d30961724bd094450b2a3b0c9a1803f0166017c04a5535892266b458580db029a204440987bf31c666dca9a846d13c61e3c41a89fb184e1c8401f875503b6073c007856b0216637c3135535829a158c01f98092b7a11a4a9a985cb1c71574c7199b783b24202887c7150e2e22648ff910f0b4565fecbf8af8b36b11647ab59b3905a1d1c18759b181e20d22bf6d85f2fd965ce3909972b0675f44c19800eb35f65d444159ad9d560532cd5c1d5001d65fe5628b0132fe295acd4d52921020a0c3ee4269a1021d54134828c8923124458559a1b34221facd3c44f089a538acd2c36b1329666e3179976b32f20447ae4491892205343c7887f10f66684ccb883533362be2ccbc14d092221fc43d82b70f1e668c01f8165332e34cacd1c8112c59668615b856330122e54a7c803e8923124458554e385aa538a248c49115f116463ee82850741124644985910f1e1244ccd8834b33f4de4ccec15f02d203b2ccdc9fb15de66663859995b3222a22248c7b9029a1e3c2b185cf2f423d5c2489995332f18bc61459958c4e1bfca4681872399664e2b1862702c65e82cc8d6912039663e40e88829b0f1974330855d0b9226b6bd08f57291a11546c345918f72224c32a8c050bb616440ad89ac8b23036c2c857cf8c4a131c69993af2f9e5bdeb7b99449ea7158c22c8f528b23157432a8c050bb65af42c8598d956e2b2469e8a74b3171c4ccc4d86116e6535acc3c3cb1dd566161e49983801e631e2b598c6ae4f2abcb9398dab3030774a9490e4b2ff1c4c2cf49b382ae26cacbec15f079565ee279862caf7f20ac3a397bf0c4d65e6531864514d165de699925f02ca5af2134c72504d165d639096b132e71f7498d8754b2e30b9c7b5596f8e16191442b8a11138e1fbc5058943131a106c5d085770afe1fc4413854b06860d0408e81953211448e1b88945224549565588ac3106a4954543596d85b664222cfc9f9167e28044ea89fb03e60b542cf596b8ff61db4cb4c2d5134215442a98b7916621a3476c590f8aa2154cc87596796a23272cb2c0ab23fd658e1c082cd1351655ecab8a989ed718547b559618016134acafcdcf1a0d657622c944329f9656e3b6831911fd4b1696281c6b2b32b9c564994d147d655e5758aad1d962afacaaca8514fa29e4b428d3ab2a7002c00684091cb165466f584d2b29f0b541a151b998da0b3c1b58fcd13424b3c8dc58098d7205a40b299490c5958f65c2963d0fca6022ca6c17f2611652e1b582cf13516526bd0948eb28f632400759458aba189cb5e8596b287095cc9f54878702521a72ac72d099e3952ca0cba907a53a4e415810f1d264e7274dc72f0fba1f6c0d88e9ab27f1f744168366ae1f00a4b87593d85fe3e1ab50d6a1005d635e4fc8b3f06454b6655192d931ad64ee35c887a93c715a44f1593995925a3461e8a7cb26f1afcb8c59358162003ac99c5f3094d64c604790c0b25f2d2c0074b4580e22d120a6c14d16192966be2925e829b29640a68aee92af255c976592d904e421ac94c593325263a2c95c3b11c6164a689c9614971309045c459278ac6189cbd0805d2641) (q (ReplayFast.packedGroup 6 0xee413792910092036c13497630f1e2d4433181d90eaa20b439184a30c5a03c4b5e95632f65128e28f84d284d30ee40a6826f252201244d68269225a1efc2518d42988b311443144a38c4e03c444183a529725c4425157bf95f25656c308a56aa6b2bdcc308a5489471e3c41884a32f7d350e31380db0f1e452441e8d4313f152d6431875505160e6a6a1c6270c4a220ca5c969b296a20c40318e7305d200ac6a154b58e1254d4544512d829a09a41dc86272522012444180db0f1e03c4bd981db074a52e4b5e97a3221f0c54251c369107a27ec4a2994f151109a61dc814d2522012406d8b5104d2128c1cb81dd0eaa20b4391872533660c5419a8d9f8106003a251c14d077209bc9488049135a09a432f86650cc60cc43df80db029a220cb4d853f0946367c31684d31a0700343918e5889470534441800b2fda134c237862d221e3c4c0b295950316128c074426996a2036c3c781d90eaa21ec4418859074a2f8c13482bb045e66cc6818a8912aa63bc53849ad935a189c31296c3329126b60a694b51dd6198c332912d0f7e5a6c4d6512d90f621645a881d92259416632f9944809309bc3c79059009160162b4800ea0b3151441a89fb2cb240745444e79a8d621fa024c26f00925d8c3dc878f300a189c312851f20b25bdc73c580584de0124bb187b9077205343c7865f0cc6199473c97afa9f226b2b88d83910c554d6b4898fd14e143665718ab314e231bc51d5059af42523402e802b29fa115426940498f7609bc3dc83b9029a1e3c024953520b220d44fc8a03167e23b473c97af2dee63a492f990b0072128c03495b510c60c34184932321b208d2919d233147556d65408a7d329a28a2a9ac0490f760ee45a8839703ae197c137814d0f1e44b473c525594f65a142bc512d96a23baca5a95b4809309bc3dc83b9029a1e3c02497af0c4e03c48a490591b1e2a2441b89fb128a525ca9a5059a96a403ec93886280930ee433286630cbe09bc3dc814d0f1e012401e8039135a39e6544883713f65964cc849adaf4226b42eb8e79016d01261dc826f029a1e3c896803f296a18bc32f8a890cc600fc0a28b510bf641641b488591102059431684d307ce29c441b8a05115e0e941ef949713f625144fc9659132a048c92a98fd06820d0c0248247201e03ea92ad65924a952d6c048eeaa25b0ee45a8865f0c5e05343c7803b07962204775885920b320dc4fd8beb15122814457894518da27e41d394b49fa700ec00584c9022218b2248c8630c4e0dce1458133005d09be1dc826f0f761c8406d8755036e4fdc3c7883d151227e459f89fb18da3524c3b426f877209bc06d8721336e1d545a895bd03b6073c431839b02665c42137c3b9029a4a440a68491102620441dc878f20b220ac41785690aba158c2b5883513f628044ea980504de3f4c00781cd324258ecc618369098e18a43f080f104820dca7e9c7f715062a1453d8fd3007e29f400794010ed205140c881f7259247fa137c78f029a0ee424890590aba158cc02883513f61514c258863292e20d450288af13f6251463687c30bf60da44d0983d06823c8c8ee834304de44b2c53c0451755612e5418fd31fae297ac02c56b0ad22d4430b9625ac1a003a82cc4910f720ee43c790590c4e189407887d3098e20c4044886331860b2c03183692642664c41b89fb128a4524be79535b07a0d0a8a4d8a731d141660a68491102620443dc83b90f1e197c5a8808920b23e245448d77106a27ec4a282d5307a45242678b4b0c5a0904cd85149807e4d043e999bc9aef5e846bb80b5007d41661dc8b5104d6197c0a684910f861e3c2fd90593342217441a836913f628146368945115e525cbe7983d06860d04a9a912d85e626540ca8045023a2eae1ee83df0522051c5d5505987722d4432f862f0f721e3c42c9497106e27ec4fc8a0517d631b44a288af15124164c1e94b4a0b31e3c41b89f9167e4164bd04d77b096003a248c14d077212443c78d771056220c710912d2c4a630a896ce210ac620d44fd8945074a20aca4b97cf10c61f741b491489e4729ac3858a6c9c4320ac30b87da9aef05341dc84910f723c8c0a683b90f7235dc50288af13f22cfc4fd894518da2fac24894971c425f3cc1e9805225a189aa9aca6b14da298ca9a8a64b00b60145a8583d874e5f3ac02c62f10f6220c42c83a529695f3e5418a8514f629f4a9ac70b2a5d3886a4b8e20a96b09ac7a98a6b14da29a45318a650e16151c6ce924f2a5e3f8c20a996c9ea70b3c6a4836b31de06dc1a082bb29693c8ea9a8f53316605345a8866310b2075c04490912f9e00ec29f8f2313c6003c1718315061e020c1199932af9f075c44195b597c60f2aa9ad8b32d06612cbd08eeb1f12524c007805d0c4e2d4442c81d717c53886bd08e211dd53d4ec1e862499670dac53844918aba197cbe743b9961612441dc8cb30f7e6014ada8a890f1e3d4c2b195349ea72a243c78f532a695e06aa984d2ab6b124406d878f151220f4bc089fb105656d2bc0c83d13f6309c4a297590c5e189c0788371292e3ed2a9ad97f10693d4e2e78f532f423bb4bf684989cef091cc844cb39616124406d8cb30ad220acbc04cb38922036cc028cb32ec61e3ca9a8e76b35f148c28f840b001d5d8e01d8039103954d6c0284910f6a053465995212ec62a2438483b901b6) (ReplayFast.packedGroup 6 0x27444ec8c2718da25144d087e5115e3cdc3f88df51b7a5b2c2a981bd1755303e538878f00922b1454483a7059e21ec4418841107e303c49c895312da503c6a58a3b02e2667c0088d6f223a38c2607cc2701b6666cbac45a996160c94544826100921e3c4598b0d14e259842d48377199a34cc50d80f12a7922ce2ae865533665bdc8c2913e8b532b145868a9f2cc216a45714261864a012413088b30ac62e2c3db97a10baa16f4a308889161618463088aee9717158c5c5804891670c944598aef00921edc60748b396162bbc1308049064a1e3c5628ab3116652c43fb9370981f1c2c544969114ae3fcc53848b38e162a245629691153e29c4c3e82cf21ad18465448a5730be1842130c049181e1edc13088b2ac9f106c54f48b3864a01244b9964f16161b3c3c788b292e7158c313862527ea5c12459ca89158a2c34559969115de2a7c538870b08360b3c80a996f12e6286c3f884e70c9e46844594261ac5a18bc1928049181e1edc13097b3337567261598208b3772bbc385996f1615663638599bab3172a24bac8a0b17c2601e59c8b0c9d3700ecc03426180921edc31783251b9e593c2b197af108a176474d826127ea171404e998b151a2adc5898ae7147e29d4bb99098b317525c5449759312e2842130c72f0ac653d42e293a70a46098274dd7af0bb2007cade856310623a6c00794e500be523a74dc1b1034e3a6c0d687e10a3e08d41558820b2df2a24bac8a1114e20b3cb48895ab12b663451f564fb2da2c325f7cab915962fbc52055d7958a2acc5f78a3a981f0c948294b9d840e0ad43ee432580920c942ae80db2bae593caeb8b9d01b60c94024952903ba420460788413385303e1929529173a036c0ee855d338e62540458c0f001d62365448ac51602295c54f90373315575e0248325173a036ccd987b10aba6524cb799c9108a575cc4659c9973a0c9406d855d338e6724a40925f001e1c8c41883050ea967260248325173a036ccd99529312a1624b3f59c78e4a1b22c4ac1dd2c061d52b27c58f32ee20fc43f50b185c23dfc41881af21612e765ce83252c5a022402487b732920ca42ae970f2c9e5d1ca4082e301166254a94564f93c63f4c2364b9d864a01243de964f173a58b2ce1d9c710fd2e763c780890aba3e242f0858f0b2a022c0078f872d9e278c1658883087e1fdc5448a5715de0e9c3858b9cb03f607c57a564f864a58b404480490f7a17842ae859501163e24007872d2c9d66ce2ae86550bba163a192c325161566ae09a8e729a5f07549ad4325b366012419287b13356670c697818d1112671e43d969b28d5670e02497af107e558a697c0490f661ec43c78d2eb35766cc02483250f62036c39099c32f66222443d881108da278c9a087550ad666aab3dc78f15122b1452b903703e659ec3b759c5b3724d02ce1c325009267063d98a8914ae617cc374d2f95122b145808ab32d22295c54f985f206e2b8c3898265142226344cc8dcd12b64b7469d8bbf0eda0b7469759b3b366012419287b30f1e66fe58696abaf4a2c0452b96ab3061398656296912cc23982cd9c32532df036cb3a511b8e42158c88d9606b0130b84a2857818176019ab3ac7210eaa593c0ea958112fb39140074325961625f4b3a832515dd59d62b180492cea1edc5c5d7af107e21fcab1887b301251bc5c556758ac601243de85d52f4216f477694f508b21154a30883110823fe439797812ce93fe6be989f6864b0124cd983290f6e082c544897d0f1e17ecbd997af0bb20c924e1c41b15490c9638582eb161a2acc54f985f15c628ec20d83bd05aa1fbc7fc996f0fe221b41b4837b143a28844e188bb131a24ec4dd90610afe1b6c0fa80c1064966ce4be994f1aef1ef42b180490baa16f422a84591dda5e84b418f89106253d46bb82052fa61f4c3ec83cd05720b24cd8c28705120c524becb0b12fa2bbaac1d583143925f6cd880490e1666cc3db832912fa2e7ccddca89158a5a4481b8a3b1aaa527ecc8899692fb0124cd987b70e1666c4367878f15122b145868ab32d222a7c81b841b21a2664416a899713a2286c4b9987d293e1fbc299880512f966cecbc8a88b3632c2c024997f0f6e2bbccc9cac5156652c654f985f083652c4132597f95122bbccbcc70b318b295ccc898c4b2db2bbc4328ac51566609c54f966116bd653e3f28b00a517024419585e5251565262e597aeb26717ac670592793a2535aa0dc65b0131270e20d8c91059623fc4e189891742506c2bd4c9188360c441878069036e3242c84c1a3001d332e2248ccaaf5f158cbd785be8afb5ee43fc857cb0ef157432a85dd309702242c7583d801602dabd9c5d10ac631acbd7c5bd27ea53d2bd1ca9d0ff22a92b88cab10ff22ae2ab1c87b10fe53e4a35404980922c22a7ac62529ea18b2896c8af1051443e5a886172c192d169d797fb0c4d0ee61d3909884df01e45a2426983a61d52024c26907720534948804901b609bc4158755201f0754ac0426f84d2157413785630f1e26b641a89f9225a2a22134c26f04d2443c1dc89ad0f7e1e3c8079978a25b2be4b488b01337629c2807d763201d443e4d687bf029a0ee413782690f1e198c33299792ec65eba6a1ca8114f6297c6378a28935b05341dc826f2522012406d82692ec61e3c4d6862701e25af4bd981db2f4660b488749ad829a)))) (q (q (ReplayFast.packedGroup 6 0x184402491791d2e41ce2f69424a06328445058be10afa42dc98f8b069cc32aac5538e610c5e41ca74bd031064a3a5c802d8eb2f713a5e322914f200a1c84411874d081a3a5abdcc37114d2667c574514f8c8a5d648028a0b0e262f84bdc8b06864b28cc5178a410c8a0c92818caab154e2ae45318a2d075a453c8188c84b2830cac14c497d95121844024897d137e51fcca0935f33c20cb4cd64e979d2e5d62cf4d9dd05d1679e4c6893b1b3a5fbacd6d9ad33cb24e4aca547fa8fe20ac695853f0a325142ca0c4ad095e47bc2919451ad36220a4bec611328217b442199e106e620bc2b5856928a2003a1b9d9c706e61c84cdc897c86e7671c02499e333ce0dcc41682e31ce604d4cf28624b3cf189c3168dcf09e619f4a81813f062220b417199e5adca1d32cf1c03b2ec6220c0b297350c4e18b427995df09a567861d3976ab3bf20c4ceec1a70e9d67561968298b3970e9cce559418c220124424887f10f6238cce182b70e420f2c0b2994133b2671639099c4b2831c8419799d50e42189c31797590e9e284450a81b7125e22bcca059dba8d2297acecc56b0ad2675e67a800eb3ab15ac2b499d39d4a003a681c6270c5a13cc2698ebb1a05672e5558aa7145a4454cbccc631ad518465858a890c222bba6b2c5630ba216fca50888928c11846cbc86112f662be4cbc85630c2252842e885bf013a10fc02499cb11122acc58683a71aca28ecc4b8a71339b0cac426589785aa625a6b2d9cf14e2409462d893d14ae27543ca8d64b39765e430885d1339965e6cbc8aeeb31b24ec16a8edb12b60d044b7827303ee52aacbcca8915f2672c3088049331a65e4ce8c5eb2849672e57c99cb0c22179c024942532f1672ece58af8b39f0dc4167996eb3972b1438586110bce2acc02499cd1112672c5f498c4b39b012442359cb961a28ec9e48a70b3831c1437e813b337b05740c4599f875a65ba467d11f119e0d0a308c6111615664e5468a7515ce0ee455b4ddd942a22bca0b461195c618446ee8ab3151219141328a15115e0dc45074ddd95de2b8c024884d1bba17642f699929bbb377454454d98c5a373c279950329b219f26eecab30c8a099450a88af282e28ea308d99f1bba0cb430859bba4fe28a2c6dca85155e2b7c536921b146d3776c6d80491bba5ebc2ec999f95662b8c322999f14225d62ccfc98d14e24b9c51d58db95c62be4c6d999b8e162bbac6dcab3292e1914bac8a112d1e256ac3cc2d523d66182a47c5630baa00fc0b28169291e18b285dc56315fa2bfcc3c984731b642ec61385d90656525c108597f92b609e2c4bd89704f165be03b98d1a05609e2c2ec2d5134224e49d8584b813a3a42aa9cccd202a286a64ccc9917410dcebd083110626554c1b94ff19fe23332839c62701e2191455c83a705aa33441b89072af43015c0988096aed31764a12567b82fe0ef44aa89b9143a45fc1f190a70dc23cbc59c836d06de0a5c29788bc96e30b2c4138b71062159d68ff85a2a00b40145898a4114ee486e167927ea00b59d41679005243559d6532832514e9576664692e6a4372b24b32921b147d4016bac8a1112b6151c80250bb950a2bf457f8adf308e28dc85d98daa133290484c8a76abaf1c2c20d8d769cc32adc55c8325154d2e2e16a9472864b1a2cc3542618f362942024c04904c20c942ae8d5d0cbe20fcc25432584c201241928d5f00922e2c1928261110a217406d8b5105164204ce14de394fa2a9c55e9099145d2e2e1308049064a3a843fb878f1cc21edc5c58d5f0c5e378c57c558fa13228d26f1cac5153e2acc577841b30fa378c6ce4e619cc2419aa9ed9bd10561f82833ca5715122be45778a7120ce5652a58ca8914e232cc16795d6a6e3212c07285f09d77002c2b584a30c5939861308049064a361e44294dd1abd0c9602482612536098402483250f661ec406d878f1ade5ebc41f885d3166216c5a8828b21023aec5868a7122f229147448a869adf1eccb5287b101b61e3cb3a8e60864b0124130929b064a01246b78d870f6e5ebc2ec90d6a23b2ce41b58b96a1af2acca8c96929b0f0c948294d6f864a01246b787b7292e2be45598aef0e16361a6b7cd6f15f13fce84c8a2a9d7745e45424d87958a598481b958e9aef24642bb4d6f864a2a245778a7114ae5a443858ff2981f29dc5528a5d216e3aea192c04904c22a2457c8aef064a1c2c3db8d6f181e2a7a6b7c04906521edc13089732f5e198c3328b510bb247f4bb44c0f9566664456289971d9659844ecc88b3165269ec5a98c2864b1e3c19299be8b53222c57143259aee65fa130caf91616012413087b10b521ecc1928b8b31190c9602482610b520c9406d89a70aba1c844188a71181e20fc43f89d91511303e2ae858f0b2a54a402c908103a60ba24ecd9770c5e576484049a784c216a44d380490f622e2c444887b0fee1eccb3d49a796160124ce082609167269c99a45a9864a012413087b320a5098602482610aba16a42e58b992af622cc5c59683297a11542c785951b0e5f4ca94872f2ffe6172459c04904c20c9445987b731a25a92459c04904c265242d4cb0b15de0c9402485a90f6e09842f08a8914ae29c40e1855d11662caa2d4c5a9161522ce317984a8b53012413085a911660c945778a9f15c629c43c78ac515120e9c1bb82cf0e1617ec60787f730fa) (ReplayFast.packedGroup 6 0x469c84e832b20f20cac58697a515122be455996911602598459c9023143a26345b8509da34e25f4192885916a2198c4458049213a07743a78757105620b43919669061e0c5421a801d10865e84316947d1d5e146c256509d92fa0c94317888b1e122a2458691e72f4a2ce451089bb143a24ec50d965915c62be45598a3b160205fc16a909d25921b6c18e92650d1e2cc29e2c3ad2ed5469e1928b5112fa198c4458f090092469c9e29053065a07643a787570e460a6421a53c5ad4a0cb483c8b0d15125e9459c965925a7664450d51a79e120c944be888b21ad25f619291a7064a25f442d4bef97de29da4bec3251e12012496994dd12fa5a92969c3250cc6536c88c511b961a5aac57c50af95de29c451d8a9f215e295a88cd0d71e130c9444298b3064a012444288491d4221fc15b83a51e120f2c6af866316a21964b67885d050a54f43e991fb2ed60cb48334de39bc62992802d14d18c6503a784c325110a670a6b2d3c523f5184647880fa86e73c2455343258c220c942b183730ba235942df809d200a446439097b31dda20c288ccb0d2f4a623c5445005864a158c1b985d10b7e027430880491aca255c390883100be67a24abd497161a2a24bd2989886e70dcc19285630c2201244ab935f200a210c2df85bd111e51fcbd794f5213e3bb422c8cbd1d5d42ee61e92d3223140164ab83250092211c2ea900522360dcc194980f2175446e192911b0c21401643d956310fe51bc409948e92af0dcc19298a11616255c42197ae92af255c19286110092211c2ec98a10ac61fe439099b910621d3c802983e92af0c9430898a13152558a3fcd21b31b61fe453d8aab12ae28b2c50c3250ac6184402485d50b7e16f422c845529ea6284bf68eaf32ab54843a658a18e4220c43a7805f307f069c007521ba4362ae288dd9b912e6349488d580fb37e600e54f879b14ad0dce1b98049111e212297ad861149d255e5588371075a0ee60bf895686e70ee41928611009221342ec856306e540162b1806300be30d497a47f9b1b61fe4540900514651fe690d86452eb228445058a15131a2f84457983f0ff26284c3392e71451486e53b8b13151e2ba490d8a408773600c1928049109a1764c078a8d15ce29d41dc8a3eb01f0c943088049300621342ec8f6f12e6525c317980f14e266ec540580fa92e0dc4bac8a11142a24bc457980f07a562a62b180490e4266e4418874f034e0ba4031805f186a11a45eb580f85ea01dc51d5803956e29ec1928611009221342ec8a2d15563dbc4b994170c5e5ee6c0189529adb154c6b6553983aa342a98fc4f90e9940c6c0784e90ca52d7603b8b5c9d2f3abc3a64e619ad6618451f8a5b0bd62fa2192c325161538ce2f59030864b0c94544433d83e638cc6ec432580921844192833d1d2e3984bdc8b0d15f20ef439082d5263e2ce4a9aca1d1276565298fc7f722466792730d691150f2be458697a51672287416a895b24aa1c24604433daa6a1844a4b8a87067a2a14b428a8f14be0ecc548433d86e21c84024931f1cc2299456583a706794c7e1b8872114da2bfcc23833d84f224bc19e8df49cc329c45598547292e364e58683ad152309e449d895b224e4cd2543d4972a6a2a445429685151e297c54383b31b252a46a9a9053064a2b1402499d11cc24c7c5485535864a3a5c30853c98e0662a43144e978092222442385e7031a21ec15b99c30e421d343a797011d2d4c7e5368aff1e5a28da844d497154e29f45328acb06e20e9ccb78279145e24ec2f5932d20630cb44284f2d875a673a730d4971cc229ec5478a5f279228a2730c37115220e9c2a38e611ad624e463689ed1a6e29ba730ca27148228e46c9d31f04f12a4655c8a63074e28b405398968afb151c0bf80a71ad624e449f8beb11da257c6ce80c70b4e10340088d92864b2c2c57c90891e5a0c9430880492a6a2a445408a7d151e1a2c2be8bbd32a92a460248611064a42247969535152240c455e854705aa3982a9ac7210e9a1d3cb8081dd03aa5392818c645206254d461e8a1112766184a9c50318e4240c2a6cc08306213986574857d15c227b450d4a9195562a9c55c8a91074e332c2a28e60a2df1c848b74f2d9512422455983250c223cb419594d915c55ee63908c08a9b30124bdc882b105a1c84cf194d9311a5af40ed942caf730124a9a8ac4aa73302452555358c8a54e461e4f2da1120c9430880490be22fa4c468721064a2acc84480490be22fa4c2f8611204e3cb2844ca891566184402495350e4217ec57187c306e21914bac8a11141628544c6892f1276250c45797b914ca0e9c5ab8df5211209ec7e28dbd2d9607d45d557b98c8a5d64a9cca11131a5152a9ad497158a54e42a38a1112b61c4c58052559276256c3899534a2df1d3c3a69701229f608c74bd31b0fc125f61968848864b0124238897d1d2e453c1928a8130922a3c53e868b2d0a333450e8a1b144226344cc8c27137649546ce85a310ae4c3c271844f070645ba192c0491d2e527419254d9a9b2189a796cc3d33ce2842192c0490c2225f474b914f064a5ee455e8ae90a8e0dc41d3985d1ad60b54384871312763cb457057b9a0621c843a6874f084a0754abf99c4a063191461e82d52061453e8a7949d8bda67328a7d9cb14f53a5e4be8e971502612453e8a8f2eb21a2ca4e4e9792fa)) (q (ReplayFast.packedGroup 6 0x30f45088a13131a26644ad89bb25ba362c1f482dd05b64ccc36d889702fe235403d432596160c94562854705aa23fc7568a0b08924b62192d8c5064a299455e993918b628542f688af282e28ba192c547064a316c2f6854705aa262c47f8a3314164432192ca690c8a0c926c9c2b510f9246e58482f9a722246ca3982f91511233eb8087b30e990be694d88250d521a9c35586cf0cfe17ec46782f9007e2bfc57e828f308e61ac436864d0c9e286c4a2911f2d9609ce461891f04e50be62fd867f0d9e1aa446787090d4e1c2c38982f9161a206c6c987b30e9a5c04c208b009b275ea455f8a9910da2a465de8eca85f317ec33f86cf0d52233c175839d104a208c38486ab0bce364c666881b143a1edc4978a910dde1b94ccd82f906d634dc51f832d29750be61bb874d0e9e10bc21281b703b2073c17c802f001e01a4082814295231edc175884f23ce2a448448ac895232a44ce64d939b262c4a893d127247151cea398a88b3cf635450e547392364a6ca3959e5865e2142a39d39112361aa433f9472b37f029c5155473859e1b3c2fd88cf337e2b2c564986b075a0dac326864f199a287450d892f12b625142a6854b0ae2447c1a082f9117e065444e48cf859e2ae455b836b30d60eb466684ed14362514467491ba72251cc48d8af8b3a336eca07491b92362a22920ccb526361f7248dc91b05d645e4389870b24825d5457787b322de2c02920c2eb21ad246e35f86bd123622143898709007e2c0469ac8132d6221f248dcab30cfe2a2438b87150e2620942fd8d35157a64e41b58a1114162854497893b128622bc6fa988f1a960e9c13d817d2482246a69acb0b0e162b8c41182eb0c8a5d6469a8a11131a26646cb85a2b39b673451f5473a8e62be2ce7cd91148151ce5449391156619fca398ac5337f151caa98b0caeab17b400d87b71f761b340b581611e1551ce9c88ab32eaa19fca398ac5337e2c2c44288e3338a295c54f9037331166fe585888505d62bbc833884f337e2a7aa39d391156619fc1759473074e378aa39c2cf074e51cace6c36b103167161968ee892d737d417a81bd12d566fe7fb8b5eaeab2a2455996912eaa2b8acddc00b001a0ba2b46c8532d1a61ac5655241a482227248dc8f5123625bc12459b99176490444b43ab875636f2cd6c0790c8e15e2cd4c0790af166361de998cb2df0e04cb7545d8aba517271ac7971c695ade43296b6aa770024a9d4b5d859a2d72bdbc65f2f6d61f63c9987cad6b118cb5a57978e5a5e5aafbc3272bed562e2a4958a80a70b4c02949759aba25d2c74c80b0e4e4864641887b0d8663a2ccfccc333033b4442d593190162224b59c87b0e4e1accb59887cb1d35ac401f4fb5904e3ed2c4bc3b3312d3e6e32a8f9aa8bb51742c75731aa965cc2a86c5cf2a19167e3cc859eb1c31574cc054af821e52baa9ecb4b2a7954eea9d8116b1b7642c53858a983b64d9a868c44f21a1452632f9148adbb147cb6e4c0185be3002bdbd7b7301d5a76395969cac3f097caa355a9827e56a214cc2992c3d54560f99514b1431e44a0853378c8e4cda107c2eb041d626639099a888a7560422941f18f2a07c2b26c02d2c9962262c69888ad6b1ca4b5a571982da5c62bcbc82b2f2d589e1729626abef156cafb54f1801a53c26cdc6311b3553de35c94f6b11f0b346b440538a9a014a776c82f1dd960fe3309930b073204cca35567aace2da2bebc2cf2fad5f8e2e397e2ad9f5b3c9d7578982da5e22ab7c2e12add54ce2b09532b063156ca5e54c38e3e530aafcc59b2bf1539e2ae94e6a3cf0cdc8f342698e4a09a2c07c65f31d1402e415900aad771484b5d559f85c2567a9b6c58d26d95ece1a998389a23056c688535382b64d4a992c3fb26495d561678645241a3842b55c3ab02ee48c2b3ac1770daa59d2b3dc68d293b05dc36d48c592be23142d1868909754e461168b08a58b0ed4402886ea34f1ff40fb9696a2331a2c77d50739a7e5d62784c045049125f69069758864b5d64508949712b508b6192897d00924a6c784822d204641cc8d397af0bb20bac5718a8915662bbc51d8a9f08360eb457c94890e1625cc3178b5105aa59ec6bb826b138e24ec5d09861258941ce2b185d50b7e2134a7a935f28fa0e7c257422d80920c944be929b1e1208b4bd785d922313fcebaa8a971fe62982116c563253617542df85bd109a211ca7a845528fa131c839839f213e034c19791cd045a089c3138b5110b26384146800f0fb2017c73750738e424214737805f034e0ba2784d1a71e125aac57c4f09809241cca4e8049064a25f4839902308e2469c7848ae315122be45599691158a28ecb308aef0e1605fc6668a1d144226344cc895b13763f8c2d182db05ba1b7c767844d11324e42839d1a71e1201249e2907320a54f169e28a88a34f3c2458650238e424fdc3a7497d9e120c94024897d1116408c8d390792d870cb419596a4ad572b8c5449691158a2a7c1d68ccaa0d70eb459c906b1b79469e57c8f09161a5e945448b0130621c4c9695023a0460c948d385630c4e1894b6194a58b7e52942e251a795123c24192897d1116479c8d396b729b728744cc948fad222b1451d96611b21469e5658aff14822c1c85b8713234d51fe5538d6b1459469e16a91eb1ad5427643181330735408e192897d11163c24024862f10b2) (q (ReplayFast.packedGroup 6 0x2c3444797b121aa68041d992bea1ab0ca486a5a01af621a2ccffd4db1999435686a8848af630cac5858b0d15662b8c2a397a51afe191450d8af916021c4c5b850198a6220cc19282df20325ec295fcae92a2628cc95f96b6af3b0cacb7d44bd8e42131cc1198411c0640b425e862d021e5e12b7dc2df26d24dac18881dd011a00ba80cc72105be0754c344ee185be62cc1c899fb1c163274331866516a25becb09936b0ad6043c9ce8841188e093c70bd79d0ead382e39096fb16071d54044874e8a6314c456248b38e4222cc55a885916a2095cb9b976715f7186c1b148b390c63954581954a8a6314c457c476187d20b4480c453195c620cc19285311dc22bec55985471c162194585864514e20e0416688b30ec21a2434688a513ce2024389920d10ad22ce14b82a3054222ca3b0c2cd070219142a38e171332168c3b0895ab1471b642829365a6ca2022705cab331462c34538868b0c8a382ac51c833064a14c47708b0b15f71fdccfd8b0d2f4a1c8457d87db0fba5c0412b825f16a52bee39099fb0f6232d43a68425085e2becaa598a29dc33b8457159fda3c6098ac31c7212542665ccfc54d5a9aa1d343ab828b050609a4391939d001d3b865388ab31dc228745088833064a618ccfd98271a722c2ac31cd7f16194b9e22698629dc329c4cfe8ee1156614c4419832533f62c2c571898d14e2151c96e840d0f1e1d3438498d49dc329c455992e714e220cc19299fb1dc22acc5858ae3131a19145ab8a571b9a07b449d81f3252e1dbc99a83af23fd3b865388ee133fb4b9c5595127859a449cb3a52e7933224ec2a38b0d2cc26802770cab30a6220cc19299fb1dc229c2962c6bf079221fa770cdcd133226342a392c533aa2b8c5859827206e2a7c96e8b571dc21dbc2d1840f02ae1a2459852c5925e23ac9738381258a28cc987c2cd1a6d4b9e51f807732b14b163d9898d0a8e4b9c96e840d1cfe28e438998d4a3af3c14a11453194e214c457751758c8e05ee0bd86da8a6314c4562511987665ada298cab333fa475c2988a5715c6598499b8b0d15f2214c8ba89551372287488c9519255a3f9c27384ed261d45d63ca81c30e16271c49d8dcd0e86362420a99fe8a6367f45598ae32cc24cdc57c870b161a151c1059a0312aa26e450e8531206e522454f85a308363f3c4cb899b138a2fac4b88ba1187e120413e91748a6367f4b308af9161a4b1457184712a3221bc40199f3147605fc751913b06fa14c2d01c54712762664d00c5a3089e1134cffc2cd076638c2cfed1d710660c94cfdc8851569475e53899fb16162b8c5868ab323ae2bbacfdc833064a67c4b1659f9807e67de1e499ecb07300fc950d83905ce043c95059f580721afccf59984b3e717b4a12c7b7284967c6cbf99efa7fe67b401f881304ba60e4087993eb3db00e435f810d318e038c00799eb899e122ac1cc81304ba60e439699cd899e1f8acbfc6bd25ae13344089783971e5604bc151d795f2475c56258c585ce24548f1947500cd5c0e43487f7319159d616683b332fd475e34586450a8e34e45088a0b142626344cc91d717c226ec5ab92c50db259d436d53cb8e5a4f2aa39c26f05e5398669c98d5142136ee01c810d0c4e18b42798f691b9e19f41b2813f295e2a1c269800d04c52a1e267825f001d27665538aab156e2ae47048cd08ecb2a24538947313b22be46dd822d0cfe63143548ccd1436251461388250d4e1aac8f38ab30eca2b2401f8c3d06e24f7488f828f0c9a09cc1a047658cfe1aa46668a1d133224ec38988230d4e3b2c54397031cc2479c33f8ccd143628744cc893b0ec95c0e3d887b32e051d964a28c27104a208c384867f187a0dc431783431caa61043a780f10c3a131c0ee81d5005e003c04382e300ce02742d5876529552a1e54e87b1150d66363d98be8b18b08b43548b0cad1b179c4df54bb8f663022a39caf925362b1411686a9156619fc2fd85471b7620943858af315ea0dc4c3583ad199a19343278a1d1436251488f88bb11e2245ccc64dbb845a1aa46dd545597d651529c8c93906414b6e0ed9539211149569fb902301b61d52886cb510c4d422611f823b054e08227c6c17f1ad6239c9844325864a2c226b7c5290dc134d60bf817d00f50c961928af892371c44916889d117623d41b6896f1db50c9654483250e261c2c4128823045a19fc48d8d3528e63e345778d6f20462c1c96d8a1d221a49527c6c22d1f1a19fc55990890e26209438491e727222ba45708ae7199a448c50d5473845a29dc8bc8f2314de35bc8b79755278934d6116867f0d7a1afc69a8d87045a19fc5628ab315c64e4658584e58e2e1c5438583710c8a215c5088a13131a26644dd92dd1b163b2c84586d90086139480c4d358e261c245328a6314d229bc01f828f272229d44428d34a7231c5c41183710c8a215c5088a13131a26644dd8d8b2116168cb3d804323fd4226b468ac8864b08b433f891b064a2abc5608a850a8e42247f88afea1132abc56f8a85045a19fc5608a6d2112361c57e4325864a2a22969cdd119990c9648d822d15660c946ddc67f1b754436194822d1f1635bc0ed9539041208dc991830f105a30226ddcb0d25a63332192c325110a36ea78ac3291e2936eec598a709b6b36446dd8d6a864b08b433f832496e32fac61389a11b6a2dc2844c6450a8e) (ReplayFast.packedGroup 6 0x170404e85b304622d4430a885917c6478a118c62b1e26041c0c580ef046258bc7a745b38cfe5a0450e893b0c420d9c53883a51aa10ee62b185bd0b7e673c23480b310b200f41e8835e869714c419690790f6e158c41882e5001e0ee435d9891065a14ec3328b510c2a02640c58b8105860d2c11580ee8773158c172800f0b7a16fcce7840108be02cc01f866316a25cc431682c306b239d214cc8b30a623b8414c87230e4a16cc007909f0772043c5578aab14c62ae4b888f050cfe21a450e8a23127622bc8eb810f1e0a1adc35d803f145a1ecc4238c7b076649222d9c2990e4a1c8c4168ee1116614c42ec85d5001e16cc3318b511a4a552c42e939d107e0a0c3ab45b3821e158c5b493870d6e16cc26980670056026a4dfc1d90ead0ee614c87250e463b844598531001e043c782867f0d6e1aec01f8c6f213e0cbc93e89bf18f6586c04e886306d20ee453b8aff14ba2a9452082cd03e6004c03b9272a13f1c8c2b18725001e043c78286b70d7600fc41680b12c36019c7b787b111c6037463d93871d5e51f484f5a15827a026a637c53111660a6439185630e4a003c0878f050d6e1aec01f867f105a3b843d98f6d108e0cb46378c7b96a22164127939c98df043c9c388631d5e0da41ca8757013606dc033809d077229dc5748a411bea31ec63743b9ad022874cb382cd14da29a45378a2707660ee2cb3c93b2a213c162b185bd0b7e5fb4469c51b0c590a6645985310ac620c416582e505ce0a645578ab9001e5c441d98dd31e0a1eccd0a42998a62158c41882cb1dc222ccd0b82990bb2175455a883f0e9e06dccb38a7715fe29745528a413006234acb3da1f29ab600c57c4299b42e14c42b1883105ce0b941658ee111660a64c489a2116a218545c094d505520d2c19781b7137e21343c79a1f14ee2bfc52e8aa511a62902a6ac5311dc2158c41882e505ce0a6435b9a210cc614fc00799670f621094a6a5a218ac620c417382e50a76003ad0fcaf914e2295cd0ece891601659ed0b80210a62158c41882e705ca3b8414c98910cfe0b2c45986630cca2d44b98861501324814127836301ce0e9404e8e2932ce2c3229dc53b3437218cd0cc4c32a950a662b1800f0b7a16fcd0683f9080202cc3a686250c5a198c33297311e26062c42e88410531685e298856310621ecca669a15b422684e3a688630852552ad08cf4916a1683e1fc874cb41b158c2de85bf080264168e6862c916714c42b188b305be3e2441893cb30d2003cc67810f2afa30d435d803f254609749ce98cda6d2131c3ef48b3956614c4c66885315c61914459872d0e5e003c58699051d263da45b45905821e30d433f86bb205a00fc1b49904b4170a2c0f359cf8ac616f49fa8624a05b37fc66648b3b19a22cc2988563205a511cce75a09855608f2ce7c5632a7d40b6429902cb19b14c45858563339e2ad44168f75021e67c461a8365319a3a4a857d0af15c5681e2ea9a038f6e211acf8c8592a96131c9c359cf906263ce17282e7001e3954c798e1eb2db0ecc6e94e099c1221aa459c8b30a621c842b18cbd05ce0b9425e800f099e4aa433e8107186a6102954c7211c052bee57d97369ba7374c435528792322d32648d41f06bd1e4e3858793192112f6ba09581097940660ed96689b0f26344ad86198aee0b6416b92868a632b1480c8d8710660c942988619255258b2c92cb692f1b5e6c007577985b22272954c391255118666c390192c5a186441983250a620b7c1c88c9d199700243328b5103a2584a30ccd87203258b46c3901910660c9429882df072218646dc8731080a5e34bbc810d020e584ca0f81e11de600b41d28c9d10ba18bc55983d115c600f429f8ccb13ee01a46c5898917c22c34345996699972b8c5778ab30a8e4d7c421884115f212b458697a527f6332c523578d90660c94b2d85308c3320cc192853105be5e3441983250a620e446c39019324a5de464e86191c8d659ebd2886eaef30b7c6008365005a00a4a0f9778b24b20cc192965b87220b7cb2d9668b1035d049b4557d821e20ac74998810c59331e2a38cc6815f020c05780669b0f55f42988833064a361ccf8557fb3ea00faabed01910660c9429882df2afe20ac396872f30d22b8c447800f1566043cc92957d1616659c322996d339e3a4c62a8f8b122a0f42ce7c10f05be4da418484c700ce3e8c316596d8a8e20acb01936b00d2131c6c5862d131219fc5f08cc5199a673acb3d41f03c20a2c9ce59259e2a2c34cb68af8b0d30e44cb39925001d55fe41983250a620b7cabf986910660c9429890192afe07340e898baaaff20cc192957f0a6162062639368a05b15a42678e033102608c816947aaaff0b7c41893cb2afd596e0eb9966a95b1afccc25019a03220cc19285311dc2680cd03882b0e461c94a568ab32a426824a90872510560b7cb01830f00d2020c1c68d070cfe2c2c57185470c8a362c4c48cc52cb552b6a568ab2b4130cacbd8802d1b9e4e1c5b4851d09a552b6d038725105620cc19285312032680c770952103ba20cc19282df021e341c600867f06d20c34033809d211652b44cb5a0790660c9429882df106256040ea874f340b036c9ad5a039dc2618ad00c72105be075428657b185be341c0878fa318020c2403352bf83ba1d3a86ad369005e041c6005019a03220cc19285311dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac0c28f57271e0084b7e999d02d20cac07395a901322da432b8e24adfb14c42f5803b030a543c0868973318e05bca909709105e478cb1a96fd2e4f1bfc277989eae1317ac9c780210c4e18b4418865b2e020b7c04c874d108203ba9c7c32d1ed93d5e01d80391042043439084bd0a7a1bfcb1a82572ece64fa4b9c88b156914c6298856300321ae411689730baa3d5c2df845908aa5184442957f007e0f1c95098c7001e544cb16497392e614c400c86b9045a67ec9c7853100321ae411699fb2afe25ccb2dc03f254258b2abfc03b16da0f24cf69762a71f65fcb165201807636ea4b9c53100321ae4116856333f6544c4b98dcf271e5c2490097112afd480629880190d7208b4cfd89731b9e5c24131965b2a4248047b4939cae23158c65e92d706b230d2b84d9fb0d720f1cc6395212cb54e3e29880190d7208b42b1951333f61eccbb49273003e5c249c7803d041256c4421993b0a3e148c96c538f8d7200fc1e38eeb10fe4234155938eae13544c01d99f533c55a9eb888aaeacb7158ca89883105be077c3a780db16a5579621a874cabb35c9c57e52f5a5ea2a02a8bc56305be20c48a5800f021e55f435d9517007e019c18494a4aa271c94a2354a5b1fe0d92a4ac5bf0b7a02c422a829baa420a6aa42d4851531480639292012a41521654d97a327f6291a780cafd14b62a8c3cd8f0092932adc51f894914ea2bcc52d8aa3104e2fd296cc5632e0a18b28a5c2e5229535362b185bd0b7e683422c8d4ca4e7158c2de85bf27ea6412923c2cd32dd486e166927ea2eb683c00741a9895a12ac27a853e80332c3400c81a9045a19fc6669029943a24ec64cd7bf15112d1e19590788ff304f44314019835214c400c85d518b6071c86b429995022aac5198a6906d634da0e3c7b72ed1006658680190a6206a4116867f038e007c14c962d1566223c2b18ccd143a286c4e3898d184e4b6457790d71f120ca442588490b622be43c7841b0e162e8406d81b713c6003c171831300d2609c2bf42998f6622cc90d8b0b199a1fe450e8a1b14461c844978c27115e5d641e990293091071e44785d9065a6714670885115c61e3c14c8b0c803306a4116867f038e45d400c8b0d199a287450d8a21168e2be200cc1a9045a19fc0e3801922ea007c298856321ae3e24c598329107e42240db8b0d15de2acc57c8a9f199a1c2ca448c98934f1c2c3a1840d134d45d600f90d711671ecc19492da8033071c29881a9045a1aec33f8563116645d400c843f0b8202dc6968db91cdd45d67b6832921ad3fce7f98a7891672b8c0d488b3038e08b433f90d717d22c345598af90f1e1f0c4298a8915de0e9c54f8a3b199a1c2c0bf8a1d1442288c4e389bb115e2e848ba913b143f09ec7f348b38f6645ba0e3c1a9045a082c33f85310bb20cb483c8f6d0f1e287c5868af911660bac55997a52d0228746e68eff2cb2271c50d8a8915de2a7c58082d5174226843f481c69f9f35445314f0587662d3e6a88a70943f214c5868ae315f22acc3e1878f15de2a7c666870b143a28844e389bb17423f3c99995e491672b8c14ccab315f2525c5448aef074e32cc54f8a71199a1c2c20d8a1f143a286c5119247127622bc99a8fcd259a2cb20d4c5310ac622cc0d4888f053217642ea8b0d2c5a2d3c78282df338e20c4a9092010cfe4926a6a965ca40314c42b1995f12e53c16bd2832f10921e3c9008f05155e2ac45248e8914c54806a898a6907660b346e94f059e0229c4c3f95d914753c065828a7515fa3a2452d4b4f916606a4b16888f1dd20ca45a7867f1e0a2b8a5a7c1a9111e14c445982990baa58b477483290bb225cc6e78f691e020024c638b4f27393c064b987b30ac63c04a52862d020e00bc27c87570e9a073cb9e4f01a39a548405b8831007205a4780509f84c60d8a782cb0d199a286c613987f16150a660d488b3053258b26a6d1cd0e8f18b4a4a8626853322cc0d4888f0a62158c423878f0f621ecc58682990cfe5a0450e8a1b1446373461388af2e122b8c1d9987f05be671c670883114761c8c3a3961b02fe5f4c90042998a62211c06d87b10ac616f42df99cf27ea373c316810f239a5484670883105ca2d4a0d4c8b30a62158c14c944303522c34bd28af91a9a3b861188aee9a9b14c42ea8af91a9a19fcb408a1d143628845a3c9c71b9a26ec5a34e75b14a17125a3d7a52cb22bbca4487691dfe2c0455992c915c652243f39333153e2e84221827d168d353629885d50bb2158ca2189730cc619945a88e752a96025c21f8d4c9ceb2bbc57c948916020ecc1dc4d4d8bb2175400f97050b8a02dc01c816906c6099cb268f11054a08246a64c6f8c4a149c3318542835322cc14c85310ac606a4637867f0d7602dc2e0843f00322bbc58697a52d0228746e6948515f10066586820b2f4a5a0450e898d11d624bc6e68e7517d22accbd2965915de3b842388ae314e2006451d4ee195f252243b44e75acb21e3c63dc76915f131be2b185bf341a473405b862d0c4e00eca4a45b389560ffca3343b9ad4e36020d4c8b3053206a41a5cb0d15de5e9457c8231a7f6295a0d4d65b11660a64298832d20f21edc91386790ac60d2c41681a908120ffc20285bd31223e7c0d98b510c2a216412783648367218c27d954a835320b458686790ac61cc40d481b307721adc35d803f274e) (ReplayFast.packedGroup 6 0x233c7898cbf0de658b2780c3b31e011bce298829b119e3c4cbc9803f0d4e1334c639785099a14c4353872d0de5233e65f829b0a6225ccbdf82072c5a5e4c01f86a7318e233c1728ef504be1cbc7b181b4919f1a9c007872d119d5efe29885e72849556e8a5800e9e27179c445865910be0e54aa5853923b132fe298829b0bce1ec44b98cbf313e0074cf28f13007a4dcc37a86ed16d26292789d89f197e14c44b9829b0f623c4cbdf955a9e2714c44b98f12b13f32fc14d87b1313e00e405d96270ad60b9c0878067342a5292b13d521007200f4777800f03f6073cb13589f853614c465f89730f623c4cbdf803f0d4e631c752d5211d4a61feb918452af7f25cc3d885e70d560434c6380b902de211c37b86fb313e3a34217991f09493c4ebc9803f0d4e3c4abc9c6ab2e7932fe298897305361ec42f397bf30fe62d401e8cbf314a002c173810f294a478c1b383a3005658d42699792b14b5484c8282e504b262941af4cbf807a1c8412e8cbf056a63fcc828c9b85ce326ac7fd8ff1de96416b91874c997f097465f58ff85ca3d8cb1358b591c61ec42f3888b30fe556e01f86a7318e556a789c4cd1e264d6cb1a555baa4262d43a6874f084a26f4aad58b58e9a1094a6698a58e9e3d8e4de8f62b0ff1aac086973d030a631cb9395212c6a5e1cbca874caf7f1ec429885e7003638cc196888b1a2a00e49bc86ef318e02f4b4c4d15ab6208240e78f0f264608fa130cd1504c22a62bc9c25906aa5604315578d85be31541af8107021e507cb09426184c22baab98c10d16d23a34c4f8627150e551a982cac9156e2bcc5518a7514b64c1451f56c9ac6a5e6a924c7652d92189a780cac9156e29d45ae8a3e8ecb2da412c824f2f190a6e298883305360be617c8764853714c414d86ab0d4e19fc924862f0c2a1964780803f16162c34816973106d20b7ca524f018a62492432c96350536195c30986150d561a9c33f873326b62c3478082df26d2529401f535b8e425cda924d2492f264d6abcfc5eb244e1ef44235793853619fc924853115662c34b988ac50a8e333450e89991b2228ec19585eb05be1aac9e5843919c21bb4377884d26f21ef411598b526d55cc65598ccd158a28742a38a71059a256ca0ed99b15f14d6eb16941d0a613c065858ccd1e02287451184ed14e22154497893b115e0ecc94f93351bea064c1ef92ad0392049cadf52a9925637d2924c531283a0a6c355867f26b6007c954973111664922b98cb0d16163c04538885530e14d6e298829b0cfe17ac9ad938f24915076445941d10bd4d6e298829b0d564aa69ad8cbd22964aa41739362a6b715a42b5861f0c3a003c5c792a301c53ce60168b529e274ebc5b497849e034d6cb2848cf899e1bce9d78535ae6e58d214dc6f30a6225cc14d962d119e15a42b5800f0a6a4a8cb0f45358ad615a429a48cf9616452c46782e7021e631c5b48831074a18bc749957d06d23ce40348067013a215c508893b169d233e007872d099e4ebc32b843d0fb6278ccd7846c8a6b5efc071429b8de614c429a96351e260f4414d882b2b02074cb1b429b8a6214d432b829b0de63c4c1e8803d1c4a25cca89800f0e4620c416f83591e02233c316535baf26286a789c5310a6a58d414d8973318e5e1ca89800f0e4620c416f8f010f663d22780cb0d07663c0236ed7a50cf114d6298897305361bcc36e882b0a6a0e94ac083d12c6e07540e78b0d1e035e947808679ae5221aa29ac6dd0ad211ac4178b69053619e4379853112e6003c78981070c464d6c1af825304b200bc01f85352f3d4d6e2b4882b26b60e8c1a7802d21094d6e0ea9a051a113c4e31483672e024d6a36ed5132dde189c083862516d21bcc29880bd001e1c8c26484c3106214f43a682df0f66488c7898021031217ac07588410df90a6e29889730e420a6cb1a86dd2e6e5d9ca8984cf33050a6e5b493af05365cc4bdfc6232f095cc614d882f097a4ebc21a87210de65cc4b5883d0af474b541ef57318e42038cc6091e316a50a6e9d78b6905351bce29889730de62c2cb988f96ae4f0434b938e8cae6300ec01c88210a6225cc7ab973d2e625c6471086570cb658d48a58257001e4e74a57936901355c667ab810d0c4e587cb8c57318a6225ccb9e8f57161600ec01c88210bd646643178e212c6a452c12b800f273a52bc041970986d25bf60348f38a333057c01d96a923321bfa79cca7119470b3493b46f38a6225cc086803b2dfa3ce4bdf86f3074a057cb988ca32f4a21ac50d8c2716165e8cb54989f2e1213bc9115731821a00ec3d997090cae58d40ec8d092e611bce08698c7017205bc3798e8d0c4e627cb8084c3105e003c1b3935b834a4d6abdfc03b007220847ab97bf001e15ac1738cbcaf7f1c847d4573d9eae0434c6380e3001d3d5e01c803b33d53ce629889732dfa043401d8f572e7a328cbd28f39074a057c4358a1b184e2c2cbd197272d515e8e31786570cb658d469c88571c4a025c538836905be077418a4f3992e60434c639521017205bc0c197a3105e15a41b391e3001e58d401781a51e723a32bd1c62710621bdc16f927cae7b043401d87b3108e5c2437b86572c6a38940ec80b91a1205bcb98c62d2e6a134c3918752ae13043474686272e0220ac3a64f57807600e4410810d097a3d5c0c1815f328600bab7ec03b0a62)) (q (ReplayFast.packedGroup 6 0x93cabe980b0f0d55f6127966a981f2bd43868c0e97070d2c13b80e116d258a45c187ab2afa20bc2b4800f2492207c3b2900b06be0e4c77981e6a4931e1c10081ab2c892e0e070962916d209dc2a08b83105e15a42338439001e336c40f92490c4606ca66dc78d175e06acb1c434b81c25c64b8480e10f5a0d2c5a8978710622beca6684572e461e240ff848a95f7198caa58b5104ae2bea1a5c0e12e121eb45b496292afa20bc2b4800f03fa1e1c40f80390eca0aac66d835f06960da4b854bef97de0b3453b965514c92fbe5f7965514ca2fcc5175741957e595457a5727954e2aacb2a8ab8ae175984c388a7096bb2ba455e8a6914660ecc5ae56558d165c2aabec8310c4a189cabe94ccac532e0c4179629098e218cb2a8628970720c45c18862ae130384b8497198e4e472c712866316d15c2607087ad04ee5c243318b51087a5e1c41882e505ce003c70f97192e472d44200861b0f0a2e0440f571981c21eb4245840b03fe10fc3c387f7158a5a445719661161a5c2e6648d7eae131eb45b48b6f0ad21894313957d88020434905c789211a1e125b7c467171a003a13bc0e10e3e1e9413b85632a2620c4173800f2ba21e243c292d929e207fc28f84cf103d09de07087a50e3e09dc44798c72afa00f486a933d16de40fcc3f4b6f81c21e944248bc50be2482c19599c51ed22dbaabec0e10f4a09dc4478849318e1c7c78088e32afa0cbc16f88310ad2589e3d2871f33ad55f613b888f01c2631c78087a50e3e1d3c3a681cf2e454f26200800e9e0303843d28bc50e3e17c4ce293c10ad21d3441884291e014f0638f84671c2e1d3a13bc0e10f4a1c7c13b90d5267a00f411692c324154cf628f851b0f094b0e331954b16dd482e5b486250ad2642468450d58f0e148c3c4427781c209dc3d2871f1e8a2d443a69787084a5e2a818ce8d10c53d8ed088f4590c61d34746c42f2a9509de07087a504ee3a3407087a50e3e198c5a8978710623c4e3a68f01886a5b6ca784e8d8e3e2da43a7874d34265b6c70bd9090f1120ce3148f45080d09de07087a5045b1c7cafe9a1116d2684c00740e184ee14c4354822d031a0f24444887b172a20cc2f3884710964ffc29b86fd0e0a196c044818901c2129a419c53104ee1aa411689731066222443d818d33464ffa543c32b173d20ce29882770d5208b40c683c9111221ec41985eb27fe147c28c93c92c6a12642b495811a4a09a224cc62d021e0d6424c48338d5206341e3888910f6211c3d980db040e4ffc28c86fd2c6a1b74415958103a63f4236ec51f2a2618b40879521335d12f61e3803e86971edc196933c8537146c25242778a620a6c352822d0ac617442df94a104ee0b7c4188405097a116462d86dd06960b7c4188f892afa003a36ec831197a5fb4a9044bd8a621a9411682df0ac652842e899cf27ea195c32d96350c5a4da4087961305f3074400742778a620a6c352822d12e6158c2e885bf29420be45598a7104ee116422a962d013a158c8a5800f2fa6633c173810f016252bc16683a5294a0c7c1b4893918da4c3c51d42778a620a6c352822d12e60be4b16853105361a94116856329424fd4316810f0ba2673cb1a82772f090be62b186a529421744a8982f9292a11549058d4c85f3158c352897329421744ce793f50c5e58d49ad970a853714c441982f90dba3c4c25e8a8706961b7425e8a87053614c43d882df206220ac392952132825a3408797b1071a0774a528e16950f14c416f8a870e5e1cb4007810f2afa1a9c355803f25460abcc6694a4950f5ac4bb38f0129820f44b1a856b150e3a3225ecf130dba14c425e978d07224da45858f970cae131c9c397411caa003a25ec6dd053612f47b150318e9e1d340ea81dd085e43527b1c7b105be14c4ca0968d1ec600242b5810f23c65ec27b1c2df2a42676441844bd897a6302065c0cb0dfd3c4e36e85310536179c62d4f01ad625d9c1e896350d564b0a379c4c309f51b7629886dd0de6233e4b9962c8de714c414d86f31e02233c4b98ab316162c345628547313e3c4cb5887092cea29c2789c67f07a200ec086816910425c64317963504ae1f7441697972e120d92780c6f3074a0a6c29886cf0bf63c4c65f9731322a3d8a36ec6f3074a14c44b9903116162c3436e87212d6212f43908f00a06314c44b9829b0f621bcc1d285e70d9e17ec4678cbf20625cc49e0862f2e4e0f4405d82af0fa2589c173810f273a685403357278d56057cb93573195722b2c53b8a4107022d729e0d1972eee286a818c6f30e425ac48185373a94a4e74a6547d1807200f4ac081cf0fa140c625e87210a621bcc780c3d10076208435597672c6a5cc265fcac9162629d451f8f01281e0dfc1be893917d640c4c4a48cf8bce006c196999d07a200f49b946f3997e233c55986f3051e2c345628547314a596451d83b3014e465c50e8a1b1332256c96493c11a8a169c16b8af9165a113444c58a5919e2c347b183690de6097477a939d325d3d8e5628ab314760ecc5ae8a70919f1bcc01c803d197e0a6c29888cf26e62c34c4f867f1ec658b2c4fcb0b2f7f5ca46664f6384ba631c7b18ef506be5e4e70f800e9ec7631c12e8f632c6a5e1cbc2cb4b2ab53d8ec6393af1706003c7b1872f1f5e63229b9c5e70f6e006c719832d26e61bec9bc48cf92e614c2379c5310536) (q (ReplayFast.packedGroup 6 0x2902243c8cf14e1078e07081e3090e25cc5dc82c70c2e03840f18487177225cc86a81a30e9e58b2467cab32d2220665778a3b14ae2fd454f461781c2121c5dc86171032038230bc1e301c2121cac0803d21aa4cf4312862d0cae58d4087800f08c2102c3c285190406185c7a4843c8c2f179c256821f1099121e07084870c2e20660f18973058d121e46782e50c2e03842438819228600e4086881f06ca06ac3c3481985ca068c0d28787288e0d7a243c81901c2078c2b188cf001a185cb91846712e658b40f185e7001a00244b980e12c4e1d3c3a681d3069e121cb1a81390dfd206640c88cf83c625cc0708617058e185c07095812e4609dc00783f90e9a19e646781e28c2f038470f8009001a185c3d591630ac6119cb3580e103c6387c30b91630ac61eac3d287ad12e63d9c12f82e5001a002408683652c3e1fdc3bd9199036a0e34c5d461781c2078c4b98e1f1ece097c1728e950ac6443c086836506d2587c3fb861731020384887815f02d20e9400680090d9e17ec8cc8cbf161619e45864cbf83fa3c2c0da8cbf036e5cc44358a1d125e37d4538519982be05a41d280e116de008498285eb2332506c0735305a60a19e4b98461781c225cc7b3910f02be158c00680092782179c74c874f0e9a185c0d186ff090e1e227b3d73d2ca93a5640c8e1fab02038470f877c9c4b3a540074e1f9eae54fa13bc10f04ee2da2203cf69080e36ee0158f669aff4cd45344befae822b725aecdcf0cfa098c0a0939c8f0713343c1481985ca591c0704783901a2e3a1a5c62905ca198c5a8954b03cf094c1b241e383c6595c07081e710561c9c40c834b021e09decbd8e2483cf35fc07082770f4a58b407082770f561e943d68e1f05ca00340048d7f04be1e0c2b19709021a0d94b0f877b036a0a2ca6081e68f070b940708dbb2ca909de0f18e1f05ca00346bf80e1221e223c6dd8563108e09dca2397230f0e119c24481a31a3a58b213bc0e1221e043417283a504be0d943f0836904be223c07088470ac61514172800d098e4da4b0f87f72afa10fc23387830bda06d40db972704ee2d743228beeaafb1e240f48b0d10d6287449d94fb863a48061668a709b77391c6dd4e1f9afe038470f87a52c5a56040f19201021e0d6cc9752019afe078c316862709e6133c33e96b1027e52bc0074e1f9afe078c070910f1c3e5c8cac0810d1c8e480431684012999387e0868f57001e15ac70f510fa41631e45ca87869c3f391c313862d1ed213cc267867d001e04fc17394a5295d35fe070964503c60384c428e1f001a0b94b238e6f221e511c6bf87ad0f5600842338baf0f1a04340b4815f03560d941b483950722552c04c86630c525c2c5cd4d7f83c6038470f82e52c8e443ca23878718f204346bf5447856e207a6bfc0e103c6387c1728e6f2c8e443c2a283a503d206ac1b283912a96198c4198b0d14e235fc58082cd0f8a63e2887d4fb221e218a70fd885300a621470f883106b218b4bc9800f080255f415b82b30f19387e007856910620d643168e1f08025c8a9e4c0b92587063c0b752598c4a189c08693c924152e0e2308b329033472c0704277acca2b2451f881914e9078e070827703c6158c9618b83318e51ec8e594471eb64962a23c0e103c6158c5c198c7239609dca3d92c32ece4966a238dcf001e574420584f30cfa4cacbb68262970703840f192c30ac609dc331954b170611942de85c50baa39948e597769707198c92c8727170549665a886630ac62bec7378e2505ca533492c95d12f2a58a4b9152c38ac62da431391cb24b320c417295d12e09078e07081e3105a1ca4395800f021e631c5b491e316a1078e0f1803d007609dc07095a30f56116c68985192c824964c6392c3001a2e3468f9500a5875604a3d8452a4b3590431780e103c600f401d95a30f56344c3fb90d503d24cf422d866516a24b0c0c59787171a20c4316962105960b9c7858453081a65b455c8acb148236740539258ac83078c070803d0076568c3d58d13101a1fdc86a81e9267a09dc31285452c823274b165641961a35fe53882cd2c822c0438689a1158a2b8c50d8d7eac8359046ea55a383c609dc07095a31eb658b4bbbc0e1007a00ec3318b51087a5e1c41882e505ce5334cd784611bd631baad1c1e32f0a568c13b80e103c65ddcb165785807a00ec2b48deb0c49568e0f1827708725e14ad1851b03655e361668a6aaf0b2da4007827701c22e34bc283912f195e160f1827708725ec428f9784af63078c01d8b6901c2003c05e97b1171a00843c68f0f06d20e540c5809910b65c2e41f80e72e155fb655c8aa514ee29745208bf515e95ec607081e304ee10e499e87852f0b14640d9577796d220349d7994683c709dc0f197772c5927664ec8a62aeef0384bb3d73d0ef95c8e3c48785056a207ab8cc7ad03fe1e22b2ad65531915c26233966b975e5956407803e83c703840f196458e4e0d2c3318b839c4a472a1a5c0e116d2472a0f1c34b01c22e0c5a89787106253340f187ab2c73115ca7841e397062bec0708b512f0e20c4a6682e5059619943318e2504ee0d2caa5978d0132008421e81e32c521004245862d007258840c5885d107e039c8578ab2ac532d44bc38afb0816186c5c0957d903e5b520f1cb8315f603845a897871062533413b834b03c6198caa597230916) (ReplayFast.packedGroup 6 0x35746dc85e519c2568ca4b8a7100d26224585858f0c5e506e1c092769b730aa41e383a50aba506c4188db90bc2211c42595a30f6e0bfc1974db99b72564c9e6541b874a0f1c154957d1b7335742ae941b1b722f0c5858a89279a007c3d988b3047229c41b881b7175231b44a995e195c63a8c51d53ef856e21fc35c93ef1aba1794ad1808f010a212c06e8ce1108e489c2ae95e11062587c471962cac3f157423687bd01b6163c30990072d4157869d295210f7a0224b9084a7005a14faad1c8470aba02242ca53ef85620aac01c908d056e15749f795a3106257842f0884710960224aed82ff0b295786ad18039056e423415582b127de21fc35c846d0aba20c46ae887f0d72587cac982e5001e5784b13cd5d2c5958861c082f2abc31eccaf055939aba007cb1687b31166564c174561f8aba4f3416f82e52c5a003c803842b0c42184c2cb933106c5568e01c82b7211a0aac15893ef2afb3574a60d5212c594fbe2ae8c9b1aba4fbca0dc8311ce20164031940f0c5e506aa3dc5e13405506e5448b0b06e229c4bac8a15115e352c65183a71d22030451d540f8aba5eec92f53ef9aba36e45e1801f27de1ecc11c88b315122c2c0db8a71175231b451d8ae312a6505a9f7cdb9178621fc35c93cdb11a2be29a5c6bd19012f0e3d88bc2a4bb11240f980a724ba535a982c80f26954926233920aa42b1d3c3a681df005a10d28e7c88b108d466699e8401241545d642486e91099450e40787e2a13f3f1454444bd8c5a189409a8fd2880f03840f184bd00761afc1e4810d258a58240c68885318e3da4006872b05ca591c1b083670ac6101c0d5838f27923c0423382c70f113da608683c90d7e00e401d94ad17ea15a416f8627080e373c84f4b5d801a00fc23388171f5912f60f184bd01c22d743d286bd007e0f1c950955d1ecf2214b164b5d83c612f435e80e11d2a2d7401f83c72542557464d888512e61c7cb164f01865627c274ac72b05ca00fc9ff881724912d760f184bd0d7a03845ae871f001e683c9054b5d83c612f435e80e116ba22146ffc03f181f0f1caae4b5d83c612f435e965a8cf3205c00784571f0112f625e81e301c234245ae8c0f0f4a37fc33c803e9c3f644c0c54dff81c21e9425e8b5d239612f45ae80e103c6342401f81e301c22054ac0800f17063a84a3d4b5d81c2078c68480090ad6043c5b4803f0c5a205426684bf1d422d72684c3c72991303e0708c0f0e56078c01f881521aa4cf444181a31bfe342424c4dff981e00fc07081e30cf320547508678981f078c07091cb001e2fbc88794c9007d2fbe40a84610f0912f60f180e111121aa40c68c810979078e07081e30a761ca4395872717de04340b68bb881a71c7c415845d0baa16cc2e0884d01a600725f7c0e117de14ec60791cb021e1c9c395882d03c631447c594a501c21eac29d871f23961dd43d68727105658b41c8954b0726336c9c38b9b107e17040588a7115660b348574cdb96a23da2607c1e30d4e038429d882d2396043c01f94a501c214ec38f87272c5a222c32c954b17364e1a5f7c0e10a761cac394882d1056078c33f8bef181e1484007803f0d9a043c2dd85b1294a019c426836900d20c245868ccd143a29c465fc92f1b4d303e070853b0e4e1cac394882d03c6303c01e800f021e31461e88bf497df038429d87270e561ca40f186a50d4e2fbc2338c0f981e31e4a23878a981f303c01f878b001e0ab464d4c0fb1160ac464d800e97df03840f1853b0dce1b8c35387270e561ca441685e7108e2134445800f007e043c9c394a520ea134c257935f1b752ee601c800f05ce2fd24e1cdff10d110f627c843c8f07148429287848a77078c0708783310a14ec00682e52c8e39bc30f8bef007205b4071881f2492484c66d453bb10a601407089c3310a1e0c0f1867f1c8e14ec01c86bb021a05b40078c51103e32fcb6a878f0f5a1e943d5843f080244fc3178bb91572303c5834c5195f6314265fc9c303c61e0c29d86bb01c219fcb91843f161a2ee66668a1d1332218656296910b4514ee07081e3310a20c4007803f10c21b34ae896b52eda14ec5c0836316a22ee4aa5453bb10a185429d486191161964430954b2f662ee6261862a93871e0c0f180e1138620bc2b485630c3e2ee45f7803902da0d9c07181ab103e48525f7c03f04b20d9c88782b70f56119c7d64bb9ab02270e070916301c2391c3c181e313862ee491d803f021a387c00784cf0fb602243bc89e29773270c16380e093871e0c0f180e11772223c4e1883105ce003c4ec86bb1e02115c21289e32e45276636695d12415270e5dc878303c60384b1689c30d9a482c88798cf2ba1270eb168bb91c8e078c086816d1c3e003c267913f1ed21f6c1b087f701c2133c89f862f0d7619fc4ec8cbf087e115c56285470b462fbc4cb899917d628742bb8869138532fe0708cbf29e1387e0b5816d318932fe35d867f099e278c89f84f9087a5d546d24bf5b3fa0d9a5dcc0e10f06078c355920b221e4fbc5dc89732c5a326c8ba4bb9901e09743f18c9b26c50a9e15582a70f0d1b9e37386ed108d25ce15682b10f0d1b8e37186e5108d1e0e0f180e1007a473c29085250f0a1eb43c1942110611e0e01e803b105e560430f93cc8cf31e0cb1641e381c2078c393871f0cf1233e55f940f1469185e5658a77281e)))) (q (q (ReplayFast.packedGroup 6 0x5b6cbb687dca6c7202c393960923de5b3c23393170f0a5a7415996d49d770a6c5b7806b0aba2d6c40587270d7a1afc5038b5d0b2e5f1402c936296df01ac2ae8b5b22964a841738e6d001e547ccf5429b80d6157414d871f0f4a20c475d874d085643bc8f787472db64924031878900722dbca1050ef8d7a1afc9244ebb8aba01ac67bc71f10621e948b18cbb85ce32ea14dd57f19ee43bc035855d01123aec14d97a700160034394883129e20ca41744ebba1de33dc044957f230a01ac35e86bf2db652b4c108843007e205c75d557f99ee4614035855d011255fc68497a709171ca45f7848aaaff33dc044855d00d6458c8c286bd0d7e5b6ca5693872b4e482aa56c65d270a02249054ebba69621ec43e86bf07960acc75d910e99ef52b467b551d82fa0f7aa56d0ef1086589aa0dc2df2e360e341418364a1df01ac2ae941b21de1c7c3d288c9085620c42c3961500c6003c0d690d52db61e22a0dc06b1f6643ba971c4011f0147be40a9450a38b1ca42335177ac522c2a877cf672c4d400639488309f671c7c8374ebb8f161ca4b5d4db98aba002c173810f330a02ec5b4858900cd353608693c899ef603cb1649b193624de265dccf7001d0f4e8f781a8857f15741e9406b9b72221458582bf1b7222142ae806b0d72172cabf8cbb1d763534a4a962c9d770afc03586b91b722214abf8cbb0b96157493999cf16324004317962d2a265484007883108560b2c8708069283629c2743c64914e132ee2ae92a122963a1a324c38119450a6e1fc97a680d70afc6dc88890aba3aec03585e10f6210c458d966b0d7a5484087862d28fa0a6a035c2bf1d7636e4442986315f236e44448ebb197629c43249433059a2b8c5628a9f206e2c0451d817f014e564c1d783b10fd61fb40358939127e309c4af8f3722ee3eca035c0a7059a504c0fa91c511d2265c984806b21dd471661389ed1e6e35b445d50ef814e471405391ed1662504a324cdb911123aec65d8a71059a0e045718ac5153e40dc5808a570e26535c4e88c2718da27b442b8f3712d20bcc2a985510c9243ba65dc55d057e544c6dc888505be2c644188723295a548405d8cba9d770afc6dc88850aba58b41e9d2a122960f4c743c03f1cdb157435e8811099a3d74316872d2ef926c60c581370276164a1e9c03b33e90afe2ae92e300920f4c2f2884d057e2e64abd9949016602c406694f5080252f401f800f21c213c426988132fa10afe54483d325c601242f2884d065a36e44448885163229c45858ae320ce3aeca4b85fb07022be49e683a714ae32643e189b1127224ec15f8c6d128a2554179972b05e90f4e9718db9110a22242ae85fb2dfa172c5cc9949239a3534313934f0c5e09ac5858b99013a0f4c54082d5074e3a1c13243d38f865474b229759141628547369621128622bc54483d3074e5cae1c095cf2d965a7c0be8195314d5bf66dc88852dfa2c2a75dc5e125c601246dc88890aba457c218966b163619742ca803b2d361c84a9096bd1d76220ab93c721021667a24f4c7211ce21574ce3969b08da27a400756fd9b722224b14565b801600341748f86a11b00fc8469a08a8c75a6c1e58c7928c54b8e6dc888511121ae435e86bf10e6596c5858b190bca4b8ca1290670f6259aa971cb190bca1574b7e92e30e4220c45038593010a5f4417452e38bca27d4971570b810a1652971cb190bca1574833832d109a00fc0448fc325c55bf658c8a7107025bf258cc5e506562c64044884cadfb17942ae93cd065a4e3c426808928ba2c642ca862f2df9596e6dc88852cb62c2ab35c55d0bc2457c2188b1b0cba4e9429f84a4acb736e444486b92c5159162f08c5aac5328ec5718ac5151265e4a0b551d94762b8c94cca891932318ca0b4db9a532596c6dc5299aa3a587c6dc855d1aba5914b14966b10fe21ec02483a51026211c1e585dd02ca18b4313934f2e121f5c317839d25320aec14681b72d6b5d64b10d4971422285449788af2c420f4a94cd7b925320f4ab35cdb90d7a1afcb35951d2c3e5ad2b84ca8d15ce28fc53a900515915ad66dc88790d7e0f2cb228fa32d360abcbe886a90aba2a24b588b4b0fbe20b4007862100ce01a4b50ca3b15c63e345624e6da92e284450a892f115e39b41e95629ac8a54746dc8f150652363477480490d7a1afc23696292cd761d443e551d9b725474b2dd2a1258a596c96b803eacb74a8496296552e5621eab2ac81127fd54766dc982f2a3a596c0248db910f259545e19066acb7211c42485e5065d59562ae96550bca211c3de80db3132163ab2ac32f10921ef406d9974aa3b59146dc951d305d591682d86b9334221eaa8ec55d1b723e24b2285e1108e012435f887907960abca8e858f0b262c9cb6f5645ad3615746dc8f8908da591439089e92ea159166dc855d0f7a211cb14887b2d9e204cbd383cb292665dc9a081650b125e5ab14c55d1f121afc43c83cb055e5474b149641a30a1f7ab14c9e32902003aa8ec6130fbd36e62ae8db90d7a21fc43d8d5d0a3e547424c962cac3f179491355a386526392a8ecdb90d7a670a6dccdb9103a547443d5593863e318cae7557da4ba209c1ec511596ca318c88a53ef879621e40b2862d32a61d1a6dcd3ef1b7150ee56e8a3515063e3455f53ef8aba1954cd986a9287536e601c855d27de21f4c9d83c718f2) (q (ReplayFast.packedGroup 6 0x1c7c14d86b90aba122c40a88170ee6340430d8e970e9a53d42c385be8c370a6c469848b102a205c3b986b91a0254a438f855d01121de4a7b861b2b36340a680c71f0aba20c431286272fba392403199452ba25bfa3b9c71f0aba20c4a8982e7001e10ac68087a92b4d122e469829b1c4a01acc9d877309163bac38f855d10621ae431286272cd665dc0b28063007e022475d47739c4a1ae40358e731d56197c3b94a0782161d1a469d73f2c5a0a6c35c855d0c4e281c3129185328a058c9ac8c0d08c6003c8e58e6f05c2234a503c29b1c4a281c35c855d1ce6205413b91cb2e7e189c92c810d1d2939ce35c8d0900d615745b68eab007e197ca124e258d721574bd68c052fc6058c232846317264d8c9ff8eea940f5cfc14d86b90aba189431391850ee6281c3bc96ff2ded281e35c940e8ee7157435c86270c4a01ac6848b69021a37acac9429b8aba1dcc14d86550d52301459d93af2c1205942338c79262d0a6e3b98e25140e39643b9829b140e5824b67880b0e4e157459d997708ce02243c24a078ee615745ad880b0e4e1af435f8a0721de3dec2338baf0112016492f4e258ee60a6c2ae8e252c125b3cbd3960932ee3966405887b00d6122a712c6bd0d7e2d743b987271016547c0358e5908ce002c7124e59af86482a3b9c55d272e1dcc9358e590caa3a5c3124e59a85649ac38f855d10621dcc9cb829b00d654fc74b86250c5a19840318e730e9a00ec21596db1cb250843c44e978e3e4cf474b542ba4d61c7c3b99397053601ac2ae865f0c4a5a7499e8eaea4d75174b9f806b272e0a6c2ae8625230a4394469962c9cb3472ca15800e91a7157431291850c4e498482c909d00ae00ec01684d3001a1ca472c4773a72e0a6c035855d0ee61c7c3d4883101125884330865f0caa234c40a86552a521574418875531c2074c681806305d1234e035953f0aba220c9359421007e39cc46995eeac431dcc044855d0e3e20c49cb829b00d618943138063328a497c2c781011c92003c261802f2c42177cacd8094ad3b157431390e5328a0404a5a566b8aba189401e80391d5e6512935c03b02ca1d1c316800d0e5210049354773ae7e1dcaa9fc8171d551dce3b9945d9d6258b2a07d97711053ac64438d5c8ee758b4035855d272e18948c290e50c4e0a6c93096f732ee015c84e803b110600b43b98eb109a54e5e9cb90ef2e7e503a8e2c81703fe1e1c8e2878aa1df1c7c680842b21dd503ea8f806b05361af4a07872908ce4e5c40b878b03d207fc5848a891a2e20f44fc8b3f1d8d503e9cb86bf0d7a0a6c2ae90ef241646641fc97c524c258b29cbc06b0d521e3c9cb862f0cbe0a6cb16871f0d7a1afc5ae855d1062503c00782e32ebd503eb16842b161258b4585883513f6309cbac98e10ea94e5e35e86bf007e1af435f8b5d0d520a6c035940f0e521c7c044945d001e4e5c92f540f902e1af435f8b5d0d520a6c035855d2a7e20c4b358467281e2ebab35c55d2c4154fea9f962cac5336f4546553f8d7a1afc5ae86a9053601ac2ae97b7106254fcbf487c12c42003ca07c05900c6503ab10c00b08564394174553f8aba5aec1fc84012f8a498214dc29b0e4e202c950951f1eba38ecb04552b8116506a5c1c729170600faa46c3c732e2003a14dc29b00d61574a468d092a561c7ca8987a910620b9ca9f865f0caa3aac40a800f2b4f157441882df2a2610ac01f83c9021a088aa9fc55d10620b9c68486271b7e614aa95c29b01120a6ca468d090aba54ac32a8c050c4a2da40868deb2a7e58b2a95d52b2e7e01aca468d09053615743138b69021a564ea9f8eab2aff205401f553fa99620c43b9962f110554aea468d0900d615743948b83007e4b14086848b0c4d523635e86bf007e523438f855d10620b9c03586a90d7e1af45ae8f9f078e5574007848b0856224ca56c863343206caa46c29b01121afc35e803f00d61afc35e8b5d0d5215741e3955d09165234007810f281e4e5c2c7548d80d61aa41e3955d09160a6c3e08f9f0e525fa420081b31125122e32f88928537157414d94ad291a122aa56c71f0856544ca9f448b9a125e9c8c2848aa91b0a6c35e86bf20ea3a54b6d920b0e521c7ca56962aa84b18945b48eba97df1ca45f7429b9a020a6c684855d2c5a197c313862516d2043401f8ebba67a1cac6df429b9a020a6a6ffc38113292dbe0ff95ec85372dbc14d980e96df01ac35e86bf0d52224c6ff429b80d61aa42fb962d0cbe1af435f8e950d5215742cb80851f3e003c3949199036501ae035829b16de1ae47134b6f8536178403587ab108e2214444855d16de3aec393880b16b61e143c3845708b606b400780591ce2017c2ca8593091a281cb0483a518f2057c07396292e113aee14d806b0bc22edc3d58f67108d2dbe14d85e100d61eac423888913e615748b18b6f1d763424a46803b102a116ca958d131f02080c4169725001e509410f810f017612ac2c68066a91b157413b972d0aba163c32e800f0a7e115c2524ebb96de15740359163053617843d588470d7a1afc43b803f0cf20b9c0878f6b2c2a163a14dc06b0aba0a6c35c8b992af611942318ebb26c6202c5ad960900be003c1e797d0a6c753d426987470056523275dc06b0d7255ec23184650aba458c5b78277001d0a6e035855d05361c9c4058b6f26c61af435f8ebb007e) (ReplayFast.packedGroup 6 0xe47558ed98aba197c82c93af2f4e10cc2488cb49d77184cc004a59904e0d0a4f4c06b13d22c224fad5290c263f0a4f4c29b13ea3aec57c8a9f0f2e616c35486b900d629642ae90e513ea3aec35e86bf00d61ae43548893007e048c14d881310fa27a415796409d771afc35e9839024529664fa829b0246234c57c8a9f0f2e20d44fd8c271d762964317975a9d771ae414d8af9153e19fc2068eba94b301ac35c86a90aba29642fb858e94b3048c14d86b90d7a1afc4698a59098e61d423689e31eba497a52cc55d14b127d632f885b0246234c32f86a90d7219fc14d806b1db2131c7bd85f7301e43d44fa872110c6022409e8e789ef7048c14d867f0d7221cc4698ed9098e133c57c8f7b081a3aec54f4f7ba4c23d76042808f2f993b6654f865f0aba5f14930840d15f23aee5628e758f2e20d44fc8cc5140227544b884491db245c469d847d2322013c05588230a0a4f52469d2a12a3d0e760eb823882470e7414d855d0246195431293f52fc6234a6f5c797153d234e0358b0902460a6c4698deb28ae2a7c5448af90f2e20d44fc8b3f1ce72b146b58a3a9bd7048c75888d30d9e0a6c2b785fb16022a7c5448b0b15f21e5c41a89fb30b231b453887eb0fda60ea469ca9f11a62c025c2c3b11661234e14d81231d62234ca2b8b0b0d9e15bc2fd8b8504d620e44fd8a0113f2280c61389d5198a23b457c87971bd6215c5628a3b0fd64f9a6f5c3850e261fac5628a3b117611246aa990f0ed92e161ce81231d62234ca2b8b0b180a041c086810f0aba195431286cf0ade17ecb649653005e497c26d84bf00d220e44fd8a03184e23b45c28857158a28ec3f693e522092e161b483e5001d234e5808a9f0aba0e740918655180a189408688d31d62041c367829b0ade17ec5c2826b15f21e5c41b89fb184e31b45388d3907020b343f593e930352e161d1802f097e0f94c9248d382463ac4585461b83ba1d5a091c12300d62c22091c8d305360e74091861b0cbe01ac5c24bdb887e11dc73a4b859126558a469c8d305360e7409180490c362f6c69f95290c5e2e1442b92bf03ba1c9439183691be2003a5edc29b0c36197c0918afd15462c143898797159211245468ae7106a27ec50089d532d63302469c61b0cbe048c14d862f20e62bf45738ac915462c1453a8a8d0e261e5c41c844913f6280450289d5115e37dc3b687fd11a5048e035861b0cbe0e7414d855d0ade224c5ed83a5078e0f2409182df2c5a3faca608830824737ac41c89fb13f228146368b3f115e2b8c5858a7115f20e04ae782cd1aa200fc0fb82f51d46048c0bb804309fa41da5edc39d10fd039601080e4953344a4b1447658f221e5c54c461b853615741ce862527ea189c73987650aba0e74312806b0c36224c75d8bdb2e2a5cd41e54bdb85360e7475d80490c3601ac5ed962c9d77186c03587650aba0e743128627021a00fc28f8eaa9bd720e44fc8b3f29f5186e03587650aba0e74312829b1bd6012430d8bdb2fba3abc01d83cb110539e6017886305161d3a30dd1850c3537ae1ce87650aba189c3128b69021a37aca65937d2c5e0d7caa584bf007d39ceb7699ce9c930f1c4414765807a0e7414d806b0eca34064498e7910f51d9601e85410aba0e743128eaf0072189c14d806b24c2603cca2813100ae0f1c3b28ef3012a173468094ad2a42003c3aa874d039e1efa680c3c72cb22c5c41a8a0113aa2be444187f72d721da25edc55d24be163c2fb808532a9234e3fd91b887cb0b9401f825927fe0d7a1cec06b073a18bc32f83e51612616441c43e5873a1854a9486bd07ca4ffc13343e585361ae435e846d07ca0e7430990070d7e523401f439d8aba0a6c35c86a907ca234c5ed806b1a02036c21596151c9262242c985f708661afc35e889307393926007872533bd0e760318105007e20c401787491c920e745f14e49807e21f4a9b82ab051a0e761ce942d2799340603586b90d522f6c6808b0897b701ac584806b0d721aa41f288d32f6e17dc72496150d7e5b1403586b90d520f9446997b70bee3924b0a84331aba21cc43b86bf0d7a0a6c2ae8063020a00fc418802f0e12218c1428289057207a457c8ac5153e40dc3cb8bda9c931574872925f011e0214a9094b491a70f9414d806b1612234c06d9075085610ccb0a9387020e00bc712c00f1a07074c68548d380d6234c35c86a91a0315748728b0b32c629c2469c3e50d523e7c35c806b0aba544c4699075085658aa469c55d24be163c2fb8085295a003a1f2d73f07ca1afc14d88d32c2a5b1cb16461ba1ca2c24544994b14e10f96b9f962d00d60a6cbc4861b105a547c46983ff0e6209641af8369035e4e1426d8b170d721aa435e867f0aba15bc77984ff10e62c24b8e8835057627e45028cc5115e29c456282cd1daa0f944ca806921f6048c2c985f7017e01f446d88a3038a2bba469c29b00d61aa435c855d24be01a4b168b0921ca2c5c3b9c83513f631b49cf8a708c375e24b16861b2c2a041c83a93870aba20c4aa494ca8c3758b414d86b90d7a11b4354806b0aba20c4930980f288617dca65808f2a3e102c31084c3170200ba245c9fb140a309c45799112eb22b9c546914d14e90a6e14d848b0c361ae43b986551cb11dceb0487270aba2cec313997702ca0224887461b90161c9c35c8d091eba2db401f448b91a6))) (q (ReplayFast.packedGroup 6 0x125e0358b091532005424b84312c592a6600a84970862074cc44829b00d6157432f862721ea1894b3590c1093e1274757909d007600a4088800915322c5c41a89f90666082459f95b119312a6624b855d0536197c3128eaf03a647ba24bc06b092e2c224d8ca9914e9125e14d801513620de4a9481d3202201243a687250aba1c8c007882d0cbe125c3168b050e8e51f4252803b297a178c2c49780892f404431780570b2a17244df8497107126c6b9f89b0960b146c200874693630a6c00a855d0c4e4524b164453aec63b621bcc55d30ae44a20e9c29b06f2114c7f589b1160a0b7ca94838d0d92167c0e9803e960b0a6c2298379002a10c44d88feb05be15743128627021a2c14016838d0b3e074cca84b059a5e64922cfc3c731f5114eb168cb906f301ac584829b0b3e26c400a843106f254a42ae84530b2a2c140e9810f010a18b4a3e851b094a129c3da801c960b00542cf84310aba114c2ca8069053609dc53882cd2a42296e3a687550f1e06dc5fd44538536167c4d8801508620de432f952900d6114c0e98d0088a700542e485e3001236e20e9c03d002a10c4a9084530e9a074c12982e52c9526c65db801486f315743138b69020e0de2364c3c9021a478a2cfd73f053658b400a8b690927386caa6429b80d62c2400a829b086219fc8dc862f2a52197c2498f3d03ba167c3ab878f106a27ec6138265322222a4573459f8c2a54a416f838d294a547a24bc9fb184e5d642cf8b048927125c03591b90cbe184c30a862f002a0a6c21886b90aba1b242498839136227ec5018069184e23b4bac995893633e8c41c806713f620b4613874d2eb21ed43d39130892710c4aed84312a421d343c787b50f4e124c41e900713f6003c613956b22611b2624b91b90cbe18bc00a829b0aba10c42f18595010a548458d878f2eb9125e8dc9529002a0a6c21886bf0d7a157424b803f078e093c64d95db0c26005421883c72a421b243a68493200d125e8dc829b0d7e1af401f8015086215742f18595010a184c35f86b900d60f1ca9086c91636401c3da84971bde26c22cfcac915fa296c54687130b3d496638f8830a48360d458551ed8f4e3a5a8dcc015053610c492f80690aba43cc2f186b915c62b1451d883902fe280c4769308a0e74cc4431429b80d60a6c5844d29891a08e214dc29b10e6589a364c6152a52099ca46429bae7e1afc35e803f002a41cc14d9481085a630cb16429bac5a0a6c35f80152f6e1b242119615093a12240078d292d8d1b262ae806b002a41cc364829b0d7246e492f46c98f1e2c5c33c91cb0d9146e6c858069107a280c47696a12b693e762008f9c926f24dc41844e989d2138c36c51918f5e07fc33c872b0f0d439622b840aa0e70a6c00a855d20e654cc872842d311258542c98105093a127c017962d0d7201ac41c833314e227e45448b3f158a233c431885b06d20a24145828510ee2eb415c823f03d25eac51248cfaff2233a872c00b0d7a157492f97c509a658b483bcecd10c541ce14d86bf20e65854990963ea0e7005492f8379027a58fa712c7bb003a12a270dc02b085a0de24f4d1cb10610de62ae858f264e497a14dd62d0d72005464e886306d2552c1c98395085a5c84930953300d220e44fd8a0318da23b46d3812394d22994ca68a26802b01ac5848379024627a400a8655275e301414d855d1c36012483994d102163892839c1230aba005432a8b3b30ea00542ae89e90caa1894602837902462cec26393af0e4260ca70dc9e9002a048c32a855d16763014950985286f3157409180150caa27a49d78c0506f2042c0078f8913d200542ae81230caa2cec31284c70a7a30141bc815b0dfe177c9d798f486f327a400a855d0caa0de48398122897b42442ae803d099a12f400787df1c36022c98d97daa0e74ebcbd399449ebb1c849204ed982ca220a73ac1dd21010de64f481232b0a4a847368b3d33f100564f48123053615747ae907720e600548c88e7506f200ec8c0862f1bd630a2368cdd914ad0de609189e9053601242ae8f8906f201ac368803e9ceb048c4f4829b009215747c4837916151b46449946e86f3157432f8b451db1005614d9077024601ac00a94d531522c5a00ad07700d6048c4f49073053601248729191153e1f0c00a872106f21034c70875286f31ccc41a8a0112e227ec6138ac515c62a2481b8e75231e11f4368852f10ae0de499d43d5821618b200ac835140225c44fc8cc513aa27ec5628ae3151240dc5778c870e160b54cb481f303ea26841ea91ed1ada00528c8c29b15f14396035812313d241dc839829b00922c2c2ae865f20464ebcbd390e49cdb20442668b8f1cd946069d7862708d2058c5eb51298aba4602877cd6d134141de839907713d2048c14d806b112643bc4089129232221fcb67816908d230328c8ca9f053627a4839812321de2be46f58835140227544fd8c2722521fdc024855d23225d6431793af0c4a189c2638101021600bc0078d0315de61f45625191a0e641dc58551299eba048cbbd90efa0e641dc035889313d221ea83bc29b13d20124091855d0cbe189c3128ed9098e04045a2802f0e5e218c6818369230a20c416589a914e141ce7ae812313d2561459e9073102267e2839c12313d2561459e8f7b80d63aaa59ec65f16793d76035829b13d2048c95080491026) (q (ReplayFast.packedGroup 6 0x686c00744bdae9e224a24fcaf915663b2c54f4497892e0f1c35e86b9093e002c64d8467055a1e2a24fc6bd0d721afc5ae8497078e21f44498f9f001e472c7c091992db606ca24bc3c7092e224c43e44978d7e1af435c849716ba0b943dc87bf0fa22dfa24bc78f1f3e005435c867f2b020224aa684fb0de6188400782e7294a0da45848067906a27e46628a711566019c04e849e80cf019c0348496893f422c5624497859a2652237c16911050afe01c803d2c121c9c887429baa6220da133c9b1161d074e582862c82470f2444140af803608e2035c3c704cd005605786a9002a30142ed806b00ae2342035c1d30aba02bc3548655275e5d1c0e980af0d52157432a8b3b275e127c01f96ad2c1202bc3548eb10aba074c32a8b3b33ee0054035919516122c5c31284c7275e53b40349497106e27ec6369241303502be0e9801500d615740918431085a125c23788cf162e186c171808b05360afc02488d3097a00ec0858ddd0c4e02bc033862f0b0e02d41e98d01003912f601f8f65102212f4a9448d3802a048c216849703a611bc14d88d28c3701ac00a8123086211bc4678497085a108c0e989f50fee186c0078ddd0e5e0b8412a81d1036a07a4bfb461b824611bc30d81d3126e00fa4fac12308de186c0e98015084610b449b803f001e42446ee461b83a600542118937093f00e4c0b446f892e0054091842d03a6157435c86bd0d7e11bc171808b007e204c4fa95331f46019c31081051f8600ba24bc61b00d6048c54588cf002a10c424f81d3092e0afc5848b170aba2a64408803f0216189c317975c9533127c5458f7a8c3701ac24f8a8b0c36074a467c015085a10c40e9855d1cb25824393880b16765ab454c449f9516125c0048015024610c420681d300d6157432f8627168a559ca9996f700c6015c5ad90f50b92127c4674cb98f3e295a54ccc79221e46d43c64a8b83a61af435f803f25422a2c35c9177002a048c0e986bd092e1afc01f842d307e54cc75d802e9517074c35e84970d7e00fc40992a10d720024091801500d6197ca998a991516525c2188b170cbe103441b89fb18da218c0448369119e29c424f82f500d243d2467cb170666233c545cae514e62a2c5638a3d074e4012467c86306d2548c8448a71119e4dba54cc0150aba1c9c5ad805921ea122424e8784892f074c2378497126f15747368a98892f01ac00a812308de125c216842303a624dc65c99f7001e37740148b091b72025470d4db98aba074c00a8123084632e4007893733ee11bc24b806b0bc651e46dc4e1b885a37740248431162e157441a89fb1402309c4ea8af921221fdc71181e92eb638943178e1b093e164a712c1f314ad386e0e58e1a9c4750045774e1b866608ea6eed22b269d36e60248431162e10b420685e3307e0f4c017801b161220f44fd8a01138a275457c90910fee2bbc3858a430e86070c52b4cb9802a048c211981903a5273e40987dc926f01ac00a8123086211bc24b842d0846074c2ae865f0c4e24dc0868101001e0124017872f10c6525c1b48289051620c40d689cf066608dc83348cf906a27ec4fc8c6d167e3aa446797ef038635ac51249cf8aba197c2188b172182636c0348995161124de2ae846f0cbe189c0918015085a5b0449b48cf919e29aa49bc02f167a044224bc015085a108c21881d30aba3964b04872710162cecb56910f236a2eba237c01503a6048c35f86bd30ea108cc0a412383a60054035855d0246125c31795290cba197c72c89371e7a273c005808b0b2a172465c80491cfe2c5c680846f102212f2237c53f08de3892680c1d71be20da4680883515ca2a2c5878a3d1bba215a680c9fb13f2309c59f9670997315749508e6d295d273e00a89371e7a074c09184971cb21974a94806b0aba34040248a991cfe14fc4e787f7197212942c48db899732c5c21f8b09197220d26dcce7f13c612a4712800f03ae1cbc17082550626087c0da4d018cbe0afc0e9493783a6048c24b8e59126e012473f849703a6048c49b806b1cb2197c3178b172ebd32e650089d515f22feeccd8768939f54a4c699092926f074c0918497126e197c4e74a9980761334a4849cf9cda67e249bc1d30cbe234e035861b90263aaa24bc12303a60054035855d16764ebc3128627098e186cc85970f290245a492f802f00d2234cc299977001e582439782e103a2095484081b503d25a8c3fb943b139e125a469c0392542044230dc12306f20052091c1230c2654a40e998012a3d048e30d86b903a600542ae88d30246642cb87948124be5f1426784c728fa3e740178e750d7e1af40e9801500d6389401f800f04a21cbc17098248247048ca8f47518f6a1d42091c1d31026186c2ae925f2f8a133c35f86bd02461c8441880593029048e35c88d30c36157492f8069002a163c2f1806b0245234ea8f861b03a6202c393801500d615742c7925f16b64044be28059099e003c8c881ad1c45186e46981d282472c5c091849795ca2a2c5638f8d1479114e02c800e824720d450188ed2b6a652c09141d383a600548ca945c83a700540e98431092e10b4b16829b8cbe630a0e9c49703a60a6c49b80150aba2a6402484530c3654a2229c55d0c4e114cca24a99a3da1c7cce390e52ea124deb16849703a60a6c2ae865f0c4e4164229855d0cbe4984a4091cb126d) (ReplayFast.packedGroup 6 0x33144dd8e8b25ba215c87d86d900f6138c1c18fe480cf1ae456288d3002a19fc03392a109ca038435e9219110a233c544801501c2204cc1383a7187a0b5430d8a1091a7019c272801501c21af490c888516151afe39387ad26091af600a80e10e4e204c35f86bd0d720acc157910f262e1f8c3d5949889cb005435c88d311ae19fc03392a109c926c669f95d8935b2a9c55b8a7b06e20e9c41c82d527e227ec4fc8a05128a2cfc66288af223e0d041a18fc5033243b45d544e595f22acc5718ac515120e9c58584e51715235e03388d3119e26b43908b1711ad26b603392a10d720054469832510261afc35e89ad0f1e2c5c8118cb52fa25ffc53881b72b022d44418886305960da460349ad919e234c46b4937ae3e32d246bc937002a19fc35c828f00ce4a84192883513f2331446b8b3f158a669c57c4963b34e2b7a49bc0150cfe1ae403392a1064a20d44fc8cc510c1235eb428a8514fa168c2d280a9015647fc38b82d72a5d234e584883900ce005435c92a10cfe27e459f8cc51512218421f931703d20e9c84f47659a7e64e233cc37113f627e462f8945198a3a2c3f687eb11761d944d085a305ba0b6c33c476591e2209c2a98d6d048e5f9a33cc44d112d127e56f8797152d12363b28a9b0f3a2baa1ffcec120d1019e03383ff002a101c07086b90cfe2accb488ac516022bbc544870d091a127c780898b1475127e3d58b0115de1c3456288170cfe29c4167849e891b2a7c20d82d51aee18bc6af982687ff005407088170d7e1af435c87a50e3e3eac1ff910f0f0e55740ff8201110a1d34ac096db091a12244188679085e232402f806300b20cbcbdd80e7027619f230dc547127626644ad831d20d21c2467c449f874e3ab4414843f128233c43c543ff802a038440b86bf0d7a1ae43d2871f0c3618547d5406796121ae4562849f07fe019c00a828f0cfe234c3c78ab315f237ac3cc8a5703b62be42a3883913f233142d290691b2202ac0548a3b23fe0c9c00d81912111234e033849f0e660ffc1758015051e19fc46b8ab1106a2b8457b854713f2280c66289bb0b4a41a469d9333089e234a46bc49f0e661ae41ff806705d60054147867f15662b8cb488af9106a1c4c50089f91406275466289bb177e16948348d3b2666234e2268835140626ec4fc8cc51b2202ac0548b2d11ae258c03d8ceb09d210823e8c553104e2e14718449f8d722b1458083ff162e005435c883513f2331433f8067156627ec5f58547093e11c450189bb14022754b2c8ae315f22bbc3f28bbf0fce2c2c9ca8c9d3329127e41a89f9198a127a1ffcb0900ce0ffc35c87d1158a233c3c788170d7e1af435c867f002a2c0454488d315de186c54f91c50f46295a469c8170f3a1c343cf8a9f14ae044421f949f20d1233e00a8ab28fa3005435c806707fe20d44fc8cc5167e27ec40b867f15662b145449069087e0e9ccc882d519fe0c72379cec71501188656e8a810c3f1c3480e461b8e3e530c3d382012416560422b960687ff205c1e382df10fa0ffc4498c47021e27a2033cb0900ce2c045388af9107227ec16686b90e260054b4889a08aeb2de42d24497906a27e46628b3f140227544fd8beb2cb20a3c5598ae32d222b145808a7115de2be48aa8fe3177e1fa445d9297118d019e5848497102e019c00a86b90d7e1af433f85750f4e530c38f81e903fe08049059497066220e4ac0867913f22cfc662901110621234244805900be0c7407583a72de115d6538969116022bbc54488390e1a63f44fc45018e1a63f224bc0670a02125c5844501878e0ffc35f86bd0f4e3a5433c82e724b1125e1e3881700ce005435c86bf0d7a19fc24b878f1d2a19e464d82ad0f1610fc5e68860892f005440b806708e21ae4147867f106a27ec4fc8a0317d631b466289bb15662b8cb488ac5160229c457788611fc666b43f4843f0a02099c0888a5684cf070c98685752b1104463d792aa80cf005435c806702220c9425e89ac8223019c00a86b90d7e1af433f8817022218bc133871f092e224c43e910f0f1e5d7a24bc71f0c5e1af435c86bf16ba560400a86650cc6481441884970e3e47147894497802a1ae435f85ef0f52008419893792961099e58482670f1e471468b4267906a49bc4fc8a03198a26ec57181b3953e3b0443041118d7a1ae435f8b5d2b02205c03380150366224c43e83a5056629c4b16871f2bda1e1c3c6878f08ce1004005862b2f8a02f40788111025e5d841338b092c622b8cbae8c2710aa5c1a0d9c4972d7e06ca24bc8170d7a1ae424b871f0f0a1856b6d874c892f1ae435e91c50d7e005401085ef0662125c9bc8486892f062c09c886283671af435c86bf16ba560403381b301121c7ca5a883100560ba400580631b0506ce35e86b90d7e2d74ac0881700ce1f040ff81b303fe20c48e5872910c63b34269862b020a0e6c16197f0836720b43c684670802002cb62862a80cf1ae433f801500ce205c5388ab316120b3441c8ac513f627e42a38cc515f227b47b04067878e0ffc00a86b90cfe21f44498615092e06cc08782e7294a0da45848067097b37ac57c41b3878e21f4449861507fe06cc25e461596a218545c043ff905e187c5c3958083670f1c43e88931f3e0054416952110c6552c1ff81b30de618845c3800e87ff0ffc21c44bd912612f4315883105ca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c40a827710fe0054029957f021a472c313862d188e1d1c582862f10b22d4441883e706c609ac165824111ae1e3c3d7926f15662c24580969115de295c53888351b8e1c3420e826f1e3a01e44fd88bb2076225a46bc39f29e112560338883102a21fc02984952a261c7c01f810d1772189c316896307f621643aa828306c512560338053002a00fc08686270c5e125435ecb090aeb2bbc3ce8a9e892b49bc559964f15dd0aae5558b3515b9014e033801500a60384a6482ab00a6019c24a8563002a03848928039102e101ca6482b311a621ec1d2803d26c61d1c2df96bd107e1764421910f003e20b438f872b28c627dcbb5449580ce00e400a805301c2205c20394c90566234c01e8495057e484c98b4495807a005402980e1102e019ca6482b30072101c469861b1d4258b2199c00b31c5014e0298b0885571c9cb58405380ce0aac40980531d5503f616a83712b6d014e07e803d00ce0aac40986bd0092235c58b80530ac63bac1d282b305525b3c199892115f22bbc41a82d5168627ec4fc8a57138a2cfc18f809d17ae16fc2348495091e175c11c85752d25248607e8a888667158c00a8049155e29ec55682d5106e2d0c4fd89f91492271459f831f013a2f5c2df84690bae123c24a823d04720ccc2bac1b703ae2d444d3439f873e51f42ba94b709491af603382ab1026532439394708557019c01e80fd00a60aac2b1828f007200545598ae315f22a2458083a70e260b5441c8b4313f627e4502894513422cfc457909f063e07d404e906117ae16fc49086bd0e8e11a407885d7067e28ec16091888d7b002c35e45a1874e2a02155c0530ac603f401c803d00ce0054a648817074a0acc46993630e8e2f5c2df80f12d7a11742fc82ab15de2acc5448b01153e1c345be82d5107227ec4fc8a05128a268445787e706860d242a5827b06de39da155c71f2bda20c4b038d112ec103f62d089b3119e019c68483c7254200e401e88391402275402985631dd609dc3fb82b1055627a4a90951301fa003cc718963005a0e4caa6828d0c5e07643df874d081a22b441186d093d30f1c77587f7007a019c950856304ee342401c9659162e1da421f8bd70b7a53f405b87b901aa035c6ec908d14ad014e0298ac49367019c6848af892c72d44bcd405380a62c2233cc01b25b508664b7833e80a717ec00a806700a608644d9867913ea012457c89630e422c2c5718a892222515453889fb106a1e646048a5692c708644d9859b12c519e62cd8aab155e2adc53d83a710720dc49a289ad0e2619e2037c06f0f222a0c56e832586e20e9c9a2406f8a8e20d44fd8c2713d21914ba1883513f62fac96e8415083a106c3228d8b0a8e27e43468689140626ec59f8a0113aa1fc44bf88a5119601bc4bd91af064a4e224fac2191366005458b8af915de20d44fd859b333127a65408add0e1640724d9c0530b43019c1e395b8892f0c643b6436d8d1a496a192c68d0e16151c2d080a90eda125c59840538b36086400a806700a60124192836d11ae258e544883916022be4389801532e5235e01c803d10261c847a397d12ffe56f4c19958122190db646782190b36005402983250a8e0a3c43285fb162e20d44fc8b3f198a104c57c8a8905aa3b14462836d0b45231634483a729c6000c01247d197d6151c2cd8a830e163f8cbe792c905ae46bc8ff8497882a2312209c547106a27e46628b3f1402275456f8a8115ba258c38585a31b562efc4d9405396120f1c10c8067092e39241588c9b2a42014c07ecaf91bd61e642098a5680a7125c1e380671c920ac464d95211de61fdc46792a1066e086414785fb106a27ec5008a0517d627543e88af925ce2b8c5808a710d1a1a2438996971bee45544608769153e23dc2d0841301fa014c8268a568fa308644678547106a27e46628b3f140227541e380671c920ac477987f725420a3c2d285a315f21f4453792971dfe2dea3e8c36d2d2d125e1e392a10432005458b87d105623bcc24b47d1878e1ae60338882892f166c24b4621907a28044fc89d5167e4b9ca714575a8fa57a2209c7b51ec50db6226844f0fa215d210cc81700ce532415980391a12234c46786210d722c24344868d074a0a3c2fd821900820096344868d0a8e20e44fd89f9140a2fac4a28b3f115e493c46088c711ee03ec54482d51f8a0cfc6b5802511750cfe1b683dd04da0cfa012c8c111b620e44fd8c6d17d600943218dc7082601ec0c98d48843300f42cd88170566186c1d28759051e00e48e5800f0f1a443c0c88b5d087e1e3c2389191043236aa45bc36d1135086641a8a05115e27e459f8a01115627ec5f585470152029c9278037165a232c48688b7002e235c7e281f9043241b420948d7950629147f182191135234e00587290d7a1e3235cc8cf0b36019ca6482b3102e342401e86b90016186c5848817107227e46629069087e4c5cb9d972f15111ae62a394c90566205c01c803d23961e34887843f0f1e168c4af8a031ffd188646785470b36019ca6482af0566205c684803d15ca20e44fd86b90016186c3108edd15c11ae60338d0929920acc35c82af102e00e401e91cb0d7a186c31090de8d7b15a420094908d73205c98b878d15c21c7c310461b8e3e557a272c7a50e3e482a033c0672a3d138e2a38db71a8220e46e389fb13f2280c62f8beb184e) (ReplayFast.packedGroup 6 0x2cec6e794de80df02bc0378015004a125c3b2875b002a26c403380490bf61f0c192872104322b8ca2a8bfc84332b9c10c8a8c80df00540128497015e1f0c02988650bf61d6c3b289b1064a104c192806f0433151c41c89fb13f228145f58945167e3314457818b06da0b541d38ec5249e0c7c0fb81f5165a02a44798219217d104e56e8791082501be5408a8d309200fc5418839028a1e444fd89f914064f7c66289bb083a1fc40c584e3090a0ebc596889b00de4cca192caab156e26b41928a7a8eb7009405780670df3202c75546b990720b5489189fa890b151c5408a8d30922a0c41c89fb13f228146e38beb167e22bc24292dc8c4306ac101402580ce02bc24b802510225142227caab14c645345164025958a02bc0338497002a00944058049089e1c8492a8cb50e9a525c0db840d107227ec5f58c6d15663674317886306d20bcc538444f815e00944058b17002a125c22787f70f8621942fd8835082618842a389f9198a0db43ad46218a8e20d44fc8cc506da2cfc50089d5140627ec5428a8303164b9ca0086f916620b64718444f802a20d450089d510161fdc53d8aaf155a40243b4844f0c41009624b80af00a6019c35c88cf004a01247ae85fb10ca005424b80af162e104c02983cb028a1f0c544875b8eb62be2209c83513f22cfc2098ade804b02bc46780670d72014c24b83cb240e1d7426396cf074a1c9c41c89f9167e00943c381e9266a3f143af4025907227e46628b3f0e4e17ec5718a8905aa3b1418f81e901521e3421f846720d21ebc01281ef14ad1d7e52f91fd26823884431475dad523884316475b906a27e4662818b13f62cfc50186f91f8a18840fb8767118a41a237cc3a7075e2cb446589770fa1104e54085a108260b540fb831c8daf35a46a14497892e02bc03386d70dbb204475546d7a7fe125c03395b88d1b20443464497892e02ba346c4cd171e5604c5b82570fbd125e0298067092e20449ff803f1eae04340718ab5001e2da4cf88e9315f5125e03380530246220c01f84cd2f05099e45f88bb113a099c05491c68697189c419882f01120d2c5fa40af815e2c221cfc72b13ed02be00a80af073e125a2f7c0ad0645138e3228a0c890b493c242449795662b8c5628b0115f22c2cc1387131072138ca9789fb140227e4344868d05b20b5c5f58c2713aa2cfcb8393dd070642fc3f588bf03ee0ebc3fe86d6873f0054057839f0eca2acc5718b0b304e2a241d38371268a138a242cbeb0a8e3f8c3f88415114622fc46d91af063e2d94054807a873f02bc44980671902014c962803e867f0a0c13140af815e2c2218cc1db064e0c3a057cb01158a02bc18c8af90e26005441c999513f50c6603380af15f21c4c4678ae3107227ec4fc8beb167e331424287990f2e2a7c52b85ef067e2ad418c83a510ea07dc24b83228633014c57c87970f321e3c41c89f9198a062c2a3836d13f62fac50288af167e28044ea8c6d153e295c465833f074a493c36b81e903ea1d7c2d38319014e28ec00d95b1064e0e7c53846d78ee20c7422691ae867f2c5c3c7805300ce0cfccc745ef8f2e1e642a387f70eba1d6c2d38497814e1e3c54f8a57162e28ec00d8883074a4cd4538832725b5121641c8a0113aa469c2a3883913f233141b68a0113aa1c4cb7582d905ae47fc22dc4970b4d0e7e95790a88317113c0c5433f91060cfc3178b511b3a5e1c20686dc867f2da475240af815e00542fd8ab315c62b145848a8916020e9cb4882d5107254bc4fd89f9140a1c6438d8beb128a2cfc4578d6b063e493c054889d112e23d446a896f1b7a0cfc03d88bf0c86371a133c8c7112e02a46a2422d8e3e57ea0c5c68920d102be0338053002a02bc1d283c904ce2ad438f88752aa208b41cf833103162acc5718ac514e251a451d418b804217bc9bc818b0cca04dc5b480bd0df10e7e723958105e30754581422d8f5208b2133c0af0792014cabf801500a602bc1d283c905e22acc238833710a60e7c5718ac516122c045778a571c7635cc27e89fb140a2fac45787e7249e116c3cf8d7313f61f9c50189bb13f22cfc6368beb0fd24cd413381ef12fd116e3f48f91129a0af41ee439f80a6019c00a87af007e344c5f7845b11ae20ac1cf8ca685e3005417889a715650bc600a80af074a2acc5718b0916025a445778a9f14e21c3420d879d16fa20e49378ceb038607141788a010c8648c44b886d72be61212137c82f05ca09bc00749a796122c04b48896395de2a7c386841b0f3a2df467581b7124301a495e48d78e5607f486a4777883633aa24ac2cd2a5d09de1379647001d09be00a9785087a2e0a057c26f105609dc05787a71e8a5e1c5a840af84ee09bc2b58569105e019c44180532afe04345dc86c9188e0d9c1b082c5034a06ac1b483951a9a1ddc0578495116b2c2465c8aee8eef1e3c3d7849596122bbc52b877714e109de137856b0ad220bc41580671106205402982772782022401f810d17720d2e832836684ef019c441881504de15a4233856b105e1514415801500a600fc0868bb90696311c1b383610322134c0d58369072a136c3c48d4d0f1e1f0405f820b15662b8c5628b0915de2a7c538883508360b344ca8ed5140249bc8f08071038a25c483688bb116a4a3c44b426f80ce220c40a8277092a09bca8987a70e3e6412137c49500ce)) (q (ReplayFast.packedGroup 6 0x344c5c984e48913019c01283d5002a009407082190f4a014c01f84130ad215ac9e04413802a0094070809904321e9474b871f00ce18943168dcf02024c7c01743d5802a101c8f780e084ef1eb46c6426faea6584a11bc40108cd0866b168099802a00940708067110a3a8443f880b046e0864085809884331e9438f8d648133086400a802501c2019c4428c8104ee20bc2b4856b001e2e3442d862f0cc609bcb33853f2a020262137cb51072e332a04cc015004a03840338ea11016221443f823704ee15ac2b4800f04322e345598407151209bc01081910a8a20ac0af8169074a525c42d8b510cca09ac04c9371065e039c422878903d22bbc5628ec5127224ec5f589551fc6367492788bb082a106c44b8b5714c109be16a826e84ef019c012888510fe00540708ea110163204203805310b653749f7426f957a2b8456e82ab0a8e1c346bb4237802a00940708067110a3204029803e8433005401280e100ce3a844058885190221fc5c987790216059442381d30ad2119c2449011002a0094203843f00ce221443f80e11d42202c5c9810b0ef2211c0b281d30a8a32042b484672142033c2478a8901aa3fdc51d857d1589035655e8ae114662b7416a8d6b0e1a47aa067caa714f60dcc965947e804b009458440af821a1d1a012c067004a02bc10c80cf015e019c36e802500ce08dc06780af2b72158c03384992a26132406a4237815e65fc067962c81ab014c0338015001e2da46e782631a0e336c9ce40cf819e02bc012806704325c4406a4219a9f25a6c77540d5819e02bc01280670076158c029951304de2f5c2de809d01aa0ccc2eb94fd2fa647346968b6917ea2d4433183a5283620e44fc8b3f169d035601280670ac602bc067826f0b7a2f5c04e80532a26086400a823701aa035c0589521001e36fc73784c9166618bc1658c6f0932103404488390fee345450089f929aa275459f8e0d115a208c3688af884df158c291851b09323baa10cc465102a5802067c0af004a019c02980cf186a4b5c3469206819f02bc01280670076014c06794f9330d033e10c80af007600942b18067019e657411bc0150bf249ca067c0af004a033c2eb99b4819f019c057802504322c5c00a8563106a27ec50089f917d6275459f8ab3046e0e941378bd70b7a027406b80cf1aa229c41c882df062109be00a80672cb2158c21f85230a36117c5808af910f61894316876d0c5e2d443328859021e0d640fa81f3153e2bbc52b826b001e106c3f381cb2c76358c5384237815e00940338219162e20d450089d50f7259642b180531dd61fdc2918af90ed62f5c2de8dd903d2035406b95b114ad08660128067015e11945eb809d23a20e9401d805323de086405b91cd1e8620e45b489f916a2198c59f941b169d08662b184650b7a2f5c01d80b10bae09bc13b40af815e0f54390823700ce014c0128563007e0864cfb95b9074a5b3c0b4816517ae189c23496070c5e1d7c245883887ab08dc057806700a6009401f821933ee0054adc816917ae10fc4d88839140227541ea87f7162e2fea1eac21900ce3aaa11bc0af00ce1be410cc0af00ce014c0128563007e08642098049046e5b3c0b48bd70b7e11a42448e7f00ce00942b18053007e02bc10c82372d9e104c0b48bd708d21d7c21f8015162e20e44fd8a01140a31b44ea88af0dae1fdc1ea84968daf0094033856300a600fc11b8169015e0864b67841317ae11a43af8015107228044ea8b17087e0e94bb593410e121d6c3b486d68eb7019c02980250ac600fc11b8413015e52e45a89091119e0864b67816917ae11a43af862f02ca219400a8145074a10fcbb593412f2e01a46e3854b0e12003c0208839140626ec50089d5162e1f0c36b876d05422b8cc51851116611b5e2098af8846f019c0298025015e086420980490ac600fc00a82370e4232d492a916f0e9a39bc3af8425085e069c248800f2e4e199405a92c2846f104c0578067162e00540128eeb00a6086401f823729ee3034267809d01660f5441b949713f2280c59f88ed0dad113e1d3844e846f104c0578067162e00540128eeb0fee014c10c8563007e10fc11b84550ebe0f5441b89fb1402281463689d5115e125e3ad849687ab158c9a08f890fa60f54007475f8166492a3add4970eb60a643ae8bdf0e163c8cbfc958e8ebb0e9cb4a475b95062f745424237882602bc58b8835002a009403389f9167e014c10c80490ac600fcbd793a727ea11a48c085f9001600345a882092a7a39bc98d828105d208dc64c44e3a5ea2b7a11bc327046d125e5578c891559104e0338053004a02bc10c8563007e582439398e9074a5b3ca5c8b5110b24d0441c89fb140a31b44a288af15123d4c53840af804a019c029803f015e042e2b1816902ca074c5eb40af80a600947758067103a02bc2b1803f08264d8c3a38bd701e2042c3bf95d1090a5abc41c448585c239ba209c053004a3bac40e80af007e118c3948c0d013a20e44fc8e6f167e0b2c6b48a88864b168418f42198ac662dc12b8393273a2d2c71d8ef5001d02be012856300a6019c00a8e3b015e00fc0868f69001a1d1a057c06700a6009401f810d0ac618b45828c0d0166027400a8c471072280c47690d8804b0094584406f97d631b4a398576804b125c057802500de4b5c10c882b332d08662668811002a) (q (ReplayFast.packedGroup 6 0x1ecc3d6832915162bdc57dd10917312bde2e5855b15322ad601d816b194255ea54ccf43016e164c0058671086d2a2e2ad85952bb601540058b9930aa1702535d349178e389c02a80b521ea1b2c7dd8525043e56924fac5e50ac25c2a4f4c5e501de03ac2cc813b243926ce2ee91ce9363068c80b49af86fa354c6fa44478886111c597417b8c6e05ea4d6c36d0152227446583af03de0af497989a7a4a222fa4bfd48315b22b9c3188ab692cb29ac5678add0a9218c4a3b494d8d5a565a484c88b26a116a631786310b52216a483d22d22f9234e8ea82d10fe6233e38d89a0918b0b3417582f5125631b459f895313f64cd44628b3f27622b149328be1017e0f7c966817110722c2444585d11096211c8d1832f0f5a2b5457c870b237607d447f8559119523167518ae2903b0e04c6847d38f5a21223e8c5fb0bda179454f8ab3083618c4b07479fa67a134a3bfc3dd07be0af4ac8476782d61b1a3b2c82d105e102a363c6c7002a1b320a6c01502991be63ad86f90af11d6e2a4854715751be6a41863115b10ea615e83a923111bc628c85250e091b7644788468daf024c19585e52a4a03ba368c54915b51b26445999e8d7319b48fe46a995722b2c68c9357109a232406d4689951e29dc2cd836b074e1aa2225c1f91212243444c80370aa21a2422585a28c371c7c3d290d50c351aa630b8a411276255475146a38e4245bc35185230ef220849fa98228d471c843ed87dd08024fd4b8087a90eaa06944de95d10ace581a346c1b1195117e641790ea8afb3044a3094a089930e041d98d3904f24a7450a449787664ec41a5c93b04f10636439887502dd052e2de85c10d821b0c02f800f007e204c7bb41479022202c23441238e421d540ee81d529ca13cc01740fd8cbe19a453f86851501019ec6f95bc804b005401240538296454a012c6b708ba5c8a00ac02500a606343548889002a038424c8407240e4d2cc98929b058e58b45e2871f1d2e20cc2f3862d0cae15a4af240539612014c01286a901fa51b402980fd099200943548e7d0246051c00a8ab3158a2be454483a705aa019a0a3c0250d52158c79d848b007e05a40b28c6b17ae18b42e793f48247125ccf740fd80a603f401d803d32fe0f2c96b40fd802a0094443805333de048c5448b0b15662be41d382d501fa2b14033c83913f627e49f88c27128a2cfc6628c3d223e1934033412380a6009444399ef0d5258244058727074a2a2435c8b0a821727b4c7b405380a62c2204cc147023642b2029c0250d5202640918053069653e443d40538132014c01286a906963cec085803e8247026402980250d524b1409185631e7615f443d43d58fd61fb445f40998696132407e834b004a014c2b183d5021a00fc08780990a366074317845f001e1324429962d1a82671c538434b96021324091801515120dc441c89fb128a2a24cca83a705aa1f341a0412396022b141a5802515f21c4c00a86cf0992048c27e8ab30a8e00ec02988650bf620e4a9789fb13f20b2c5f58c27198a4f7434691c11b7e06442fc864d0fca1fb445f88bb12ca26bc3518449089a4f0a351c86124c6055c35145f990a617e4b16434b96022b1426488cf004a151c1a5868d8c5e195cb1a88531072371c4fd8069184e215cb1683811f3229c21a5c053024600ec8e08dbf0e56064426488cf0a8e205401286a911060e9427e86cf10ca17ec41c89fb13f22fac59f8cc506964fc405580a91f2e554454f93db0fda22fc45d889d135e1a8c8b845f9907227ec6138d411b8e215c538806906d24efa1a5d26319f20c8a091c02500a61aa41a5881d024600fa1a5c4c900a600fc58080250792214c35498c72396009441c89fb184e0d2c31796351a721b2416f8a70869704341e480250d520d2c7ca457d807e2e5428f978f17ae18b42e991cc84332684671831c80a70094354805309160864584448bae963cea10cc015004a1aa4029848b09320862264c4971615126640b887a892f4a44012448b80a6009435483c710fd014e0298b0887ab158c01286a90c4e074c37885bc80a7014c012888707aa2c2c07ec56317fa2a241d38c27128a009435480fd1511122638f960687ab2c0401288870d52342401c8053078e631c04c843f16163bac3fb856315f21c4c5ef8b171bd6548472380151566158c01286a914e20e041668bc91476174ca4a40998ac60094354967917ad014e5848053002a026410ccaf9160220e44fd8713332902665628015004a221c0298ab301321aa4b1683c7318e548410c8b01107227ec57c8547240227b210cce472b0207548054099878e0094354888280cf151ca9787150e2e099c019992a80a700944438039007a1aa4684881729920acc469861b2c5900960128067002a038410c880b10f61c9cb048099080e014c903949307aa158c31385bf091220fc3c343d5802a0094203805300ce038410c9609101602641e596cf0e4e0f543d587870912104cc9b44899b9e42f43ee43d5802a009403380e10432202c20396092d9e1c9c02983d508ce4c5c3c296d5082706ac3ee421980ce009400a80e1080e08643d2871f1d2e12242b188310c4a18b420999aa8913005404c985f002a0094070809900ce08643d2848900a60f5424584130e3e5604203874f036e0754585975914e26274508448f920e4cd2245c71f0f4a) (ReplayFast.packedGroup 6 0x1464b914d698e3e3eac6b2d4ef0f11357e27c83152ea6163433b4d5394fa2e2c49d8a1d190935365658d45948236d454747058dfa1c146a1c13b0311241eaa085928f97050439687ca91a7050439687550f9713e41fd8f83005d0bb66138beb0a924aec2bb827f025213ac45d88a3004e236c4b389df0f96350c03d82ed11a6241c4d04d438006011c9e747cb97d615242bb84eb133a106c20787f311a601ec023804513421f2cac548d397d615dc2758b5711a6225a69fc003008a562c86285098a1212e268ac55b1d6e1654219867a8bf3156c73899c71062391c007842b024617e2688c5dd11a1332e54782d51995341e014867a9a0306ac16f83d11e1e0d9c1c7811299ff38b451a4cf9984e444a122c245068122de1b788b699e34e3442b4ceb8f8e181a64dcc9b147d338e1d28c5499b728cc6b58a8099973c1c5748b131596290488a8a8e99732af456486351575329e6538abc995320ac2b4856b001e07f480b4ca78c5e2b2431a99251575326e5899665193531ee3458c7b19a1326e1d9886d18f7287449d899918df3c5c9d840d581aa2a02635cbe12205318e55582ab0aed31466c88999143a4b8261ac6311b6530163458c85177a41a25fdcc8d18792f7685b80150eb52f361b2835f02ca4a8a5cac3a506be3c1a5c3caa715720dcc55492e9177a21aa3adcb870eb62a9a5c5cfc52e9a0c8a551d2b70af62a8c20d8af2970f1d6c7714b85945e36bc55e4b45a3ce3f1259ac17f14592cce3588b058ba216fa535d3b910d5255ea2c80c892a32bec650803b1e8523161668956894367ccca0990b01220cac2ad8599109a1284945431ba3c651d41b040fda6d210b4af840b5999a0ecc375409582d616f202cc5cb0ab62c14442888b166a2134bb48be9016a29ac07e80950ce2197c42c8059105a1ca439593850b2a01a4be997d51732119433f86cb122a525c5868b85199a2d1418d8a1d125e23145139047145123165448aef14e232cc46240598b96156c41889510f061b2c0b585c108c610dc2ca80592bb525462e5855b2af62e64231805f086e576a0f2c95117c2255449d8ccd20be544204ac0fd166a5da458288850b96213444580b514d6007c5f4855b26ae3adc8c28b3303ca26fc1fc8465086e00ac0168095285201643658039058a08e43c08830970b525c6ea4a99943a24ec91c49bf8ab617042de816b1531079610d81e5086e4e147aa41e5805600b404a800903c903f659a80b5137e1c7c219842b01fa3adc70981d9039e5f2207ecf491da502d62e58b3517d25da4582888b110a03f44df843108562bec05a8eb715ef2ad47a140b5a39a0274769885903b2340c3a78cb5001e20b405a8af7294a314257bcaf715d2290453b8a8f02fe352c631988e95ef5e946728a1d12762e1a4dfcb3526ae26fc76940fd8b962cd45f49769160a222c442855b01fa4d5c2ca980f2bb619c4769806922720024005805500b25f545cc883129a619fc39898f1292e2e2c5748a4114ee2a3c0bf895786d6425c6a540fd966a5da42e58be915ee2c14442888b0ab6108c21680fd176a2e6422c867f170a1b2c1e78167172a2f5c4ab8b0d199a28ec5c58a2100d203044dd85930c5e1b6c5714b9595ee2ed422c88851732222c5c286cb007220840b383cf085a534c2118bcd00d22e545ebd54b299a0d825cacb990cfe2e525e6d7970fb52e1633f8af7085a22142e5855b21ea2ccc35d8069227241d45c28b95961a2e2e5448a71199a28744979497208d2e16c79954b317e2d76a5283d081fb172c59a8be92ed203f487a865f22ba05ac7a140fd966a5da42e58be9160a2e1407e86731d6e50a4998867310c503f657b842d170a55eca699831239a108c442802f01fa50a405a805f007e2d7442c94a5079903f68e6809d110a172c2ad800f012a164c42c960d03ce2c34bd28b871276287407e968096bb60c404e88850ab60024a1480b500be00fc8f18831161a1cc47e187f7170e24ec50e8b5c970f525ca884b85813a221444585cb0ab619fc0b58f43016e1b2c2c9803d10b20f447328b45a92e2c345a1cccd32ce287257bc5cb15ee2a2a59acb050f661edc3d68b352bee22142ad8b431da64d5c75b8afb011e021404e802f084e003c5c28b4516192e168a59076968b3c14bd2893b1ccd2d0e442888b0b96156c5a285c10b7a027405880b30cfe2d0c5869681143a24ec7824b839ca229a25a7d519169d2d0e5a18089301d2d0e0148fb10d961474c788b42968b00b4442878f087e4fd48da89f5168a2e0c5bf8b0c97075834b9b8405001d2dfeb2c97a5167633920f3c2e503cd2d1601691b526ae4fd421f88850f1e156c5868b432f4a2d1400684690a422e6404e965916ba287449d8dcd0ed20ecc6a88a6c96bb21a407ecb3901f92d1672d800e9687596cb124b358f5a2c1442087b70f661e3c44588850b96156c59a93571516603c76988592fca20b45a28b990b8219fc7c7843f27ea1f6cb2c8b0d2f4a2d0a5a2cb3526ae3b4c3d685cb0f6e2a2c582884110b25f9441681d70ab6007c85895a3301e1ecc3c7888b110a34b401c816b041255ec11a843f323a596458697a5168603f459c8a1d1b9a1da4568868515bd2d0e6668b3b943a373463d4b358f5a1edc3d98af795ee2bea599d0f50cbe450257dc5cb0ab62bea582c5cb0ab651ec82d884b2c3e)))) (q (q (ReplayFast.packedGroup 6 0x43f469c4f578d821b0c22e8111007d3d5657c97cb14ad3d4e16a8a7c9e8f176c8794f458fee1e240f48dd28b3b2f8459f8ccd0b3a409279ec2d705b2227425b90129e4746ac8ec4d439a861bf278ec1a304053c5e04e93909c37177c70d4f13a5c22ef65de92e899931a5466492e09d3f13e40a0867a874302341d0476385aa2cfca55876303ea156447f4e6b837a000498582f3025243fa4ecc625227e1ba44ec4e5190d20a8c4364df18f6a2c6a690c03f19c71acca36448ba6a255e4357848b2d363146cbe950e8deb1ec44e0843117864d7c25786f522be16644158e9e989722244234c25859a339461282f2988f1d3c3a6821b0b0e13e4a264c358e42216c3a68a7989f247ea437ca9f1476213c52b440590de222c42e836926a20b34987893317ee24ac59f807705d61b3c61a8a79080a35ac69091ce986b222c7354c018ba2473a202cb3f017e15bc7358d6b1a42212c19787ad01c22a542028a9a90df222c2f39a03017e0bac197884a880b1c2c2a488fe87a75a6c43e852510fd0dce76985852ac901561c882df1816222c44282610012002c1b98759080a394402a85610116311c188931526be2104421802d0b2a54ac21b81092aae0f4a02ac4051ca20e9460583730eb23bac13088851116379416f839118965e8402d8055294a20c443783d100762454aff8b7f8b7e17549d349b5883628aa437cb7f186910161b987591dd609840048c0b110a222c6f282df07224064202801d136a3004a528c5510de218c3908cbd0016016c188884110860f443a6803b07a63492600ceeb080a26d43ad8c0b1116379444283730eb23f1c1c882df20320074130810300ae01941888c9d1082210c33b84f709f212bc65e94d52cbd26d66f2839105be406400e84051dd609840048c0b1116159c4188cbd10de040c02e805706224af464e884110861d2433b84f7095e586a437c391180200a462843739dd6098460588851116379416f839106e6159c4188df1080a1c7c65e8a3715fe2abc56f8ad12f4a05fc31886850db626dc4da899d17c2431443780f119c537c61b982df04c2159c4188eeb0012302c442888b1bca0e446238c4b00d25e840438c5118021c9c64e8a3715fe2abc56f8ad10c5e05fc2a486852b91314601686771939312e77582610012302c44582df07224c5401680290cee630a623ce5104c2159c7758c0b110a222c16f83911be2172c02c83cf283e0f441b2803d00ba4e2a1b9c373158930d65658abb157a3f1c5538631170a312c4da437398a20dcc202c26118160b7c1c88561011637c418881dd10863b4c2c9437387220b7c6f28c0b111622141308eeb1f8e314461a800b080a0dcc1d2848900ca311a628cc0b111622147758fc704c2379416f83911ca20e946288c3595d22b6c520854f1e2630d455c4f138ac2022c18888430b2618bc6d94eeb84c2002c0048c0b110a078c7758b69270e5204c3490749ca3098400482df0722311c02b964d262931467e38e5106e71d6c1b98acd18a228ca1b9c75b06e628c47128aa89ca30b7c2b0808b0622210c2c9862f15c62b547288a3a86e74b8450e8a21133226ec2d283731e0b18c476cc6db02fe28ea130c26119392dfe7e3875b15c62dfc55c8adb186a29025bfcab31c4a28ea202ca3715fe2b045578e2515bd098660588851116379416f83911dd64c6476c8ed30ce6568c33882570506094c00e830f062a357c00788411086161477e8757106200ec48a84050e5214fcabd84a715f22c34577826116fe526c22494849db309bc0d28283001e3c1409f8ed906221c8c42093ad0e993c160078097005e0c4498a84f91082577a775c65f03c53b66014813f262937961c8885d05be0e44195831101060c3c9aa8407011a3aec0d2800f050600bc44588851dba3bac7e38efd0072098c262872d0fb61fdc6f282df07220cac188808d26aa101c0418ebb061e06941418c9d0c5e3bac3ad8ed89dfb0b7c08994a507a23152775c2df06560c44041808d26aa101c2ec8ee3801e0b7c2b288311f721cb4059811318013aee16f83911d753b764428b0c9db328744c682df07220cac18880690af22aca765c01b28293b163178c9c9d7755647794eb18b9611743d58e271d5b3eec0d44eaba83e0c3a753c6af091513a627485768907004c2414ea583e6412235cc88718721ae442e4e358e4245620f6c88726a105564fc8b3f03e628044ea87990ed62094190831d02aa1c543b781ed198a22ac71a80a7015247fc44b91a5220139b63d48e6c9d2b06f42ac89a09d270d343ef4e77850208e25f9c6310a922fca736c71f0f11399e3d9890922dd3996753876e9cb74ba434a903c9cb31a04728c54f1b6539264c989351c77336498744adad1a1ec425688469c4b029c95990c887b355f441183d8892f0b3424b4dc98a9237248814e2387660b3440e44ad90821bb42564e21811e061c0734e1b8cd2164a709c5db0cd243ca2a8c5510e322682706c88f244d37de2ca84f91d6d37ae3fb94be9937326c5644c698b9e31a26eec5df21d5373e3338efc8b671174a3385b307fa3e043c48b37056a466a2ddc5bb02d6482a6dfc783241605ac2e04a61954a29842b786cf14563fcc0f18a951b7315246d5c6311b231a14a3b4499893238ea04ac2e11a5a574404a4d838b960cac36b8091245d35ce22e8ddf1fea) (ReplayFast.packedGroup 6 0x1c5c4d0819b0ed926d64da8a2c926f1c8484089371abd35966b287849fb70e6442e448b910a30042e887b109151a2e5328fdb0d16005453b4e33911638ca469d0ff11a546ae44288e2a34b029c72d51a38ba2312a8cac84d1092174444750dbb192570a756c08d21b506a675681a90b7a170c01d9508a32317543d88ddf08ba448428c81a8a313118c2444ba397461d528c0c30108521d528bed35d0c0d037e06f96032975457e3d98d8ca2bb10fc5a38ac52a7240dc38f95fb1ad1410e42d904310b9456639281de96e72dccb4b40118022129a8aaced11871357e6af88628cef00544438676a2a7302c42d885d174605040914087810e003a87ec6b321f9314698395790ba21abc753903b190631428a6c71f0e9a212419790a11ad2485423096daa29315b4a8951418e3e33d4ae15131865617ac4645129910a21fc43e97630a4a1b1a49ac93510b54456ae18e46a2270cacac651118d0236d2469c72110ba216c0a0802f0516234c842510d8e421f848a789bd2a96336443151098e4e1e948b78cb500aa552c3a688632e0233648ab51018f5a5da287fc85b173613e471a50fd8d6a00fa876d373294a06c48f850df801a1cac80b50d98e421d343a7914f137a4306992851f0fb932ee390914b197632f203fc0c70192010c03f50b9a1aa18543c450b7801a0024c84877b0e9d42c697e82f726160bec169837f241d42b63ca88bf2172483a84ed5c324b1425e51d8ac5014e3c4a849c5d52b8616fa848c2df06c9423616a91eb1f89422e4158f5f8fba147c3f04b7f901a3d7a35bc2df16fe1adc39388310ab6570c7ff825f2f4241641884b7f85be00f412e94a506be0adc8e68b7f062a0c44aa3914b1062422c0f0872d0b9600b47e1840709a1422e01e82df229620c42e081e10e5a545c01684d11f852dfe16f94a500ae5e842ad8f872ab51ade16f8b7f061e0c44a0f835f06ca059435b803e96ff0b7c82c941f04be0c54ae188310e5a003cbe9805706c2422c01f816d16fe3ad2845c03b07a21b04a3788430b7d41661af836518fa05948e6803f0d822044a3788430b7e170c415851b0fc51ade02b81312f42044c2e586b729e5415ecf38ccca0ab20ac9b483090b263fee27c85949ef7023c0a085929ee31794195809101d53c1623287832af53ba635b86bb0b624234955803e9c07380c2788e792309392644592fe8f27106c2bb898d14221f9456a832925762c041b4830f0f262be49448b5b10161c9c2d78f7a9c770b9c9f94dd7a9761c7c4594cd9880e19d402a8cd914e1368e773801e99b32b8c2038675126a22143178da3161a415466c8de114613366203862f0cea24d466c8ab3110a2c3482a8dd711cb15245a6859b199a0b3405a8a1d143637544ad899d033a181c30483f5029e012c47280ac9b472acc66c84070cea24d4442862f065a071c2ec8f6d20ae101c5868ad5199a28744c68d1f953e3af45774cd9880e19d402a8a711566101c33a8935110a3f1c317833715c62b14530cad514c22c3263ec36506be05941e84befa2062c32530c2cd2206372499b80b5143a286c7b884150152266420d8fdc92cb31f488148a792ca229c530496592ca28d2453ca71083628ec03b817f114e15fa49acab3126a101c3178bef19b248a43ad884f24520cb468f8a9e80df2fac0378d8a9a3f3ba4577841b2c1e26246628ac51a762be266ccab3080e19d402a862f147629c48328e49169901be66c806e97df2acc49a84070cea015431787ad0fa6211c1968e3b0be2368c7828bef10fa21fcaae88150d8e059c68f82e50ada591a68fc67517722fd43948457105e3fecc914bef87920f1c01f881511ae574c64085210a2e2fbcb00821f1a3e12a2782c7ad101639f435f8727243205b46894da3880e1d6cbb2908b1e0a29a455e8da314653c166668a2113763c1271dc4070cea1f4c1968ab3126a0154317903b20b20ecc832886d143a263471d508b94ce2b34a3b8a30a0b32b6c2a49764a077320c9ff8fbd990621fcaae8fbc926b2acc33f84070cea0154317893510f621fc15b83c9007e2054408905915c61d6c7ed908b207642445188681145d42463ad884f338a3f542bb841b152a1a04549503b8eb640ea845cb4d20772fdc81d5059a4524164832c54915a9416671d904f97ee411e81d8a70a07b1c4c1669286a0772be458082cd250138ee5388b4d147524d6203867500aa3f1c6308adb15d229dc9148a4123e6264c49a8e3b148131862038c60855715e42bb807705566714519501d8bba3e542c990eb2f8d36666cc908aa01700ac6dd930106c1402657f8a5d30c22a3a802c549256e15dc9ed807500da4b027ffc25f32050efe40283bf10d53fce38a904e9fd756c401c908c9fcb15842af800f10561d4621887509cef072c73b980c9f77108c2524fb98e5608047d787869f631ca42318f9d8b7a1ab42dd4b1f886e2c7c00745bb8b8216ec2de4f95a9d656b2620c74f0e9a07746204f91812619ac2c940958e3e496473880949f1b1c7c3d38f698f06482a04ac0951ed13e0e0b593789ef71e1410e878c8aeb15d441a4f778f0e435440f4f69905e0b84b714eb582da3ad2664c54f19913d962cc85970ab617da7b1c1010c552f9e31d8d408f4301dc0e182cd1bb62f9c3d04f61950a35ac51b4f5d95aa2b145388a3b15c62c2c340817f0c6a)) (q (ReplayFast.packedGroup 6 0xb222d7d5c304b6551a21dc81130e910e64a48fbd23a219d421c88850ace1594415832f08761e94464874f0b5e385a33ac5670aca16d43618873175d10e64a48fbd1112156c2b188850cea25fc8e88541003e1594ae1882f10561eb4afe8b8d03fa39dc21c85b5299e5324b048b93058a136411c84fb036e3c44017897501fe0d9a4bad6b516152526ae1882b12ea21d44a48a4383fa533a4a4c97510ea290c44485630ab622144bf88770ace151419788c91292297c9ff83c914db119405b85c294bf1e84bac8a11131a24bc6318a7114be2acc8e99206948720ac41f85af0f0925d64ba832f10961744c74903b15c6158c4ba855b065e21243d286cf208658b24bad5c30f5a50dc5c6491394622b445548a9514ce244c526466d859a19b2472c6311a3d1b465368ab08d475354559866d0e26295451c8ad314de47cc71c8b608cdb268447f89d1131237645218a2523e629322d4cad50d0a5972214c82b2b86156c2d485650852222c93d885d0cda3b4414590848b5360240ea8841174510a62ad85630a8a1e943c78123043e10a451d8ad515662c3453885a91b2110a657c8ae114d22ba47448a4e8247087c39082fd0f4a048c070842911a6221441f888b0da21a8cae185650ace2394b809081137a422c3ee84d1104200ac2798039056e044c07194b491cb1594ae18e351d32512469290768da31c849fa8e3521e21f6a351c5bd0b8205ac7c78fa70d9510a609182fd00aa454c4428841107e1a8cc0495c3197a16f42e082e3268d048e17e87a50b96156c4ba8cbd110a10a49ab8a8b1d86015409144298f4a1c842158afb00be003c0d880b70fc21f7401c96dc85fb087c6008cb508521b442e5855b109a32f417e81a708a6533487a90d88da31c843a68cb522de5c0402a915688531c843a68cb5085610a41fd916f00aa443210fc0590f66300410f87230da252ec65a874d08520fec88646d180b22acc02c82ab01c241943d9976900b20aac070821f0e4652ec3688c1b18e6239451d4c7394ce18c49db4c1b8da21ecc6009769043e1c8ca5d8a3314d2239603b90270af51b46155821f0e4652ec827421f85561b4410f8af88da323943d980590e4232d410d99091dce38ec8b7421f91ca0aac3d986d110ca306c773821b043e342cce4421f93222394773821f0f663004bb485d50352116402c82ab01c208240078da300720ab4b0e86cb239a424a60dc8e505561ecc68699c910ca1eccbb482ab1b1e239402c80e11802570c104800f007a00e415684690d965c14b0e93c48da30aac6c78d4f11ca016407087b32ed21b44442884904361d3c39282093392364a368cab915b629043688b0714ee18c481e429994d20b3414c8c1b0de523963d98c0111ca2b8a4c8c7b31a1923963d997690556363c4728c73292e01640708da3003e3b740db874f04721c2415d8a711322442c51483a706d644b41ee499182fe01dc4c888c514fd26464c891f29dbb525c56a8a3b17e629c26d1c2ab1b1e1eccbb48c0100b2681c44290d69b1f1eccbb488b30652368a639c0591565239602c82ab01c21eccbb48c0119b20154639872110b622146a788e514c628b45548ab90766440c6c78b969a9f1ecc6008ae291cb01640708055160229c46a78ad50c623b7434288e49a9f221402c80e113122f846a78a31148228dc3428efa9a9f26245f0888500b2038479c8ad11a9e2b6a79cc5490c62364476e4ea99dba681a639c7b31c76674a536ca3915a647cc537444f946e2b4456f903914d90aae38f82ab1c76113cafe800e977707f45dd444f8556376c02a80590f66300438f9769001a15942318f8123ce5c64639844e9bb7221481d4c738e3e44242148f38889f482c40f803b129d0aae38f87b32ed2300402c82ab1f565c645c695c323ce45bc116920b1d66003caff959d21ad0aae90987b30e3e3934bb4845d0fee01643a781db036e30048b79497089e31cc5198a81053216845348ae100ee24ac499836b17c2250c5fb83410686090c12382ab16722ba2155ca97002a22145668549055615ec31c840f1fdd31ce02c87b318025da438f874f036e076c9098e4d089e525c6398ea91bb629c2754ca271a9228a2639ca89089e1fdc6398b93110a1b0c43f83a52ed531ce4958be11e0e2ce484c444f94c629ec1b5844f18e63aa2909c0590e3e1ecc231874f03b657f400797691802086c3e988851c76435a52fca7f14f628a48f98a5ea4173efcc4551a985c657446b24e7d8e4e486473e816d23521b1a4aec2cf12b9481e51a8a2513de289a72fc4491cbe34ea821c85d1d9a410a8fdcc6b1311442e5168549146126fe2de85c1137e05ac7a18594a15b209c411854f152a2934518925d15a111d649e89d5115624e44e2870b03e6535c0e191ad08ea442a487d9ad1fcd01be20e81c312d2421c17b806f00e2243c85649ada09626b26e4c6311b911e865678a95149a299c51887a11551291e3188d7689a72954523967d1495006600c862b0c4e147426987291d6547c643e816d10f547be09a932b06c206c413146d18da22ae28f6c3290621039607285f094f329e442d498b94f62a9cb44898aa3d71a546da51e78baa1eac22e91250a4a16ea8e2c5d5212a1eac22e888f10e621342e1959d01660cba8e0c8b7165946e644486af10f61de42e150ffaa1e00ac09d94a68337) (q (ReplayFast.packedGroup 6 0x2c345ac8aef0e1a124c5b485cb107e17840878ac52cc241cc9309615230a04343128f8b0d8e622c29086cd15f25e9481b968129122cea249cb5915de00545868eeb14e2197c2ae85e50b1e43d4042849300b2295c5c4800f2dde0fe433f85c1013a02d25c4c5e50b1e10348b1821315f1124e2f290f5010a2d645778015161a3bac558888b0cbe157456296611712458cb408af92f4a28746e6987d09262a7a5c4c65f0aba17942c790f5011e0214aa4800e96b3197c2ae8b590bca0b9e173858e96b33bac5388ab11116005451d8b5916d3197c2ae992896b32c342e58b4d958a5984569c0a70169043e32f8009021d1b368b18f81001d0b9e219954c821f157400a810f05ce2da49048f8b0d9a52e45fa4ab19aba101a53fc32d0fa5126643f8c81093129b644287a0922767ccbcf48a786ca529413147a1aa8a216a3b5ca7114ae2c0416689ed03e63a24389893913a22c345b0876b110a37ca351c48b161a1e945598ad5204e3722245cab3161a122c33ac63115a9122e56a91fb1a3d10a612f908a8453096411485d92b861514214922713222b8c538888915de222c586870b2cea2c2a214c2590eb208a42ec855b08522b8c538980314ae222c24584c9343a2c32214c259045217642ad85630aca15145718a7115aa2acc5858a57059a18ec1a781f3161a1abc4448b9f1e7621ec1d2842902162c02264c84711a61ef2214c6af28de051ca8780d10b850966114825922022be212cc55b2b8620bc4158ae308523004445878f0916546452b8a9f15662be43d28aef04b2106c26484e592122a22264ca7103860b3465989ef269a24ac4a38b3f06822e2499a448b91163004628848b0f7910a65718a7114ae10a411444398d5e21ea214c55b0ac62b545598af9161610a431d834f161910a62ec8c4b0d5e22245cf91b919060344a87434f859a1322114c22914e10b1656a827b8c621a1445342298ab609ec11485630a8a2c3456a8a3b1b562aca114c22915c50ae6a4193b51a710966d05885c8453174441582b90b6a1ac41148c011ed2213419795c31a1a0d3a114c2b90d5a1ac401f85d12b8620bc41582590f5a1ecc0fd834f1116212c11481b5049a660212cc2b90d5a1ac413d82c50f7a10a412c42c585721ab4358803f0b6a159c2b284e5175e203c558425984f61e3c01f867f0ab6158c2b295c3105e151441587bd0cea096416281b50f4258dc78742c58cea06dc5868b0b199a244c50e8a1b1276309c4ce82c506d20d9407886090c760e0453142c596162c3495d8a7123ae2aba15cc5d104f6156c2b185670aca570c417854510560b1421c82b9065e212c44587bd0cea1a8c2e193f508d2145401d803d0a46595c1038b8f14da06d48f48c7c94db26f412987a106c24d4c08991ef0dfd1e866dd90848d4702dc0b4962320164f1a15cc439058a17442b385650f660d3c44582b90b86611405b434f84f62c3451d8a710ab62acc2b18545069d10e613d82c50ba2156c2b195c30a8a3004426832f1a1a2c345598a7114760d3e21c83b3069e570c8cb886b04be1fdcaa34439956628ec538807716160e0421c8ca2869f01dc50e8b97131a0e045518ad8858b174413d855b0ac6159cae1882f105629b43d08c01109a0cbc0fe94cf161a1fdc1629447103e25cc7dc81b7069e0d7c35142c5ab8617443d0884d065e07f441594cf0fee156c13d8b0d105e007c73b8c010ace29b42b186bf058a08e40db81a5069e4164351cb950d4628fc53a911d15190d3e6dd95ab069d1a8ea4b8a7f0d462b4c31d998a95a765bc5334a7f94c60e0461247a18ba2156cae185630f4a1eb43d0832f1096222c53f87791562551c12f8b0b156618ec5f64ab18ba20cbc537884a94ff1eb42a2827b0ab61e94bf6856714da158cae1882b0b8602dc8e6803902d229fc3c681ab2a8e58b253fc7a10fee207c0718f0716162acc538863b1c1129b601d8a6c94df222cb16466d8cda297e37885191a85252633688e982be543a368d0cd0c7a2d644744675ade6485c33a84392eb228444c68b4d14e11a8e5188a27145218ec5954675944e290440d8a288cdb543c87f8188887318ec5338adb1e5a29fa15cc4690a2a00ec382427b8ab6158c2b2854508720ae4368827b0ba23a9c357950b29265a6cc32427b8ab610e42b1827b15f2151415c86d1074a19d49ff86c128de21ec3fb866d104a5964389821f0d462b82336c43904f6156c2b18af90a8a0ae4368867527fe1b0443d87f71292297c10f94d514e219b45714a5f94e20b3447f898912eb2b8c4728ad49293156c55946758ab610e42b1827b0a8a0ae4368904284f710e415c855b0ac62be41d2854504f619d2368c885111219d44448af9110a0e9413d42c98af215dc03b840d136a65d451a427b94e224ec497898d12fe0b346a88b6105920e046fa82f51a72010c4ad8a15112a22bc13d42c9947e2d3455b42b98872156c2b1854505721b0443f95af110a2224164867592fe2844bc842c995f22634164871331aa29c2164c6d115c10ae62ad856305720b2443f45adb32628fa164c889110a2c2c4bf8a71156628ec03b8e868573570c417882b0b5a1b0c01f82b910fa211c4258faf04520cba15cc6af0ab6158c33f8545110a25fc1648a7115660ae493c8a32859328fc53a8ae728ee2ada15cd47714750a1e15c81b5050e) (ReplayFast.packedGroup 6 0xf4232820325b2147c3c54025821e038473791cb00821ca43848289004a00645a88063035e0e5c1378659002a025c0f193630e8e089402b8cc310860e7a144c019012e196431780150cfe2c346668a2113763b645714063812e006433186590cca2d4408780e1002a078c3d2871f0e9a340c1449581003a20c4031878305325c8c8c883f91a49018eac0801500c60fe47e9972280c756043cf800f00c618b214ccf8b311649b20d7c0190cb2025c0d741ad83c65a9204bc1ad00322d4408780e105320e5c04b882d29b2472a04bc01916a20a641cb810f01c206b41378f7f0cb2025c4188e4526860aac21e82e90bb257442de86130ec90ba608780e100322d4414c82ab0cb200540f1820085571e9495f426f905e15a42b582f904dd0a6600c8659021e038400a81e32d4a44043d6828904032c3400a820085131c7cd0841ad8032196400a810f03c65b0a06acb0d016a29c202ec5bf240a039a00cd27b00ba025c08780e1002a078c00c8563220203543d2871f24b22d1ccdd874f034e485206ac015021e078c02e80191e0e038488085d90ac6025c68b8b0115662c345448ae3153e2bbc52b80d308361c3410889c517d625144d092c90fce1d0c2a581bb06de191c1a1811d0afd006600a810f03c62a240878019002a06b458640d385aa2a2200cc05d021e038406980970f5a32a400a81e3045a1c7c06a883105d2018c83b801881a7005402e810f01c2078c06982010f4a1c7c5449179065662cca9c88c92b0235947228489080211844ec4201951206b65778b012cc25a443868ff081a700545864097821e038400a81e31e0267ccb524025821e03843d58563224a034c012405d821e00540f180970ad608047228709035a0ca402e8ee70261017608780e1040206b49b083290f5a017400a81e3012e216c445800b26863c1c2b58e45003e17c477486270b8a03c402b878123da08f41b482bb161a2a245718a3b02fe3b6c89983e0835b0174087809710b6222c0d68201002a002c9a1856b1c8a010400481e30512210c4fb97a10c4e19fc4318369161a2a246668a23115e2b8c8bf8a3a8513005408781e30e12038411287ab01a604c2112cf07161a345c5448ab316022b8c51d8a9f15de295c09882d5042216fc4e289a10cfe1f9c5d0854b1bc2191c0dd405d821e025c00a856b03c6027402e86270cfe2a247158b0c8403216c44581af821e00540f190d6835b025c2b5810f01c21c7c41880630c56189c83a906e82632c34067ca89158a28ecb48985c812f043c07091cb035e00540f180970f4a033c9218e7910c61d3c418900f1d99033e08780e1012e1e948e581af002a078c1128201001a033c3c190d52536189431481e9035a64242b1813102663c1c18a96e722f2354c14c40cf821e03840d780970402472c3d280cf33ba39ba067c015021e06bc04b80e10402003414487a523965c8c21f822503c60aac31288330a8a20bc080803f1f72075478380cf22f2378c51499db15010aae0d7810f01c2472c04b8201001a0a243d282ab002a5c8c21f81e30cfe1b1c7c5913f02c20404c4585450286186c7838d4d019e01a4c84886d1a3a335450e42ab801a043c07087a5002a04cc314874f1f16068cc45861a851303843d2981d11164c1c9e042018f4a472c00795810c5644fc31281331ed21e0c42e84630401089608780e10f4a0aac06a95810c5644fc31281330f062174100c88b0d8d03563d28d0c812f043c07091cb035e00540f1809710b6222c06a8863026618a431585630ad23e2c007988b14865a9206ac015021e078c04b885b111603848e581af2d4a043c07087ad002a078c9218e6f10620a24ac088d703fa207ca674097b24206bc08780e1002a078c9218097001e15a48004097821e025c0d786c9021e0384006801503c6490cb239565005e035411287ab09f615047cf803b1b29035608780e1002a078c92196470a8a1cac737927b1e0e2acc06a8b0d0512080401d87831b290806b91881f087e1e1c60281e904010a2600a80391f163652100d0a3211a29f20d7c10f01c200540f18863094606bc01584c31d9a025c007934304020a1e1948b1c8403005408780e1094606bc25f84c3001e1cac93d886303c63b349a18e6f2c8e188c30e802b079a4f2401f897304020a2414344a3802a49ec08780e103c61eb4b52885b1082043c07087a50f5a1eac431801524f6630c1cc84c3097e025c0079343073e0c4c73781a308ce1e34144c7f7161a536c67241af835e4b8c8e4879e8477118c7c041af8a3e207c251803923964662087c65f10c60a24c0785e50bc2007c32f855d021e4984be28d5d108620fc00a84930eae1b34a4098c30606130c418800f035e591c11d8d1722351b3632f855d2f8a44e48398ecd24126582249c13d05160c341cd4289821e3574445865f002a6224b0a90f51d6e03c42f2883f1086178400f86cd0866124c65b91fd026629c41cd828b051208fc58690c32f4a41aa366c10f311243d42f0865f2c2a15748c2913f2d8e197c2ae810f311243d42f091850c4a35744458eb7227e1b1c292867f2c2a179441f80f10ade218c1b480151e0e1b345478d191a8a29047da80a71aae251a366cccd1436251476d8a888927197c2ae842b08661c7c80b8e79106206b4082c105001d043e5808ab111163bac32f855d002a))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c16a898d11b9186e16681c311fe4aa22f8d9311cf906ce42982c5036617acc988bc52c5906ce1628259036615ae5e299c50f4a1c7c47185e519be453481f90b883672b8c00a8ad50c6a2bbc0d9832d0656295c2478a7083670b1400a836d156606cc2b4c5ed0f5621421b6c5e5109506ce56a8ae30c6a214c2b78d1f17f606ca162c015110a22241628569066e2b545858ae30c6a06cc2b58a11142626644dd82590c6a2b14340854f25be168c04e843f06d915ae69c885714e20da4195935486db080452b86db0db205c4294836d00425404780843114e22bbc247c381059a381a1b6c0e71ee201a474341b384b22b545858ae30c6a2b14340854f017e2acc2428997136e4b7c430836d26661b6c36c809d015210fc0b88529091e367420681b31e165402247c989131a256450886070c124aec26e848e8ad30b1419b801515aa2214585888915c618d412c8ac50d02153c05f85ed0bca2a7c5598485132e26dc96f81b306da4ccc82580a91b3a26244c689591422182495d848f81f20e0c871448595662b545858ae30c6a2fac17686f8858b005456a888516162224571863504b22b143408a89058a17b42f28ab3187a2844509898d133226ec0d98d9c858b22145858a8906e2005456a888915c618d43ac82c5059e34e45088a15125e24ec457848515de4e3c52b8b2b074e06e42474485802a2b544428b0b11122b8c31a8a8906e20b1469c8a11125e263416782eb04b22b142a789ef14ae08045598d9d0e6e25f2162cb0b0c6a0964562868114e23c049b0832b0042232442b8a1114264a2c4c68999137606cc6ce8ab284b3176412c8541090a005456a856b0f4a1eb42b48aef14ae00842f88b0b0c3622245718635058a2a241328a11131a24bc68f89ef1566360c53842c59062391c1658a7103860b1230dc5f1161615ac3d28aef04b2150424298e9329d17c62b587ad14ae1e9457785d904b215a43c78541090a005456a8a9f110a376c67098e910623ef4544949714e22c04cdd83a51966070c38689ef3202372c495840d0832104455987e9128627d40078dbd03223fba2b5c2590a8212142ec856b0b732214423456b84b2150424285d90ad62f14c74962c8ad75da45a38a71059a2c2c12c8541090a005456a888915c618d41c08c97036e15ac52b81c30e9e2bba2b5cb4714e20b3412c8541090a005456a85d90e3e44044238c4b15de295c4428ae303862c2c31a82c48a831eac85980970a7702c48e54485961a09642ec8a9f0a8233845a393610f4a15a40108aef0ace2acc29d841b11162b8c6e48ad5090a39bc00c80891c8a4d0cae889e28acf0cac2ec93771b061bdc700453b8a822d1c3d28b0b0bb209642b48ce1161a2acca8c888f0ace18ec56a86a50a7616f4544877905aa08448918f968acf2c2c7238a8919f209922a0c5670bb22c3412c9101109a5ba48b185691c7657442a04569a3961dd405885c08acf29c4a8c82cd161a09642ec832d14ae159c41687270e3e1cac8e58aef0162070c2df85c1094611943ba8b0b239e0064b7486cb0072059c0b68bf48acf0cb42ec8259161a5ba4bc584630a8316f42e0867f013a0352251c27907023d3217ec2fd0031122669c8e23087b18bc87c4261801a118c6b442598bb21d6441585630ab64404130832b14e20b3412c8489161a5464251843c89132f143d28a7115662214444874f1616609c0db82c59c0a34e212cca7114ae156c559856315aa1514415875915de070c1628541153e096468b8489083618c4c7489c90a971c3458045418f56425463f8c4b110a4712162ca71059a156c559882b0eb22c34a8c84a3153e106c16244a38f5611747a28c7e858b156c559856315aa372412c4261ab86158c2b38545105617644f888c910962bbc16280b30b7209843c68fad035612243ee8b010e1a3d9c0f48d012a3242345444489953e156c559856315aa20ac3ac825914e218c43518ebd110a263493a8b0a84c302742ad88c90ac6159c41587590fee5674ae08261087b1a8c12c426195de2c04586951910d6287449d87e527522c2c1308a88858b27c454f855b156617644648aef08364404010884b109a158c56a85672d3203ac076808d058a170c2328779087a0614cce8ae311063724586443d905e387c2d78a6e858b1bbc902427b82da443a087cab3161a1b3c175810f04f61eb43db87b301c20b12087c1c71566043c56a85490c6217649c78aef1a3e26248808af90e1622c2087c5d9271e038408780251eb61afc01f427b887a2acc51d82eb161a1b3c86b921b080e2c2c56a821f1dce09ea21ecb0d0d9e0bac1968a3b06de09bc55990d7080e36e456a436f961a1b3c5a6426f80b209ba17cc0e1109a006400a884b30ee223a174c55d2a52163c2c99615085a2c52155c091243d0a662f0967e85132b7c8638ae884df223c82d40638aba018c31696e52bb508062f281af865a4a22087c5630bb202cc97b4097a3ce31fa031c56b001600ec5034025ac5a0066087801916a2025c0d78397004a075c1949669062e0b8cad94025821e00645a88063035e0e5c13780970cb200540f1802504020a2414c85bf0b7a47340e94299907e330a012c0630032043c00a81e30cb20094100c015040100960d7810f01c20094416822585c246a2012c289021e00645a881af072e09bc0709647004a) (ReplayFast.packedGroup 6 0x1e540f985ed10a2223c83c8ac506da2b54a2b80e086db1c2c9709381143a0b5c16c893b1b9a0c8ccb28c8684b30b342f8406f81de01bc58685ed04b22b8c5438c4b0f62419a12cc0ef193224e4613806f161a005456a801128962a220d7cdd119dd0266c5580e080df0044544881b14e20cac432837110a617b407780bf2cfe1b3c54483ad14ae2be464c82d503e6374c49c893b100620144a28955068602641ef401181de2c2c0378ac5038e295c0088a711bce2d1c6f2888511162a245868ae305aa084c33f868500922b52008cb0b00de2b140e382eb0022221482982cd161600444458ae3110a2c3407781af15aa1a140378ac5038e295c109cb0d15f254640f1cccd1ba22d820d7c5ed01c2603c65b842d2a950046585806f158a071c52b82eb0bda03bc57c884b108e238c3c78aef20ce0b340f9870b0386084c558840d15aa00443b585450a922acc6f690e113a20334643843f183d004616681f3035e084c2068b0b03861c2c3e187a1156610747f3908700f221744988ba72a96216c455843f09ee00448d641af92d224b4979406f961617b423880ef15f202fc2cd81e314e206bc559969101c22b5412c884f10de0b340f982bd161a211c8d5878f15de419c3b589090f862b8c1098631083a01bc498893311562fdc979890e857b29c41669239127226844f6870b1602234c577425981de078c53881af0b365a4457c888511162c34b3090d12a323334166958283c7166c6f281e3151222144458b0d2cc2333450e893b01de2be4cf9959483c703bc57c994115de1c2c6f28a89109e326449c9577332106be2cd81af05d603bc0f1884f0f42419a0f1c2cd01de2be42cd81af15de1c2c2f6888511162c34a8c966127022b5487a980f196e01a421683692a960bd4544892b0b3a554a0d7c5ed01de2be43d8938f2356473c52b9519161a59840f9989b10d903be12c81b3035e598407797f3131106be077898d13122f841b681b3161a09645628759017e1b3c2f5888b161606bc5599691189a15a4898936115de295c15e81e315aa1f9434a863b25c20edc28542bd931a284457787f127ba264c457898917c22a2413283ad06e23334326869f1176226c46388fb057a06041f04569956628440d98b0d14e20e0495d8ad503c615ac5448f970e4e64620d7c36d11162c2c2f581af0ad229c20d7c20101de262466281b3161a09645628f0106562c64048802115aa1a8c07540ef86da06cc5868259158a06bc5388f01065618742f5888b22624a24585802101de2c6404889ff1ee2380456a91cb013a1bdc72d85990fee4614a3240ef835e29c4780832b0c3a17ac944802122622bbc54f825915665a4420d857b00d203bc0758185017a002417189f68c3b06bc1b681b315c6188c41f864715de223c30e8ab314e23c040d98b0d04b22b146f28a89075a457460246a3813a4ba2323c62304b206bc571861d2d222acc0d9966114e23c0454f8b0d158a02fc20d87d11b3a15ec56a864703c62a246668a1d133243ec03d88d5245a3fc2311c259035e1874b488ab314e23c0454f832b158a23249448aef0042106c6ce857b30be01a490f802907323df230eca7109470cac78082590bca08044648021251506be17581b3161a096456281af15de1e942518ab30ad62b5430e85eb239e2c2ca8c90628c3b2b1456a8ab315de1c7c3d28ae30c62514a2b5c7a506da06cc58681e32dd20cb47b699d50bd6223c8b7801889471e9417581b3161a096456285e504025464166856b15c6473c585972909464b8456a456b958a15ac0f492b5247115ae38f87a5163642e20d7c1af04b206cc1b68ab30ad22c2c445966115c6080452b81c3161a2b1405f82cd2a3215ac1b4837f196e2b548819381016a28743878711015224bc44b901f05ed15ae0e18a171be915a6100836d03662c341758259158a214c44784a315aa1a54bdf44a38bca06cc58688d1088b01a471141af85d60db40d98b0d04b22b142b781af081a106c54f85ed088a2c2c44784a315aa078cb74832d1d96006c37d96051c45128e1d99062888b15bc175836d03662c3412c8ac5111667cc57196612dd200d40f18ad50c6229820d7c259158a151c2b782eb06da06cc58685770af604ac03881af1616222c57196611fc618c456a81e315125ba416783ad199a67cc6028a1d14362a7c220899912b6251448d90c8835f15bc175836d03662c34429863b111e2b542f581e3035e5ba21b6c1b3161a0964a8c856b15de0db4196832b14ae29c416681c309462c2c8508a9f1a2e15a44848a89161a546453882cd0386128c5858ac513de24c44958b67167e33149758b4f26fe2d1494b80a9113a07bc46584450d3a4a4c430854f233915a6586951914e20b3452b81c309462c2c5628ae32cc25ba45588ad50a9e4e0497080d50e1e1c4450e8a21144624444cc89bb115e4a4c4d6436d84b215ac57781b3161a0db42b48ab3153e106c30e8b0b14fe212c2f58ae31b922b5455898b32dd1187612c856b15de0db45598569153e106c0d98b0d158a18742f58ae3195e334230ec2590ad62bbc0d99519161a33844288a710f5a0b3452b85f18386128a162cb0100321c345238ad48367096416281b3161629fc2b58aef14ae2b1400a8ad50a9e216c42e862f06d217c4580870d0c3629c46708a871bca2b8c54486810fa2)) (q (ReplayFast.packedGroup 6 0x2a7c0778af914ae1ef4219842b0e961d142508ae3069e2c042c1893f12be4bec562855b06da003ca22814b0362051c3ee458395f207cc2fd82cd153e4cd4a0983b1075e027457d8ac50892153c3408e5f1cca45ac3fb88cb09fa268a259caf9153e24ec4cc941325f6027457d8ac489432224250434f94ae123c5858885069d123e57c81f3059a2a7c1c08635091e215c5628a1115f624ec04e9412869f2be43898a5703e60b3454f834f0f42217449c893d12762a241b4894513aa25541d38fcd331236f41a09697234e110c28780f7048e2cba250c099085610ccb0f8a570bf6057453882cd0bca004454f80ef15f212842c194eb09662c042ce8ca1091e2b1435785bc891f11242a7848e8b3b1acc1e9922510fd12ce6719325300243f401f81852a1d1286b0f8a570bca212c2fd809902ba29c41668011153e03bc57c848901a203640c38afb0b2600bc56285450ac21124007848f1602095484593252c19123e38989ed324d122638087070d6614f2171c09902ba179400880ef0766219453882cd15f20354562854f0d2a4b841098a1b14ae1ecc7ef8aee81ab0ecc4328a71059a156c57d8211013a309c06a84890cfe1a1458585bd15c6328428a888b237908ae04786610b2502662f280991616603c56a815d14e208ac52b82cd01de0b8c4258445911622145718b0d0d0a084a171c099161608ac0ae8a7101de0d3c49c8c6d05c50d3e52b8af903e6326499a8a6d2a310b8e04c8b0b02ba29c41158a57059a1794171859500d20bd417b8cb3036e070c5448aef0f4221043ab42e38bca0264585980f02ba29c4115801101de2be4c0189f5059a15142af876b001e0b8c897859885c7157c3388ed32c1a095484584d08133004411580ef15f2600c4fa815d14e2179454f82e3013201a48708595158a20ac2a2855f0892003c1c0834f12562c8c6fa434f95f2295c0f982cd174a2cfc47f876f19321c4c3fb98c9160102660ae8a710bca02642cc862f0c91026604c815d14e208ac52b80ef15f207cc0089803059a17941a7884b019a0e0417a89311256275459f9335074a21f43fb876f087e40dc60f8ac4869f05745388e2316190266115815d14e2004401089f50bca0d3c4208099161a1114870928c81330d3c420815d14e200441158021173e026425089e8869f057453885e500222a7c0778af9069e0054625809915aa2b8c3248d3900d22844870847593324bec562434f8456295c0ae8a71161a11d4317834e88eb057453885e5088a1662171c15d14e203bc57c8a5703e60044c0185e5153e2bbc3de884708ea123c99a80992a3108ae2f2922702ba29c42f2822b0b1e50cc57780ef15f21c2c2ca80690c5e0b342598b0b00b2603c56282e315a915a600a8ad489670574743422b865a057453882cd01de2be42f285450ab615744258f6d158a2b54577870b05c62c2c11580992cea2c32171c885161a54649c0422b82ba29c457780ef15f21c2c730415d8bca004404880bd02ba08ac2ca882f0abe0a1c007422b802202f40ae809106561794171882f05c2212c9bb8be9001e13e4115831710b21f2c5858b010fca3db4577422b83ae08ac36b802e85c7024419585e5285e480c14381d7001e0ff42138f7b005d05762f2800900160b8c2b089f531ba4ddc0ed84f9163d02f6048832b0bca008436b8e011ee205742598567017a4a2c1718433240633a418945678ab6159c6f344b39ee20cac2f28e0102ba27d4af880bc87c3156c58585e507c257c49ab859514e218bc250c0690c910f86077801106da3dd45778afb016658443fb843b0bca03bc57c8b0d111e4fec9138a5686db02c457d89f486975cdca944259859a1c2c3ca905c837f12144cb4011b3e6004204cc01511122b54037c63515c5004600885ed01de2be452b8099002a2b541a583a5037e2bbc385806f0c5e18d431d8ae3156622242508f3b14e22b141c0854f0c3501be52b80ef15f206fc577879500220d2c1d783b1074a026400a8ad500de07cc19b848f14e20cac16f8259156615241b692bb06d23244187436d8e160e9400a8ad510ca28445058dcd12b62564a008c870fee143c44188a5119619fc4f38f3d101106fe1a583af0762004404c801515aa295c03783370bda03bc57c87b13282312c5388ae307020b3431a8ca31a72325c0348a11141606dc0df81b919a624bc4ac8ab30a92421c038895b0e2a66e444e88f5119612cc933434b8022026452b80ef15f207cc42985ed069629c41c082cd266a24e46138c6d1bea0bd40db81c300d22bbc3d88cd31896617c69c434b8022026400a8ad500de295c2f680ef15f20cacca082df150e21345778ae30f1e18d41a5936926d60c44889836c86970b7c00a802b09b60d2c1b48311061e0db6041941f2aa90d2e38581f310ae284450a8dcd115e1fc46ec8c8707be0f74287817d22f509662f6832b05be65044299203012212849b489f709e658ca04cca5701de2be40f98011161a546404c80fd328229c207ec34b26690266a8c8011161a295c0778af903e601bc577870b0f2a4fec401880504b229c416f832b07c2026456a836d158a03f4559856906d20c4418791130106507c77e856b807231f22b4c63b0a9240b442b869b1422142e6c388ca81fb0b7c07e920287c3004452b8b0d2a322bbc429825914e203bc57c93fb100a) (q (ReplayFast.packedGroup 6 0x91616a889d1132232c1dd82448df754e46b246f9822e021237bc53d0a2a1ab472046efa5ca172c36346d7910a21f2368c10310611b364ab85788d6701d4368414b802a052a351c75d15090e862cd83a08c8f040c80e4623a6863fe21dcc56507710db6081836c86671594199461d82122ee230dd5c32fa917c6ac096ee84571574115428785c20a1a2f6c5651f6115864058dc4822f157c87541038abe045a007c103001d0426084800e810302040074085810a003a032c065001d017e02f800e80b7016c00741178ac2003a02bc057001d0106020800e8017002c08b41138016044a05cc00b017100260048112816f002405b45b79c5e2b8a2d7c8370f32295a2cec6312939160e2a48639082e22b2264cad915ce1a0456444b380223d72250c3af11951216a668cbc88eb18d472c445b802228ea227c44f155d11163d8918a87d30ecc58943e196162c340088a71147654649238ab287733efc2de406180c202e21d0d7710b4a34eccdf436d8cd640721a7c3a72ae10b8e5858ae3151228ec1d3957115a90af6444821307920f1c6904213911221fc43e881321f9078e55b8aa914f628b4ab88aaa837f39c47c3800e83631bfc421870283070574586412f825e060c5ae419b85be1c8412f81d51dea58dc63e415da12e2b520aac88f1789043e982810e824b151c626410f807e203468940ef8b9e2532045c13f1da6197c04582831d7503ae2cd86cf0d0215a4b3040b185ee15ec1f49294813328044fc815513aa2cfc662951529ae02ac411882522d6434c79988ca8107049409686da802302645598011153e020c2f58ae30bb22b1407780e115aa18c457c844925f2265c3408b5f15de266450e80bf01622c3407599c53006295c5598ae3158a2b54318844925f2265c5f58d9d082e103c34089991372266c4ea8cc70db259ec296899d0a924314303819b008a2274826897911961dbc3fe84b881d7221424240b18d023332041c0eb161a020c077809901c22b545598011153e2be4058888b2a322b8c0d891031b922b1450e841b021e24ec5778a711b1e379464c40b181d62c340418099156603bc0708ad50a922be40588851065a0cac52b81f3057902c63c7808301322acc07780e115aa15240088af9244e338405840eb8106026455980ef01c22b542a4801115f22214423922719c21e3c058c4c90ed5020e04180ef0132038456a8011153e2be4058899701d62b1422493eb25f22c346258ae281d7020c5a38a712ed2057416680ea81632fac077809901c22b545598b0b0c76152405f81e2810703bc04c80e115aa2acc585863b0a92004454f8af9017e1e3c0418ac50162084c41284490a92265c4e8845a816302645598011153e020c56280ef15f21124058878f01c22b54585863b0a92575c57787b314ae06fc543888914e20e0485a807905c624e44e88a5715f207cc99a8df30edd0b8e1c0854917d631b44d08ff327b625a438b99b8837f02640088a9f01062b140778af901c22b5405f8ae3037e4bea041c0991566004454f80b101de2be40708ad5161618ec2a480830f662bbcaeb82cb059a1e4c538408381620b8c04c8ab300222a7c0778af90f1e038456a8b0b0c76152452b80210f7a07cc1a78a71065603ac165882505aa2dc4544893913a25e746ec802b0fee487c5b680831c3e54840768e47013a16dca7f832281d703bc57c8011153e026455980e115aa2c2c1718a57069e29c419581f30042152407592b71312263459f88ff142232645b087090e264aec1d28e4716020da477a95c281d703bc04c80e115aa2acc31d80bf00d20bb478b80ea869f18ec2a48381059a34e415c8c97142201e4038898d12b64f6c38a929485c700443678a8711121abc11485bd28c23042109cbeb03c70bb42bc410f859a2c3456a810f0d0a078c52b40b1961a1e3c077809901c22b545598b0b0c7615240088a9f15f20574538832b2a3206c456282e301623334816986b14360da4544899d05be4314188911301e2020c8488fff04ae3b8a058c0ef00222a7c04c8ab301c22b542a48b0b0c761e3ca8c82e315f22c340d88ac502ba29c433f86990d36084c2df809d01623dd47238a8930ce0d3c40288ca869f30f4c3387631415084e415882f0aca570c10984690b8602cc01f85af1f5e07340ea87bc8427570c195821285c72c3457c8b012f4a465c1dc8ffd2816286c2218385235e0f52109c82f211609540d2825f06260e8418741b18d2a2a44970415d961a03bc04c80e115aa2acc585863b0a922be469c8a1101ab24ec89340998132035456a80890bca03bc57c815d14e2035456a8147002a546458681b11616223c07e885103e60cb452b41b18bca035456a855d0456005404c801101de43d400c865f010a3dd47014147802a2c3446880691c462c2c4458d5c81ab05745388099059a03bc57c85e50022051c0d88ae318962c3406a8ac50a9e1a546668213143a295c49d8e33224e2c2a0d8c14702ba29c404c82cd0bca004454f80ef15f206c497d8ac515f641e4bb4905b019a295c2228eb703e62c2c31784b324e906c64cb8999184e28748818b0d108e22146678b0a828f057453885e500222a7c0778af905c62c340a3832d0f66489c5cf8aef110a2b8c58583810c6a1f9442b8b0114220f8423a414785c62c343c785fb0132057453885e50022) (ReplayFast.packedGroup 6 0x6c40688c4b0f661ec45e28af90e262a7452a8ac307b228e2068c1c1036606c444480d1102e20545af90fd007e00ec47440d19112034443f8889036207040d9884f129200ec52f40d1911206c40e080d103661ad487e8813109e08a424488890382213c0688aef16a214dc5444489802a15143ad85930b1e531cb0b8488845307040d990fd109e1ad440988792c5a06cc15881c101a22bbc00a88530cde3b443cd8b5115120e4c5c0835f022653320e0c229111206cc0e090fd102614de9a8962c838306c444481c104524ffc1e4853700221c12114c88903621a5c75f80d10c062bba0e0c88910fd03460d981b111121abc42581c1045200ec29b80ef0de20344382422983821abc8d1888910fe4ffca8641c1911206c40d991a30d5e070440b88152372604401f41c1911206c48d1884b0d5e1b3c3de8329045215f20d9c88908722b140d98a8703821e6c4448487151206c437d87310cfe1b246da8a3e8f3700543ad8bc11592153c56c41c1911206c40d986fb1896212c19481c10f791bee0d98aef1112121c0d88c4b10960ca43d586031112121ca864603802a2a245628ad514ae2be42a7870b30f106ce5778603111206c40d98487002a1bec48987310d5e1e6c562854f15a91e6e5a88a888e632204b4d89488df7180c0d88c4b03661ef2301c6970362222442585eb80220cba243c87d10f60f1c87e41b3836606c462587ad14ad06ce10581b11112212c0d9832e838364c47cb41b183621b240e08603326258b2121d69b079631e440b878c8383180c0d881c10e62179c2e888890f4a1c7c37d969b0c2906c60e0860332621cc41d288650ba217745ee85e7002a06c43848487292e2a249c18a9315762a9c1218ac2890f17ac51d41b18362180c2e885dd0bce17ac444879b0fa6121a3cdc1b10382525c301993110ca17442ee8bdd0bd621145628a3b16022bbc053870d171106c6301871f0f4a22249e881c10e62179c2f5969b065e443c13d815f0f36311c0d8479b9a5614f2301c1c1151221942e885dd17ba179c2f58889002a1b3c5b38a9315762a9c5178ac10c0629948e9807715921e6c69195c7173d1e6e385841b17f22572301c5d116ce07042f58a2f0bba2a9c00a8abb0bce2a4c39883a510ca2f7444486cf16b23d4c5448ac10c76575c691915f1496004c3cd81f3265a423449c893d0e2e2fac4558b8d042a09d410b424394ca63b403b836b1a6e24ac499894312b22fdc6de83410af215ec2ff86030486091c8cf4b9f83821cc42f385dd111221ec1e9946b1cce234e8a988d296cf174443285dd17ba179c2f5874703822a244cf89411ad6116a5a8caf90e8e1c2c16a91f483832d4443285d10bba2f742f385eb0382257e4eb895f0e8f495c56241c18e620f241e3803f111243f443d87f70a322d441d285e70bd617742e88ac515f22acc51d8a9f07b20704c3e8a5714e2457c57747318ba217742f385eb111200541098b670e8e2d4443e887f0fee5d8c33f90fd05622acc5cf82df06ce0d7c09981130012019441887090e62457ca6a8a9f1cc62be25cfc87f0cfe21945ee83a112be411a5cad04121712e3631d90048df709dc37d4b89905247dc4a0843f1e051d1e544888917121d1c57c4b8984262c045b385e7153e17ac51d801515aa177455988650ba22f745c689ed17120b3c5c9cb0b0d9229c25c6ca9f08923a725c4c63b171128c6518807715512e265f589ed05b61fb48024b698e2661e25b3c5d115892d7e4448747aaba1d1a5acc6c915912d464448b4d8932303c87e46978bce1edc62540a58a9e1a5c05285a496773efcc18875f007d0176c9a805c85570c9c155464b870a192c6164b2b88aa3eea19dc4f9270905263b682a10ed1020e1db97a2809b1a0431a89fb13f2280c6138cc51376215c13f899d0a9e169404186db134218240a4804d11760cecaf14b238c823cd258fc54f16512c761668c37261d2c66bbe9744956331ac5054a9185820f8a53fcc790f1529ee3408f2494c3199c75b4a4791ee499a521c98d12b60b5c80242ed8c760bb2467c2d7119d285e50385c08a77281c2e085bd016614ec7b44a0790562c94ae149ff8d3e4f8a4facfd532ad27c63428dc082c727c40b1800893e361340b1811293d3171c23285bc89cf1b6436d84e71ab1279e64f88032549278e3d4814c93b3200c5e949ad8d360edc43649a39b1615dc5ab9210933710fc97c497d91164c1a15cc077057125e638f93b892d319fc71340bd9e0202f24abc7a506db1c7c3a78c4103ba07541b6494d8bba1bd42d94947977a4882498c5dd0ab64d5c7c891d909ea1bda496c5e52819025e3d58563012d246e218853f16361d5c0169158921f1c8cb6f490d95f61652471c6811b624bea437c55d11a266cc32a97ea90c3417c666485194220992427c8892f3d20ce8a78b02903f14f401d851730a11f4644290428ae706f42b991d48f3f13b4a0346ed8a220a5c46345b38baa316c00e90951bbe1eac22e84ab035216cc376855b294100ce2a486090c0e34fc07c803309711e4e0ec8ed08f07323c0ea810280eb193c03a8dc68f03193427593d68ef34f743f588bb315e1dbe934886a8ed71fbcc5088bc8ec71a4496a86da85db2fac17692b68ebb0b4c03882f68ae7208c41385728e8f43f443f4707921a07e2381c7290e565f4a1ddc775274d)))) (q (q (ReplayFast.packedGroup 6 0x4c0bf871330c20b54cc481f3127224f449f843f128a22ac4768215018e03240db809d0146027c03484470322091c0dc95c3068229c42e083692d99045608a8af88487004408a9659161a0a9c3fb88850cda2a2400c82430f6e1754425832f2aee2acc57c8a5715aa1524c3c4243854e1fdc58686d71d423efc15482b3110a19b408a80d100321e3c00f87bd00b228fc1948235036e2acc54f8aef2cb22e844e58bf712e904563d58a9f054e1fdc58682c7110a19b454482d5054e1fdc58686d71d420b1c7df88850cda47c437785b504861ca44168fad2b861e9400c8fdb022a1eb46f38a890f560e9433f80d115aa290c03489f719865d144229315013a26fc1b4845b1602295c5718ab3002605fc2a48631018e23ac46e4a43854e1fdc58686d71d420b1c7df88850cda47c437785b504861ca441687a51f5a1eb40688a47073e5b7c5214a47854e1fdc5868ea1058e3efc44286ef0b6a3eb4ae187a50f5a379c3d580d1108a26fc521c45b14ae2b8c559801302fe18c42a486cc8b6b118c2da87752c0d1bbe15387f7161a3a8416388850cda1b043d587ad0f4a47c4a4b86ee947f2214068801920851bbe0688011215e0cbc55986ef10950b1e15387f7161a1b5c1d2888523e23a8406880190d8e0b1c4afc45b15aa2b8c5628a7111c7674471647458a9e0b349c142c7807a221472b42a7858e116c4af8a9f2f4a2c340688ae31616005456a863516022be438980110fee05fc4718ac5147e082c00987bd14aa0cdc336883f054e2acc2a486b30fd61fb43e386cd1486228c4d28a46854f156ca8982a70e8a445252ad29908b51d1642787450b2928fec1b8a5692bf1ec4b16495d8ba21594a5085c10d6260f2130c7a504c125461bb930e9293214c2e585d130bd24c6447827692371c9c7379343044a133c23180890ec9244e0439744921f243ca5286270c56147401f490f821a2daa474c38704fa4772430c82f0b1d1b8e238857486df26b44639269219d051e20381470dc624ec2038015161a0e04175845b15c62d3ca8c836f172e218240ec089108d051e2ee81468dc70054586951904f1123e2478015091e0344429801105c5123e54482cf05d6116c58683ad1e5a09e440e8ab312762d3c6bc80c1158a07946a542a78b96156c429848f054e045cbe98592891f172c2ad85bf091e10c4215843315f6586c5e286e30b26114c92c46e38f4a1b8c33d888f00523efc439874f16de077a247c55b0b9616fc2c78ec3091e2134371867b005a13dc5a987572c36089c0ef448f8b961e943d88a8a854f156c15385951d865034be942a7813a18bc15387b314e21e942188d39142224ec5a78a5716022b54068848f15c50a9e2158433309a017c42982a70cf600a40a088a705c50a9e21584310ab60344a7586e3054e55ea464c70503ba470c2ca831108564d0a382c7050625222603e80011e11220621887b10bc212bc2558515123521f6707840690f71e948a04879a99a49623e9c72316411cc639886f19da60e5c37847318fa61cc4622884f8e4a243a3e9c7830f37165c398c43331851bc676981dd0de20c54382c82d16424d0a378ced303ba163437846fb85be3274769865f03ba357c18a86f18eaa09a448746eb8c6a4c72295c6830c6614ac36c46b5805a516a34bd0b30bae02cc7c685bc8cdb21ec43e83c71f7d19ae4438b4c8afb07cc4e98c6687b32b5422d91f314e10a9e00f94b300be0a9c586809d197a0f6453842a78f4a1c7c46495bb054e0cbc0ff81d904710f66a8c86eb232d08a62ad80110ba208a41ec857d0dca199c3358b992af6426c8d985948afb08a41ec888b0ab600449ab90450afa0fe421b802b286a5f4c57d8b332b7619b435f962c8cdb4d5c2be83f9208a00441148437005650d4be98afb01a22c345cc935707f20cbc8ba87752dd2180e2ad978a8afb0044822855b0ba252842e084878d623d0a1ecc55b0022174424394a10b821ac41ec8f4314c114dea0694350c35121e82d84870ab617448db44878ba2416c008848726da46d401584f523b11226c278b0c890f174482d82290ab600445458ec30eea118ca1a8453106108a62ad80110ba208a482d884b12620ca433387bd07b20af63ba82bc87b3156c2e894a10b821ac41ddcf43307a10dc2ca42298ba2156c00882292942170435886e51e864112114c88b0ba20044068822917d20eec1ec862f0cce121c53793690d6d121e2ad8a891e0e2c3458582d51e4e08421ecd35712a241121ddc5d10452156c2f6934307b20eec82243d98ba217b49a1855b0cce10dc2ca83bbac8e5b7a114c5d10ab6004411495d50b2a163ccd9866729a617442ad8f9129d6222c0688841003e53cc01d803907760f643de846903ae003410482352c5a208415287de87b3156c15ec4632c0d08a62ad8011236a0fe433384f5268608a435683bb106108a62e8855b1f222e64cde92228427436c72341c187d235420d9c13d06c5034600880d08363190445f40d181a206c462587b1111206cc15e82130e425a6cb5890fd129106ce06881b118961ec44448bc503661abc0e087312ec619b20e0c1b11112542a0d9c889036203445e28af901a206c462587b314ae2b1406881b118961ec454f81b301a206c462587b30f621e3c4448bc5002a07045448487215a1fdc4af8cc083831124cc481b39112) (ReplayFast.packedGroup 6 0x1094b2b81ad26d2003c62a41ad816206b2254c0e1264a61020d6ca8901c22c2c1b88c9915662b54121893882bb175425685bc816305740588011065e3dba058cb0d0f6205740d68529028e242c39984710eb63f1c00884a90cea2b345278aab14662af45348b772652396c31c863d143a02844c6892f133202c43b08c3e8ceb19d455945298e4232d44de874d21821f82254cfc70eb600742548acd155628cc55e8a6926522d5469e44a990d22d544348a1d144226644dd8b850db61b642d18529087e12a42068577166924663d88c1c92171ec472441ad82ba4a6c0d6415d8f6201540ae90230031057602a87b111c6057438f8b0d028e2a24672953515f105763d8874f0f623bbcca0934303aa2c3402a815d11d7570c418415d9e0e0572471c721196a453c3a69325085e109401e931b0b692376ac08830915758e49a148198abe164c2c7808f2a911ff604888c88f8b033457d43bb8ab6172cabd85c102d60eea3bac0850b251d1621584848e07059400446ef85be3ea40df45b58fba1f8428f84d08b631e240d58d6485670d7c5e68c7d05661e1a247cc97142206dc679895a888f223c5e140dd8f6210c461180dd21c110f62068529095d09ee750827b0dad0f2e55e8acd14d21d14519439f8a423a821b6d6df06210cee416872b0e525b7c1cf43078f0a11942df888302d2443a162c55b0b963adc19d859483f331fc5e38e270e061b94822410b8b72221475086d723e2320c2d88a7e818f031c5808147161a042c3fb81f9161629c400a8ad501a22b8c31a845b070205fc69c8cf114260e944dd8d671105042e0638147161a1fdc58081f91616005456a80d115c618d422d82c515123964562810b074a220c33f8307136e26743f28aef06da2acc2a48cea86db0b7c61185cb0ab6511482a836c860f116c0688daf15c5042e22d8147161a005456a80d115c61fdc0638b0103f22c2c31a8e59158a0b1454482df02fe042c41387eb0fda58b43e38cf106d20e1480c88bb14ae0b1c57c87fb0ffa07cc46380a30d0e0c8c3038987127d042e0638147161a116c0688ae302fe1fdc58081f916160c1c1f1829707be0e141c1801515aa042c34186872871042e22d80c7028e2c343fb8b0103f22c2c0688ae302fe0c1c1ef8369002a2b5431a8e59158a0b1454486db136e58b416f901914ae005456a82c715f207cc0858e4706da2acc2a489ec86db172c42785950e920c52085c54502150b1e16f82c6860f116c5808147161a034457187f7018e07e4585801515aa0b1454482df12aa254c49d8c2716ca1f945628aef17aa0da480c8a5716c22be4163c87b24b10b1616a83a706e2505c4a9894525a107e600a8ad501a2221475086d723e2211c42481f900aa0ca454483cb07a6295c15986c720b616c4559878b0a922da457c41f98dae0e94068801514e2045436b83a5110a0344008866d20b65daa0a3c0c708b6051c58582c5158a0b1c55989b303f10b1e1628ac5028e2c2c00c8ad50d2a21942a7845b014e16944cf89412f4a031c1638ae312fa222c54f830714ae40940098a891b32015403b8a70860f36345a742c7858a2b14712845a858b051c58580c718022b8c00c8ad5058a2acc31886851bc2116a162c1471616006456a8865018e5e946008ae30d0a2c043ff880108b60044611826f003a0cbc6668eb100aa28745108a23153e2a2449d89bb115e412c16a8a0f24ca4702153d1512205051e0a38ab308b60a9c538807716020b34162840715aa152495b87c512310b1622d82cd10a62a249208951077a24bc6b842a7828e2acc429886516020044bd280c70fee3e5c38f8e4d03d25464153840715aa060ca5d85490c76465470a9539060e3c74ae1897305664ee41b1910310da4734571867f16090a9e43295191512427c16a8371127635c2067cb010e1a00440674243984e4aea0a3c85300225e9443280c7028e29c41218847111e0a9c562894d06da08a2153c865018e5464bd2845b0fee029c1538ad50a9e1a549708a1d127626641918ce70b550a9e43288532f4a031c1218847111e21340a38a711a220bfc15381bb10f90a9e43288532f4a031c1218847111e66cc0a38a712a322c045448371204a24ec3f28955143a2bbc1ef8ccd1d2e1bd421981710cfe3e6a121c45b0b96177456281f998f62b8a0a3c85300220bac0fc85cb0bba3d740a3848e83f3116c1c08b0110022194bd287590486082ca8c8e2304f203f4039892f259e07e448583d48487031c42682eb0bd506ee394872b2dbd031e0dd8243054e2f0406397a50f5a295c22d87ab153e004c0dd8243054e006456a8ae30d0a05fc6668a1d144231ec47589bb158a032421e86da848f1dd4bc541bb818e0a9c00c8ad52f4a1eac3d285491566153c562822915c61a1422d87ad14ae15542ab882315de1e3c6f091030c5e18dc3198a1d26ae06ec4e38ef08487091c153824314e2015406942479602031c55997a50f4a2bbc3d587ad054e00643c7870d08b62b5452b8a9f1342004c20d896d0fd21f9c1628d77258e18f48d04243818e5e943d687a50f562acc0088818818f2c3406887f7054e22148f88ea1018e1b1c36b83a500325a6c02a895e822b116c56a8ae311c62b12063c2a70fee2c3436b83a51d422214068878f0cda3efc544828f0486087c3d88a9f022a116c5808a5715c6)) (q (ReplayFast.packedGroup 6 0x570c22e86968ca320ac81f95c28c8f221c53c90108ae3213c2cb453580622ff2201c4030a0750bc0e6810288070244a1781d72b410fce211858e86ef02745e34375996a0dd495f874d229e238c27897011da6630a1bace0b27ed0d1e2118594867313043ef42499062570c2018f2b08cd06e6355862683631c8495f41518a061b6a090c72d099e14d472a40fb81f6190431f88c281f7215c1c287ef1185014601794eb18c900d60e781d90c8d00c617583f3006a00c48bc86cf18da0ddc16782f519ae29740dc8d271412309c42b84ed0256228c99d89ab068e01443288719337100c610581210362048410583f3006a335c4a28c2706ee0b3c5748bd510ae09f427688a3067223dc4d080fb006200040ca9906824331b4613837706ea215a07dcc2706ee215c66b89452d965a7c0ca8601006100d6613837710ae13b466b827d128a0b3c1d696cb2d3e065409088c3114622ec4ee89ab01f6268430090610062082c01a40fb84fa1ce43e687f280a3335c613837710ae13b413e88bb07e60b3c1758347134245e4830869a8063335c613827d06ee215c27688c3123e22fc48188a311ee251416781c90fca092402880fb0062054435443d58e1e26820d8c2cf19ae309c1bb885709da0ce44d0827d0d9e31b417a8571220a335c613827d06ee215c27683d503611c6ec2685c48d371b3c88244818e422c0a1eacc2706ee215c32084ed128a0b3c24083d487e7309c1bb801507e61a6a354c4732d951a6e56a8689a5762aca1f9cc6d184e0fcc1bb885706ea13b45d4827d004e277c45f86cf0ade44141a3869b0fe50f5619c89a0868f309c1bb88570c820f54276894506ee0b3c1a3848113410d1e38d87ed068d0fce00a8ad5002a1a24613837710ae3f043548f7910a625fc1bb8c2717aa215c320856f09da251463682cf17520bd40db827d118622fc48f88d9090226843848339032e5b4c3a7840d08621e3c54b8837140225c41a388890492004c1f98fee868f251482887cd068d12063008559032a5f5a1f9c3f309011aa600a8689128a31b46138377059e1aa456b8acd14123cdc42b87f10fca13b4322889b118622fc491891f11b2352417a873f111220dc62e95dc868f3fbc1a346a9984e0ddc42b87f109da190445f869b98da0ddc1678d4926723a52344c69b184e1aa40688688867309f4adf83388ceb1aa41078c2706ee19d456d92bb157119d63548c2710a6034433a46a9802a1a6e1078b0c8d132b8c48e8ad48ceb25fc7084035984e34e44a283ad2d3e048427682cf006a268436786010ca1083e1678c6d06ee083c2f8cab31a6e116a107cc271a7213b44a283ad2d3e0484167911f06ee31b4b6582f51186241445d80690c5e3adc5d48195041e0ce48778ac48a0f01a446243398e720ce226fc4310bb6441a1ecc3d91a7112063d1848087db0fb485544518c8230b21f7c3ef0c0e41a426f8fed0a0e10844b084508b5754a47b591e3239a2e622cec423281a16522becf872dbd14c611685308a5316342c388c8895356042f890750c55124641793bf2b850f66317859886171a1c2ce42db8e220b6c47f42f1914622fc47b889d07d6499a10dd581028204f47b184cf2e89080e32a810d0d5634ca0f8c0850b29066e006872f0b69060e145813d005d019e3908b0300ce060c2ae80151062069c22990f50b2a223c40e41838b96060c6ae8721201a2c0c8a784cd00ce119c2f28a89098e157400a819b0406332c40d8a7103ba07540f84203839e07640f8c02f020a4d3a0cdc7211606453c2668067002a3e2c98d87dd10421e949e887892682086c19741838e4240342f2801f15122c0c8a784c7099a15742b78015111e210c41f865f27ee12444188e7910c63e2c16581a7248a00a43ee81df0fee3fac0f481830d521a2457441839e0e624a0a3d5812efa18acc8d890e819f016c58681471e0216cc5778b0b025e54642038a890262033c73982d50e1224e449d815da2462874bec414780b605745598b0d01c2004456a8b0b0c7661ac544819b028e060c35b83692059060e070818283372c347708af882bb016c5598b0d01c2295c577845b15aa2c2c57c87f10d361a6431d87ef0336231c45d951902b9066e0f88805076a274a0aec179070a33c2058c69515a901961ec8ae280b7016c5868a7110362a2420380b100b600441978b0d2d1a019202dc011003a2c3402d814702ba0384203819b15122ce40d6ca1d127639ca0aecb0d00b6051c3d880b100220074032818303362acc56a81ad1056057452b951916022be421f857c835b2c2c2a4863b2a3229aa0cdc7b10e3e35ca0c1c011025f54640c14065911e24647e399fe80b71ec40588011003a2c3439081ad1156016c4479191108e04bc0328a8922923c346b4406599360194ce5412f8e420bc446e406592fe3f1c3ad93ba80b71ec43908cf50f62016c008801d0bce080c0d6968d11561c8446e8d6929a604bc0328721061501964558064825f1c8462440658e42453c18a405b8f62004400e85e7040606b43908b0d080e391c2a29369033635a488a843f08ae016c032812e840714e421784ae825f22ac9b4941b294a0d840178203074a04bca6181430fee18bc808840d10d628744cc898d0952583c256cf4b154d12a6b078aa7145a029c2d541ad8e421ec43a7874d03ba0754254842f005e) (q (ReplayFast.packedGroup 6 0x1d5a1a5c093109e566c017432d905655b4081422383b61ed45f242038e42453c3aa41d389261d520e0c4310e4237c471a416d82d634b20b0c5e30b3103a639787e0815f1c8c3928d9e80c7157400a8039021a080c03180af001a088c07482df17ea05b40b48d33269e074c32f865d2836162404885c3081103a6057855d01d2197cd0d913e81d3088c057800d00c6080c08680390aba00540e0821b07d205b40b0816b17ea0b2c2fa80e90952163a074cf9719360d2c211858d01ce03a419680208beb088c0868039002a070410d820300c61794204cf9719350fa601c810d0446070410d80150406018c057800d007615743168eaf08121b441658f9706972c34b328a7519360fa4579886d0bca28742ca892f00d20bdc70685f484371574c4881d32af507061118063021a00e42ae821b312234cc0e9862f002a303404e834b107227e459f8f97038229d21a5cb0f14e62c447484223815e1574267872d069644fa10dc0150406018c10d8f972cc9086eb3b8f9707d2313c589414d81ae03342ca40af821a05346998203299a4d3c8f18015015e05a42ae914b2e8a162404285bf0fe62c320a6c0af299a15740b6816b1ed6086c89f40af8aba533401d80af02da04341b3966d0c39018e2ae814d00c6088c3a9421b821a0d848f184c701c6086c017422384462d2c72a82572a51088e2158723001a0534031810d00722fd416f874d13c6088a0a6c10d00721574a89814d2a524d3c89f816d0662165c3a984c3099e00bc131813d24691d4ea8984850c390cc62ae842b090a58520a6c10d0aba053421594cd090a5cd48f1414d8aba544c086814d23c620b416f874d0f66088a0a6c015161a080c086803b0aba0e940b683cf1a66248c317865f0f4a3a6cc4c80af1616598c3918a0b287d018e0b6855d00c624fc491814d0aba05b4086934f00c624fc49189e30b2a34cc3a9816902be080c19890112ec224c249fc10d02da4d3c0b4855d011210aca668d032e8924c62c390110bed0cc6606925908c65332031c10d02da34cc9a787530aba16242c68923029a1e9c03189e300420cc4cce40638aba043469985890cc250d4a06848500c5248e01d874d1cfe1c8c05747538cba506c0ee936b1bde163442789e30ea524763f687eb117524465728ac72c921a0400a8ad68c2305f40bb86111175243ecad85a6920b3aac3ee490399b62af246ecf61158109e65b0889484eb0dfca8e421794ca153c533421583e6004c4c689111b9a085410b8eff04ea2e3206ac0d504f123265648e2314c92316b398c7c91732b0456891a5146d02c60588ac491130dac81547f395c61fcc562482198f6289a40eca1d1b9a2664ab9987d14691fce63d8a3a88933a64279819a8133112404c883a8f9b53ac822476188b62b542a791ea8d53116c562911115c50886424884b0baa1ef210ed3430f1a08eca108221043a0c5a34dcccd15fd043e3d78727021d16d601585b48d2f3d54577468b8f322be2138d343061d058e0b185c0809f251416a8b39199a0ef4812923d078a14447f48037009e012c48f89a11db60d2413890dc83df07bc0fb8a528be70d041a4811f12dd0d1e9a1882f0bc602441a345ad88ba448434b90b70f1114ee22e87af140e2cda264c7af08ba175c29d44a58b9237e2250c431109e165224bc7b523150c865f281d91da509ee31a88570c0e182413f84e1023e4cea0d1c7250e4607c20c5c7a70e3e117463f8789094a34740d185192b8616ea07fc2d72ef1005e1e4835f04ae0d8407f802f09b63bd4084872d07ce09ec48a9609002a05143ed885d0fee2214443832110c618bc76984f709f22be41648ef51062570c41a89fb133a15141b080f1002e2aac5548cab154d005e1648ef51062570c41a89f9198a27ec4ce8beb0a8a0d7c12b836101e215dc2bc806903164af418880170be60cd424b81db044e318a24bc5f3066a076c11389f5083626d454a8e2d1525005e0348311036e20c4ae182c9017e5b5c0f0873327a611c421089671172005c5718bb31496125c526418b906a27ec5f589f9198a2cfc50089d5133a062c57144958e1612520c5c18b092e2b120c5ca6715763bfc5ab82cd031622742508e30892f1a04862439f8d1629a2190c85d110a2c22164c78f0e9a2c5a13dc25f04ae042407f84c5005d042e00887ad0e4e202c13d86bf0f0e07f408581e90f0a10fc068801508b60b245648ae715b213242a78a7b1cb236d453a897f1512040c72342c9802a0b2456a4307874a5822164c0d10f5a202c39387870d7e07f408582c9157a153c3d686bf10161c9c3c381fd0216034455e845b014e1e1421f81e904f600542d38997133e250466d83212826125c4128a690da20ca44bf8b7115550b2622d87ad10161c9c3c386bf03fa042c31a8e59158909ee3c2839f04f5042e393880b0f0a034400a810b04763fd4ae18fbf2b7658241838b6d074a0f3c2ec8a8904924d044bf85ad05960dc4538987b24ee078c4c682c90a9228c224bc7270f5a533424b8b0d10161e142008560892f533416587270f5a125c55e823b08c61fdc3c481e932d9125e39384970d362b341d98ccd143a24ec4cc87ad10ca3ca421f878903d235fc02a89308d37101c43e820105be28cc5698a68892f1c9c2cd88650cfe3f1c203887d0402561416f8a33167a29a424b8ae68d2f) (ReplayFast.packedGroup 6 0x365c6cd427b9b5e116a130c7270e3e3e5a04bc56f0afe09ec56a80e11f6615bc04b857f15c609ec56a8421018e101c5448b0d0c8a0984698975684c32b8c5868479108a19fc2b780970afe09ec56a8421018e03843d28e97080e2a24298953904c235a421a8d2508ca136c31497fb007e0a3c59c86910d1e191450d8c2710ae463c13f88bc88f315bc571827b15aa101c586864530511086070871f0be109ee2bf8ae30c8a15242ff827b0f4a25e213dcae30c8a2c342ff8a1b184e1a142a4899d0c0e138442b827f0c12047c51089bb143a37342bf87330cea0fac013896708423b04a208af904f611e46c046758bfe28744c68ae30a9259ba2ffcbef15c50116022811d01f115fe04b8ae3161a15bc32285ff0e3a2b54203867515123c1c50a8c27190a22bc39c857f157e0b54a0b8563182a28d239cc4071e0e2a245868a9305aa505c2b18c15145515fe5718645161a025c38e8ad50cea284c4dd8a0b128628444c6856f080e3c1c54485ff0836429c6728f2f0aee15fc413854d06e20d0c83d83408e3b2fbc2ffc6451436309c33a85ff15a919d62b7840704c917fe3228b0d1436309c7cb87c310ae09fc4ce8a1d131a152434286070c12138408f933b1d7a2a7a04bcae3012e17fc2b780e115aa214c02d80cf14e2004416685490c8a28ec9438bf30e722bba2ffc85314de025c5718b0d10a615bc32288453052033c20384b2812f15bc04b840715aa1f3c571871d1619025e3e785ff15c62c342b78a890cea286c40d8f590d0a2b5407080250e4e025a40dc7cf161a15bc33a8a1b22311f3e2ff856f161a2b8ccf987cf01c2101c01287271512025c4228645158a151c6d48fa1146a0b5491b8a1a8f9f2b54cf987b715c62c3432288530f9e223c6c647cf8d0a2594513471d8c8a2ac469c45ffb3aa214c5868ae30c8a223c48c8f15104234e490d8a0b256228ba2f8c40710665c047d944e5876615245f58c27133a4f6c95b857710ae30f4036827f05e24cec16b8ffc881f1e941308405aa724d0c84e4077874e55c458582d50c62152454f86a9043e2bbc20d8dc9161a2214aeb8af904ee29c4659807717e10a765158a2d146a442c51986312bad067e79184f5103d001e5c9881b15122c2c272801101a22c3444582eb080a1ccc94d8ad5153e001c2ee927c800f116c1b582cf075a2acc2f888e70a9201dc495893317e22f844a18bf71b7a0d042bd80f501ee17fc0cf840f10e22264003829d0f9e2cb4401871c880b2c2c577845b1782101455948e7956617c42a48c369037242458540c5863e239c06246c98ba2034458694a10b8219fc04e8e2910e11396585888b0bce473c3db86c9326629c40688b0d10361392364cb0b1116179c42591cf0f6e1b241974a6f911e4252535c10906c118e63fb8cdd018d107620e86391b391b9e4d68e5116590af67588e271bbe1eac37340b7857a156c72085c102d602da0d7c1af204925fe4bf8b94941f13443ef49d3965a02746ad889a8c431f74156c2ad0c4102de05b983d0c4520462ad85cb01a20054b168a0f1022204c01f8fbf13a655ec9ab8a8b27ea4e9c4d58f891c8e5392507d62d01a200545188a0f0ab6172c27c84f3151616543ed8f890e5a5b7a507d37b141d299e21f8c8892e725cc162872d0e5e02124b9c9732c22274c21d497381a20054507935709e61f6cc1188111f7e00fc0598b9888c3003423096008acb1c8c2b28e4685c30b849df48a180e22d22383c8a10e0d21164b98ae286770b7c3d287ad080e21f42ae808903760cec42285948833106445d4a61a9a611a429187da88bf117c772458580364dd2134c26900d220ac2c2875510c606dc1b48a5fa81220da20fc82505a20b4c3a18007083d295633981f114a719c4769865f2a9654ec0f34a4d8ce23b4c32f82550335291e41585928557006c1938ead0555290e461892887b30e0417d91dd00d21d0c20683d8947f63243684a31a6ae3adc57d9611164e3b224efd35713be3ada507c55b0b964d5c761867a941353a443549918f62316c19481db2c8a60246458a0881bf264419481db331a282406f801e9413076c3d98329045a42224fbc8c7123910a621495c28ecb1d94a66490f904e2e94662890e93631c7c4d8874e93eb1bb445d41558b9605524f1c09d168619fcce049df95ee2bea28ac52129e512be21884ab095e14549d28b1a93a72ad457d49cb89f246d41dd490b85be097c36845678bca0cac2b340dd80b2242c44080dd0039254e0689129110a254ca3591f086431ed4190916c938f040c2cb437386e6040a4dac6c1306117d60f985f49367156c89e49ab805a341a4cfc7211881265e19395f48ffb5b7c2c9456781221ff4acf8102812b159c2ad85cb012925fe01e8039249125f602c8975865e308a4b9c0eb158925be67f8ace92db2f8cc7d4821904229924b0ca33157a029c5c149538d8e00fcba5887e822b29c41d3811484d316642ca8ed304d2040a06ec0dd1101254604883272a4e642a4a6c72921c9140e4178502927f19a4431479594ae1e5457c493188c6401a382c091064e076c38249238952040a3a9cc7b1b6629dc31a801514cd18762df95a9213511d651d8ac508ea2b522faca99220507660ec8be4844f10c427b822717c912a60fe90de8813076c9b083291c7e162c38240e7b26a039a1f4c75522ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c3468b5a90f748f49d1487184ae3b42061c1730146030a3a0d1e100f21d0485848338fce22ea40fd36908661d540ea830d138d206e2e38f9490331fbc88245ff83b253aa1f9c10307e617fa0ecc7b503b1204e08183f30be11ff640c808481fb0e0407e82cd2e19154e2a989a0813f4094932809f16611f3e166923c8ee31fbc44d44879c4e2f1c24390448ec7040c61985f08ea31c2c4f3876a8557178c15589508e73076c2108c428e4b028c463471d87622cb238bd0fd112519e619387b50cf11c5607f88fe8dbb02ac18f81591b591b562bd91e100f51b4e41c89f9189a1e0445e46cd85ca143235bcbbb08ba570c2e246b3859a301a30bca11141624ec5f0886d0c2d0de633f8fc72a520de233ac7250ea117fe081858f0b2610b4be445f182061ff22bfc0631caa5334bbe83672412632a0a3c65f0afe53340a345e7a68606fa257c3d312a512ae611855b0b96325454544a1803a1ec44e085e1086212bc255832f0ab6115425096068b6f214c00388810bc210c437887830b1d15fe32f8e548a17045c2c9858f010a023c21987251cf112d625a860689cb07dc1d7831c891f281445789f9167e0ec402983de887b1e640f998d7106d10860579602882f14bc36a88b707bd0f8616689fb18da0bd450288af13f22cfc9578d511d4622fc021915a86632f3c3698ccc8573204c7df4227844e077c5f242b5aa96218c3c98cb4846f280c4dd89f917c21d8a112c03f0d9616fc7a191cd0b26165474f94a4842b1edc36e414b886610ac218855b002a1c844188a610295081612f8ef51b76066a06acaf901a22c3406f85dd01aa034458685dd0ab60b341d98131042218bc50640d581aa195409840d5961a0ecc5628ad50a9e03520d5c5dd0caa66cc2ae8331022e544cbbe41318766388c06a80690a8a164a097c9ad2376231a06fc0971565033e99e8236812f004406f80970e4e04c47cb40978ade038456a863b026206ac04b80d1040a4aec7cb80cf06d20ca413286b7025d0816098856f01c20ad456a40cf812e03445868131019e214c2b780e115aa15240d5863b01be1c245b88a1b105a4aec7cb83690e5e1cb418880692f425f4c551898911fe0b545448c55074a4b8456285d1040904c606f871f0429037e0d5856f012e037c09885d1044a2b54070936112363e5a112c0df044a0ad6508898d15de033c2a4863b16c62a7a112c63b035604c400880df25763e5c13283691c8e1adcab795c282bb010c18f4131812e034406f856f161a00445778a3b2a3204bc5628407014e2a24098902505aa1c3449c893b02ba2c0206fc1ab019e025c0688b0d0ade037c10a91310f4a54e46b4843f14765464112812f2d222b1420384211aaa2a24580899905aa0dc46b8422583561e94a9c822511d508560d580cf01be5354008809701a22c3406781ab0ade037c0708ad5025e18ec2a4873314ae28ec54f8af903e6004c35984e51272274464c84172fe9081641585c10b7e1ab49d341ab90a615bc04b80d107c106a634a8be112b23134373860911e603e2067c853012e179c068856f019e0f82085c205040e0ad4c6440cf98b6033a04bc85315c6191404b801515aa152408581ab05722be40088a3b042a175462d82e302fe06a4577870b1f2e1adc1b4885719e237ec50883b1075e1a0c28541a9802228ec2ea817f15f2316c52b81f3003a005456a85490f6215fc0d480c7160210fc389877113a2275c5f589bb0aee10f437042158022025c00a885305c6004451d810b057206ac2478d8f14ae2a7c0098af903e653545718097002a2b542a48645066e05fc35986cd00da15fc0638b01042a5a5c4d289b913a216dc5f589ed0a5e1fb42bb82d705e115fe6c78416891f2a7c571801102162be415c81ab012e005456a85490c8a2bbc47294892bae1c2c20d898d05960b547cb89c914222a240db92bb06d259a435b44178e42445412f8b9d3401001600284b924cd0b1e2588e98857f1ec447142b9812e0054571801108e906ae5388011057e0ae40d58097002a2b542a48ae30c8a0b349538a11131a24bc4ad82c723e615dccd68b57289e1c543d98a2b082e4a5451242bf8356025c00a8ad50a922b8c32282be858f0b3404b801515aa1524571898d125e256c8f9944f0e2606dc65a8a38857f1ec41668d390702123a15cc10b15c60b3493f8011146d06ae0858af915c6025c00a8ad5021606ac2cd8a7105721c2c1668097002a2b542a48ae30c8a4a1c22d42b98a921914575978d2eea192493f8a1114162854038893b12b6256445787150e2e226444e88e111ea0ae430482bf00a60ec4ae742bf815a623c02242b991c21a0c3438b2d015a471a0d5c011035509864b78abe835715bc42288531b49042e008810b012e005423a8ae28217025c0d5810b04c106ae0d5826185723e5a0d5c5ff012e004400e85f104c2005456a8ae3101606ac42087a50afe323447241ab812e202c008801d0be209840d5823b0f0a5aec15f96088573214c04b80110ade005456a8a3b05c60ae41638a708bff214c04b8011002a40ec17141ab812e0044130884d065e08942ff880b0fba2d6c3c381ab2b8517fe0088261109a0cbc1128f9710f620c22f8c7ab0baa11740d442bf8e4e0afc3c395eb2842591c0d595468aff191495d82652eea0da416f89048a631e947cb4479a0d2) (ReplayFast.packedGroup 6 0x6324368872706aa3e1c26e819b04ae0c6c1f989df08d6040c2c997d32f8e32f42c7938509ea0abc3ec822504ba2f0436b86c5031e149c0b7803e8637046cc648f8706aa1374157836103361b443939733020632f412e85cb0bba178400f831b00aa1b5c3d093231e22210c11a92708637046cc648f87055e040c1ab831b2e890d5e2ee85cb108a046cc64819b044a2b547c3835509ba095c04e80bb02d6220c5868947194e2af44dc8ccc86ab046c157836106d263240818f870336089456a825d04ae18bc0a08ed329d600bc5858355007e0d5cba2834d013a52a43b3884511062c344c4885686b3153c8fa85a486af066c08d98c904ae3b4c15781031f0e0c6a1aac11b3192066c12b8ed3055e0d840a0802f02063e1c01d8355063761b418d435582060f44ba242af833663240818cbd1f0e089412b800f00ae0d540179315069a0abc19cced329d612ca157d8c90da2040c7c380570336095c007802f069a32f41aa9315044a291c43185dd0965089612e825700c65614a94803f0a3a4824b15835d2795066e08d98c9033606cc41699cd299906ce7c3977d06cd066e08d98c9033606cc10acf8700ae0d9a0d9c2150336046cc648103105a0b7ca6687e307f6163c2f2940d227206ca10ac19b02360894c648f1f0fba4da4aa5882d0e5a015c18d419b842a066c112c4f30fbd066e08d82152656066a10ad8c90206164c2cb85e10e8a59020cdc7dd023600bcb2698c9020620b439387211e7e08540a3c6c70cf5046e08d835906b605947c3814702065df402b86d1197a0a6410a819b14da19c4b2b8a0e8337046c1ad814702060d647c380570da232f40b28299042a003cbbe819b2cae034419c867a842b291c2cb85e12c81066e08d835b06b23e1c0a381032efa015c0b282990fbe134499284f30b2d051e08d83591f0e0d6c8a5872f0aba16d4381411b874a051c10a811b22961cbc12f855b042e066c74c98c92d62422c27795c5007e057c157895e842f097c224411b842a051c08182251f0e1cb41ab811b0b960f3c14c87e307f6100426593571d861654abd85c10a6e4ffc36586e53105046e10a8147074a046c5e0895e823708947c383570e5a1f8458582251f0e0d5c3968103042a051c56a83a507f6132c9ff8b0d023621842ca862f00d212c456a864914ca085c34a917d25c1046e5868b0b066e17742f2884510da185c50e8a21127626ec4b087dd0c6a20843fb8b850dd6046a112c103042a051c56a83a5299a1214bc587090c261f641b283c70dde2c2c1128dbb01a2134428e87530c5e18d426e83ca8ddf0da4081978b0e122f043d08a6d2a96216458684f109ba5adc2cb83cb143a01a465f8820878f5334081978b0c261f641b283c70f42552c42c84f126ad0f1e2e594cd02065e2c30987d906ca08540a382251b760f1c7df94d30b79184e30981032f161c9c3848485042a051c56a83a50dde03441e483c7007e29b4585877510ee1d4c317863509ba0f2c4da8a308ea72c2c0688709121601a4be980850c922e641e58a65073e085c3a98a269217034425989b505891dd60a386ef14da034430982150cda12ca377c613044a63c47698e9310c50896b2b81032f161c9c38494cd042a051c1d28b0b0d8e1bbc3ba85cb079e08923bacad5161a21141e586170c6a34e441046efa99a040c04284dd2e8a26ac0b483a316b91b1e06a8b0a8c27040cbc5872705320f2474d43d182060d3405d85e51ff613721a6c5cb1bed08560a38ad500aa2c2c1d2821510561514081855b12163ffc9b486ef0fee571414c815f07922c344358a1b133a112474c84b109de0abc422806f0c0d0abe2ee86fe842b0b7c7c3914b1c8e393cc36974502d2085414c87df04ae0d3498a429988764a8a10ac7d921224da427984f10b2d051e00a806307a2051c157909126d2131ca7341478aba452c0a38b0b00c600541d2965707a24a8c14c8d330c56133cbc584dd0e4e085406ac0d514e108562ae914b028e018c00a86c713be172c10a4299802a2c342ae914b028e2c2c31786552a52634cbc590ed0e4e0da442b8fc31416184c5f0886d108a172c5cc85bd326a4fd410ac215065e0a621d1c1410745137608185e50ee9046e342854f265228844c386070c1226ec72d86db0db2046c39d84dd21c5271e39786cc8f2b1e5457749b9943a28844cc89bb25be2e124c4ca11142626644dd92e9170901960328ab2925b163c496859692f3213c3cd496f8fce22fa483ced307e51ff63fe890692cf44ec36d88bb025623ce1bf82f491bf4cd40f493168aa747fc169855282bb3a2c89d88ba8253237c46a804700f604a4a8e4047808e057246fc8df118e459c15083228a9b371c747854d1fd10f6e62c87792675013e1d6933f07b623cc44d826d222d000662c82d5009e00047f44331875a0cc24b2c84f0e923a02370c17f1b6e1b8433f8bda8ae320ac37884330ae1184616a83a713f627e45028945167e22bc9d4834106860f7c1ee826d0096184246cc82d23024d0a36ac8bf241e236436a4959813a4ea24a9c0912dad254643183691351250e4318f1f04ae3b4a38dc9f9167e27ec1668d5113420274658451b8e5e1cb43ec851d0a361c6c84849338e5a1f6a480cd6d120124168b08dc091d719cc52948e38fe21daa445cef501c6059c09980089103149474d86ca8d1b)) (q (ReplayFast.packedGroup 6 0x6ec39480bb1631053e2fd802b00aa03945858065017a003c23a81551f2d0396032802b017a007402a8b0b05be0054571814f01ca11d20a7c055001e2c2c0158bb71f2d04de5128e2d1495039604a94450376051a032c02b001e019402a84092c59019601581370ab60194585800f01ca3e5a0a3c5cb0ab60d342ca843707f20eea09bc0651616003c09b8f968277003c7cb413780561eb45db892301cb33dc0154065805608043d6800f178201640638065110a2c346728a1d1276258441082cd247207a404d871f176e39b486a861481372214586800f018e00646728a1d1276258441082cd13322b541308ac50a9e38b44ad870d147101963d0802b9566025c58580070056221449a802b1566025c58588850932001c6ed805510ba0e540089205065e3e8c04d884910961eac072402b961a2acc04b8b0b00aa001c00780c7076600ac435400f80ca003c003412194c63f3c13a80471d4601f408dd4e10159014e02983b119e1003e04b800f15650196032800f01f3037c58540658236003c0328121161a015407c4121910a19b4b2a82b910fd046e33f812102362c32090c00f18c1019602a800f080e0194317885b110a2c341d9895e82134b3422540f9999a00ae203802a80cb003c203806501f2221457c90030ac103e60848121001e101c3ad8ad5066e2c34025c2cd199a02d482b8dd5143a286c0ce892f133a1824303804b029e0fd444e88f5008a23cc07c410980aa29c2032c121001e101c02a8a71059a0194442885d06d20422090c00f080e19fc7e3811b9d422214b2a887e80cb1d6456a8b0d00ca3fccc094109908a0044c3840659f8e1d6c5868011199a28744c6893b1332113c56292390b4a43445bc402b943a2634032400f8236066c3fb800f0a8a157456a810301c603c4084802b14da2c348b081368057046c00781030aba0814084802b108a003c2ae8ad50236040c07180f1111615140cd87f7024221fc586813790d2286c4ce82c70c1d048608d800f02063bd41c68109005621142ae8ad501c604cc004803b01e2085c2af882f0a8a20ac74c881f0962183c4d2899d133226dc09085e10bca1604421883f08ce0a1c18993fd0f120e8465c8b848243046c007810301c603c42ae8ad50a8a042401588451d3212c430789a513323bd4099800900764c9441582170072066c2cc830901220c3442686cd0ef6081c62d87468213046c007810301c6157477a81330012056c10b888b0bba2f0437f820526d213bc74c400f8056066c3fb811b229604dc09094cd2f16003c02b977d02121c9c3ea843b06be04ec0a38bc129d6593436341478c5e0da45868fc7028e19c44e18b0a828f552c33d413b8336452c09b8121021210ec586978b00ae00ac26e8a470bba1fca090c13702363e1c396835d0fc20fec090932b226d048609b8f8706ba1cb43f083fb098a12c48a5814705be03c4090892d15aa00ac0cd87f70c5e19ec5368b0d1f8e182c9ae8868824304dc7c3835d0e5a1f841fd85dd0b2a01a409041378236066c1ab8f87229604dc11281b30b2a165c09d85dd0bca05c209dc13b0f4106ce21381b3005d05c62f0814715aa00ac422872d00c23e1c16f819b0fee046c31785870cf626ac5a984c530461d9421f852308da202c586821502e221a450e8a21133226ec79486db1579089608d819b06ae04dc7c382df002250320a3c225169504ee42c8ef91da504867c382df0056066c3fb80d11782048458688c915aa034458686951862001c16f82ae826f046c0cd83571f0e0b7c396914b00561fdc09d8069027a04fc047813706c615fc431806104ba1f5c58581470b1612cc0688b0d045600fc0b7867f10d2287449782afa3ca29c2115c5250a321bfa10ac8450fee2c34362816f007e203443488b9158a207454f41478236066c1ab8f8700561d9476185230bba1784236803f10160d5209dc11b03360d5c09d83fb0fae4cac2cb413b8236066c1ab8f8705be1cb48a5802b0fc208940a385dd0bca04ec5368f5c827700ac08d819b06ae1cb40a385e500c217748a587e1044a2b547c3835130460b7c3fb8b0d0d8a3f1c09d886302862c2c0b88869143a0c6c510413b8b0e04ec3b2816f1721051e8a5811b03360d5c39687e1044a00a47c382df00560ce42c9402b8336046c2ad914b028e00ac00783568057156c2e58ec3005200ac396842308560fec1fc83bb304617042de822b011e56841dc80b30a4a1b2a0a3c55b2296066c08d8147005e0d3410a82af06af53346f4978a855f156c8a58147005e0d3410a819b1f0e1cb421384c505be4d5c3b2845f3046539ca0694eb08c600fc0598b990572220210ac0571f0e1cb4262968a828f156c8a585cb0236095c0a3858f1d6e08540d9c82d299a0fecb9b41478236156c2e581630726095c016814723c620b4a66973716961f2c200867b0b8216f44ae814d0dca212a0a3c11b0ab6172c0b18393071a095c016914b06a63e1c0d99799028d058e12b835f06c620b4a669737169610040b1419bb192040c0cd8257055e20b4a6683570b961f6c59384c51d8600ba1abc19b055e0d44a6682df105a046cc64822504ae040c3ed8b27098a00bc76185dd128612ca1aac6c502dd0c6e49d89bb18ee2582157c11b3192066c12b81031f0e1b4465e82af06c20d5418d85f10b1e0fcc9c28dbb0236) (q (ReplayFast.packedGroup 6 0x2c4114845d03f21fdc36440b1800e003cc1a885301a22c345448a65145e23241079897018231d204ac5dd2c8a66341148ac4806b01242ee800f006a5914cc6886f001e2a240688b0d0bba012401a93612c8a2b541d69037199100d602480d1161a001c0078a89006a03541008f07292e025410085dd0aba234432a80252272476c0dc810e806b01240688b0d000e003c54494331e0e525c01a809595aa4b8450e8a1b1276083c5b28a26806b177400788d10caa66cc01a84813111012604a800f1512034458683ad0092295c22d8a9f0026116c0688b0d0bba003c54482d50ec2029c46880690189025605e80b1001e2a240688b0d075a012401082d514ae2b1407280c71ba6025489540b1809208a40088126809302f407e85dd001e2a240688b0d01b627cc42683ad026221ac8cb886d0fee19fc02480b10ab652845cc968308aa188c9ab872f211e53aa098c0db13e6003c81440db801e2a2405e82d501a23c1c9af832b01fa17740038b0d08b6295c5778371024e156c15e81e504222be41ef93b3184e036c0b98265100613b43bf4127801e2a24003837101a22c347838ac51ce624e449d8c27128a255450e826513d60f7c76b92e109da049c02740d581aa001a07ec5dd000e1bd45db80d481cb156c0688b0d0ba2003c544822900221c8405e8f911f2a00b437b8c411cea1e9457d82d513be278c4208528817b003c54480d10911012e0258ac500ab034400a800f0ab6172c02a8059017a277c4d580e5028e04fc2c6867b151613cc7c4986d0e5a5392072c5cb0f66052c25540bd80b250cc4b9404b809602f456240dd8b96308482d9229065203743d989cb151502f605e805914ad03762e5855b0b264d5c3e289de817b034400a8ad515c62c2c31a8a57001e2a241d38b0b0b9658b46c79433151629c4c258afa8137003c44284ae8097082c0258ac500ab003c2ad85cb00aa1c840a594451d8616543aa81a70bf2596c22940558b96156c3de85b9184625cc0a3832f327a61b2025c20b29aa031c0f9800f151256545b98b008057069419f400f81361ccc007802515aa00ac6b0804b2c5a242402a8a71059a2b1442280bd08b5036e06882311619026e0258ac501362c3400a8ad501a2036c5368b0b15c618d472c845a81b7026c5868ab3012e2c2c02a804b002a0344007802b22520e944af409b8096003c04d800707662c2c02a801912bd026e1d980db143a286c511892f1276266461388af01ca026c53882cd1a720e0494f9335289e4abc07e862f172e07d489381c90262240487b409b8766036c50e893b133203940078f970056159c04d96450941026e1d980db143a24ec4cc80e5001e3e5c2b38dcd0056012c00f88b3018e535406e9183108a026a072c00f1f2e025c1d98865009600ac2038aaf0eb612b48938a632e2e003c01596a7080e012cca08b8681bb06ac2ee8dcd12760ecc025802b001e159ccc686f511720cf426940db8056003c8cb409b933224ec1d983a118de209c5128b61146d012e072804b001e026c06d8b0b15c60064015879501ba16a458640dd8136036c585805501ba221409dc5eb18410396007804b1f2e001a06ec09b009600ac00780dd01a2001c5868aef012e5f8206ec09b009600ac0088ab3012e2c2c02a832f15c60884442840715aa1524015804b00aa003cb2c8b0d14e21a1482b409b8136016458580db809604ea04dcab300562be404b8b0b000e336402a84070056003c0259659013621944428ea92452217c1b48a7115aa15241668b1d0539026e04b8b0b001e01542038ad50a9200ac5869659076629c4cf3919680c7037c003404b8136018c025840715aa00ac00780c729aa03e402a8a7115f20b345598b0114ae152460c409b80960192031c04b00c6019610f80f880c73dbc008804b065e015407c404b8022172c025855b0856165476187231c8e5032025c55b2a26012ca6685cb0ab6003c03197d30b2601940148141114d01962ad80632fa60d340178f990ab6018cbe9834d005e01942e58595326a533404d974912e9026e2e5802b00b22c2c06a8d1480cb018cc9a855b2fa6129400f85cb0b2616541a6804b299a00ac00780db05f216ac10d86d128366724154874904720cba031c04b299a172c2ad802b001e2e642e097450a425b7cbe3808508d22f0c4e084310f620374aea806305d207642504063a1e626ac113867a8097172c2ad802b0096015cc2684a51219012e2ad951280570194025871f00561e945db8fb30856180c38f897e8097026c031800f066e3e5c58580070032218c42e8a7115aa18bc4428ae3161a1a140728ac50a9e012a072c02b001e3e5c585809b10c619c4339885d000e018c032855b0b96458c0728595029e1eac42089cb0042487a0a7c5cb0ab616544be8541058a10dc1fc8d6481cb00ac2ad91630b96026c4318671001e0064031858d029e533452a80e512f9053e2ad872908c63e9472040e5848e186a04dc00f01ca3e5c585802b2a9619c442d8885161a031c00c8ad5000e018c571868510d228744978a7106d24fb4008809a81cb018c032802b0e3e2edc3d28fb30e9e10cc21581830516077caa589b107463ada05ec0a706b102ee166896a80c700ac00780551616018c4ab8f9680c70154032802b017a0b7c072888f15c6053c56a855d00c60cec43e916320b6) (ReplayFast.packedGroup 6 0x12c3d285b901f1012e008804b31d2221407c404b802a00440098007001e1f44b16402580260044007800733c22a22010c00f000e004c00880212202435a010c011002a008488080e48043005402a801180a6166c00380110eb2012c0108059111e0372010c00f15120044029859b0eb2012c012401195f200442ad85cb00a6004c0038bc50f4a1c7c78285bb08c6016c56a8067161601644be874d0a1600842c68ed30ce6340c02e4067801e2a24058834f08b5016e0298007002a0bf444740118022004c538401180a602c40078a890022116c0a3817f0a0d014e009805300b604ec0338015110a00440754077812a2c2a02dc067002a037c02d4053801e2a24033801515aa21942cd8013292e02c47548b0b012e60d431a8bd514222854497893b115e01dc1d38a6305ea014c09040778162003c03388651d52004c5859835002a2b545ea8a15115e284449d892f0f6e1754a4b8a890ab6509ca458ba905ea06dc1d39335311e3edc03481e9013a0aec2ca8d291769019e0098007001e2a248bc8067000e1edc1374067801e001c0098a8922f2071c00780070026435a02dcb0b00ab004c04a4035801e2a24012c00722f2004e008801300aa016c19480770112019c012805910210096559805b006a02240098055004a19fc194807700ce025c58588851d42546c42e9763056e3682012c05b0026015419480770112019c01a962d110a3fdc058803500aa02240128ab315aa09ec65288e480cf02f4033408980b6015400f8dd680ef00d400980771616026c09340778026016c02a801f116600d47cb405b80aa00d400994d515f2003c54482d5018e0e9c52b81f316ea2c0202ac05b1322015202dc01d00aa00d400980770b6e016c4428919013501de07e8007088e016a02ac05500262be202ac03500ee2b5402a80971616031c2a480132cb2003c54482d512b628740448f15110a601a044c07715aa01542a48035002659640078a8905aa20a44a08c9880ef00d401240558bf600d40098007001e015419496451dce28b43ad8fd91315015652b800f15120e9c0078a8905aa00d40098b61127a2754b2c80c70f2a376201ac0351566004c01a80e115aa01dc00880e500aa022478a80e115aa15240078131151102262a480b1001e2a244428b0d0d0a50747f8407780ee004400f8035002603840728007024622cc46988851f8e034203bc0070026004401a80e1001e2a2456a82d5026e01dc044413795aa0a7451b4077801e2a242a480b1000e01dc098caf9283a61e452b4089806a2aca033c0b101c2122a02ac00f057d00d6009805500225914044806700220154b2280890026001c0079577110a2c3478380352d6d019e058800f1616019c00a8ad50c6a2144058800f151224ec4cc88dd30c204da044c055088a004402a85e1011203569a18eed08aa05b45da408980aa17842ad8f89102600440038f8730da1654098814b1356005404480d48297003ca8193148263003c54482d500aa591400980b12aee197c4428ad5161a2be42fa8a5680ab00440098055026201642ad81231f121ef40a38c23327a5b7a098c0552aee22140088127801e2a2458680071e0e06b4b5b4067800e2114068405580aa0044003800f22ed015602a800f0022004c0038c2120b60ca43de806701d501560038055111d0346586800f1e0e034201acdd100690346969803480ab00440098007001e01548bb40b7860a15f200cc18d0875004e058800f016e034400c87f7018e1c9c0a587ad00261e941958de7110a049c7838b0d15aa1a146668a1b128a1f740078a8905aa0904156941f0682572c1b48270802702dc068801902961eb43fb80c70e4e3fd409181310025052e3fb80c70e4e3fd431c823b0f0e4d0c20982488033034405b8019043e103a00cc0d1016e004400c81318ab6172c2d997df028e26fc23196de803302dc00880d10b66007c22d80b1000e003c5448ab300260ca413b87ad110a3c1c58682d500ee374c56a81e900321afcad84013816e2bbc06880110b662a7c559841b0162345c52b812715aa18c400988e4824f246c00c401388b6004c058800f1512263c4c98beb12e223bc45789b720fe05d41d4827b0a5a2cb41d3841681a3034456240b781a22b1409387a50f5a003c5858007016e2c34098814b04ca18bc0a7891b2c79053e04493568297003c5448a0b17c22ce448d80c682632c3400780b115aa18d43429828816f00445858127016e2104c748530816f005409387ad01ca156c2e587a5016d049e5a380d501fb0054075c007001e0b8a072cb0b012e001c0078a89074e078a06acb0b012e02c4003800f15122c34447884720b6252485d8a2c81a3166c06a800701ca1d6c0688ad481cb004406a8015161a001c05880eb0b3667fa06dc0b1001e2a240d780a708b5035606a8015161a003c25180b101d6166c54481ad1999035656a854f0b36001c068c00f0d522a22062d3a9151103060dd8830817b001c02c85cb2cfd02c60038ae2812b2214003800f2085018e0078a8906d60b3c4734049812e001c0078a8915562924070847f30dd001e0038062806b003c54482d5265e409449397ee800f012401a8095000e003c54480d1161a177405e94971e0e5504a1980b10422083c53840bd809200d404a85dd001e034406a82010f5a3c1ca4b88472a82)))) (q (q (ReplayFast.packedGroup 6 0x1a41b4954b14e2012c54482cf132a02240038e272bce205c7ab44a18ab63efc43b88731e9e3d5c229c4531b09127e0178ed30ff2164a24ccc17084d125e211894c884f0adc21342fd89e60bf2245cdbf0b790db6416872f0e5a0db2244c2310fc10f0e123893283ef0f0c40281f7141112063958e5286cb125c0ec41ab905a1cb4162836482cf118411894e505c60b240b381aa88ff1c7c71b447984ba273a23ac1cf03fa271a236d8231d3200fc115829505910e8e130935b1d320e8a230c727101a1182235c7db08cb08c4017425b97c2049476b8b2c838f1ab423281c70b7a07f4ae141ab807e096c0d5446184c21f6a225c02f020e0b1a1d1c27904560de6130828705910c867ca808f0f99088e11882c881db03b47c18700803b17248b495f108ba389c00e84a709ee145c29f41d9976e0c847f28223074607647a3804b161a558441c41d98bfe2edc19082230746012c218883903b22c344fc8be106f25a021d1c5690642112c1d1845f8a9e2b12225cbb715f10e8e0258a71059a40845804321864219d40d387b516361c8c4278057105a01a42189169009607643ab83a3036e29c44539497180510d613b844a881718bc929827687fb0b1416343599ca20dba184c00d0e52118cae1840a84f309c413c802e82b709dc64e4135910e21748aa828b005a0d6438f844702b60ff421a4035abe210ac9a1855b0b9a57c49bb84f906125d4c09a81d50069116e188831503b603e21fec3fd1d650d8e3d085690ce606743388859020621e401e87d308564ffc17c89bd06c6387408981671105113e27982f8889708ac164444990b62174154954a888f1c7c3d48f48888b156c80d442981c21e82213c8650241105e070957688270b14ba2440f86220c3cbd0802a88131c7c3d385ac880f08a492c43fb80120d9a1fac7d32dbd0fce435880107e500ae84894a500550fce7988c5916590fa6798876e87a30b24bda82e2879f41d47579887058d0f2e62983ba878f1cac39480848777369c06743a98bc631921d0c72b2f150dd64ce8945228e03cc52c407f94762114571804b107622a44fc8a030c62331447689bb00fd0d7651d817f15c50d6e52b87a3153d06d6aba81b480ff2c045628ae315de211451d854f25f21fa43f3817f02f6228c36f8ecf11b64e4c23b807e804b06b401243598f4e1c7c3234357855a4c5a1aac6af03922db4684803e86a3202c44396b2869f067c2e4954b1c820ae44a1434d936a067c9ff954b12850cfe38992cd2c310cf638987fb17a50ceeae1842927fe3bd219cc5c70b7a121408b840126b653aa19ac74d0eaa1ed44de432f81522262195c549241a4aea194c79d0eed0c6e0c382790dfd014e411805284431a0411043138ab626fa168c2d11cd50c36412890e81ab172406a420f8f06083a01ec8150079072635681c8861317ec33d400b8bf6002a004c5fb0011044e2fd8112860b17ec2b642fd8bf6135a17cc5fb09a90ba62fd84d085cb17ec26c42e38c562b52164c62515a90b1e3138ad4858b5df456a4105820a2b5215fc65d15a90af63308ad48577199456a410182022b52083c10715a904360868ad4856f197c56a42af89862b52154c66315a90a7635d8ad4852b1aac56a42878d4e2b5213dc6a515a909e632d8ad484ef196456a42718cae2b52137c65515a909862668ad4849312fc56a4247899e2b52118c4c715a908aeac08ad48453158c56a42278aba2b52112c729001a118c6b24053904a014a110c63108f100ce31d8032843b20b410e421f974a656a10dc82504f1085e34b804a81ab0d1c06a421581562dea108c55f0b3900d6ae1803480a3176c028420f8de21e6a01ec03d08c107c608181f0840f00b4a0d40658d820192102c72d08bd08062ad892283f31c841ba41e58e52572a0f1c55b1675077e2e48b2a8393156c4f441c78e4e2dfa0dcc5db1b9d06ce2ef8e20835f157c6ee41ad8e4e4c120d5c7272285069e2ad84a483470c9c39c419f8ce246fa0cec2e511d5066e3958bba8333127c072418d8c522b520c1c70b165105d63168ad482e306645d54035b26a00d2003c007116905b6003891082b7001c1f44155800e3d920a7c0073055052e00382c8828f001c35e413b800e56e209bc007162104c6003926e824f001cb7c4123800e550a090c0072c85045600393aa81fb001c6f740f9800e0cd2075c007111903960038ae481c3001c44840df800e224a06ec0071541036e00385f681a3001c56340cf800e29ca063c007147902f600387be8163001c3dc409b800e2bc204bc0070f81025600387ba8113001c58b4081a3fe2cc41d7832280ab113402a92e680ef155c2a482cd1daa06f42ac8925052a05f40bf896a80cf4ab4548406588b2175c2de4063819e1e1202ed3432889016e7df88771e35008601095f880b30b34594405582922022029c70f0e22099a025c00716110126a668a6a806b0204ba24025800e486438b9608804357c427c8953285e57dc9b49504802b0e4437d401380d2218c2c681a314b50046003888d033d003e16a91f8800f004c008800f1512001c01080151619008600880db1589005600a81148023004c003800f15120044010917880230094008806480430044010875901c2004c0248076804b0044010875901c22b540098a71283a018a010caf90022008401285d9006a) (ReplayFast.packedGroup 6 0x1ac00e8015003e012c03f88631da619c4255814f2686108c077894d0112035404540ef81de15a203fc82f07c2040a035c01d002a007c4318ed30ce20dcc10e807f00d655da03fc01d2742218c1b98671002a15a400f82eb043a022403f421d8ad206ecbef88312dbe0b7c24b80ef85f2147428f9450803b007c025801d0122178c1a3893f12a65064398941f036e218c15b8ed306e607442ca840d084603bc10e9935178e54c41448b0d2a62596460b8c9315d908765868bcf052503be1d28ef31e0d007600f801d0e62218c769837301de17242ca84232686053a077c863003a24fc15b862f009612ac41c8f0713f2280c5f08b3f13760a4c48182351cb2290205bd32910d21a1455e401d816e087443182b70b1a007c398804b161a007404497a51dee0a2200ec5c90ab6117400e81bb0f5e122a05bc093003e08740cf802f0b9219a48b4881308464d0c07782390096007c05b8669161a121c7838089316108e612981e70ad60022077c66922d2067c01785c90ab609ec01481e7059247340778eae846b2af42508b84843b012c41c886313f22f8406282b6842312645864209907a036e4fc8be1018b114c58640b78f06384a058ca1d12760f92014c22707a20f3c2c7401f8096218c76986710de200a41128147003e024410882c3012e20f44fc8b3f016220b416f8063193102c602588630de2051c0148ed3003e20f44fc8b3f012208441b98b5b1932218c769801f28320a0c1b9822500522d6c02586f1028e19a433882c3107a280c4dd89f9167e27ec4ce8091042209ac15b862f002e3cfc2cf8207087600fc1d280f10fbe13f425880b1016e0c740f784e70d022b1205bc8270c1902c655e854f0c19007e05b88630cd2012c3788225028e20f44fc8b3f0ce6063c00f80291da62934abb8373056e12ac0a7882d2686002c06d821d016208d401c8209018a0e7464c40c585021f7400c809d13f22cfc0624235905a34b421d97fd2b3108769a1882d1016118c3ee82510439036e06d80b90b2a006459340b790c61bc4112801f005229342c496df0e5a08d4a2280b706260bfc20084630fb602c43fb9089042d089643180958cd2105a014c8630de219c4769804b005202441088097012a57c49c28437288a089416f829b029b27e459f8c98812b218c37884a7005202447698211012e19c43348543028e0dcc33982b70c5e012c41e89fb13f2267459f8cc515c608e464c97df029a20b404a8d64829b5f7c048920310624e14394814d2e8a0bf60788cad158908e6103964d19864ffc1e4887510ee044c17e8527012b10fc97c8ac4805300a44318669094e1bc476982b70c5e012c255814f26860f9c11c8ae3095a051c04a8a9f147620f450189bb11da27e459f88a902fe38bc343868308f62a241d38af9213e03240238b30895b19c415b84ad08c6161c1894239828e022e41e89f900bb2cfc1f24029894e08e4431858926da012c3788147107a27e459f801f0ce23b4c15b808b00ba02c40148c9880bb06ec256805c8473129c11ac04b10c61bc40a3883d13f22cfc00f83e501171bc41b986731da60adc16f819d0b3e022cb6f8235024602c410482390502424477984af8792044a0a7c31503a2053a256c30905f200ec28e894e89571bc43388ed3033a128a253c04b10c619a415b86f109490a2657482891cd112960a38b0d107a27e45f08c571999053e0a7831489470b7cb8d814f83ae053a250c6810d0a2b2a237c14708d320f44fc8be108a7488456243e59ce62a22149cc1725c22af20f5c29312de15640f587e714860b020b0c09102c1074e8fe83910f0610cc2b881d30b2d0f8618a8311039a03e2187c55b0b8e3e243b142c3abe217348c2843707f260041dc40638ac2202c031424d936a167c9ff8fbf2bce663a11ac2df01824af200ac6f10f061ae41078979002a630c431843303a5058621681608467217c5cd839107a108461cb8996841b05649f041df844e072c89c82e3058e13c4aea41cb844e164c2cb86e909e20b220bdc74d0eaa1e3c0db8a5e80fb011c03e40fd8d0e2cb2059c3af0e39028e50288af04ea0f8204ac095011215a4b168c3b0d722acc53885492ede28ea04ad659011215a4571883d13f628044fc8a0517d6275459f8cc5115e2a7c4728b0115de2be451d8ab32b121f9c19e92fb2a821fa456291a7012a22ec46188c712520ec45d880a3064608341604095907a28044ea91a7067a280c4dd88ed13f227ec31b817b0dc21a1c3b68bdf119607d43e38559119a1c52014c1d7005257dc00f8313012a4e9c2349445001a0bfc844409580761452035c06b0d5e26d40cf853f0b92156c059809501fa077c0e5845304222164251421194e201a404486c3136a17242ad83e5009620f425089fb1506291412c8a8483975b7c8fe8f7e8167067c2e481cb049a47f40eb80d503be11547c28233061d01ae014819f110e26d429f85c90ab6389c2df806b03960aaca79976308dd01ae02585c90ab616fc2de84552fa6067c0358eed23fa0744091406b8b92156c2df85bd08aa5f4c01480690ad229c484d84a10166078c004806b1511072e014855b042209342df909b2fa6006c0f180cd039607ec161823484231154108801b1f0912861678007334909364398fbf0ab60b0c7ab84a1049a114a251c55b033e45b42c988633186)) (q (ReplayFast.packedGroup 6 0x20dc4fd89f9140a25145f088af068663bc1ef80f70c0a4cfc86590148197002c006808f056e032c33f813d292e3c1c08b80cf15120dac6668b97143a031c4978f191365052633f86870b8a10fc3b4814926c9063e4b3872523bd062638689f9059a23fc3f48a05115e2cfc1f1827503d64cd20bbcadd0f3a2a5a0b0c1bd0ab1053e2de85bf08c60e84c9a413d801a10a2090c2312a99045e006808f00160adc6e180ca81b70b344a840cb827a0b1c16485cd227246140aa40c5a27250345eb40c1877631ac495408f801a2c3404782b700962f3c05bc0b70526219c666408f801a0482042c78f1a1a0d6a00ac597230a0b8a006c6691872005400680c1018a19a44d9916908460214047819f005e156c065872f04aa1f843ee8f5f05d209ec71382c71d365af2062c00d0cd203044d9801500d20312060c04b161a0054006800b0cd2030406d8117029e525c78381770bbe19a40058e1b0752163c034808f005e108c431828b010a0da475c89950f1e02242c28006829f032c11381032a821a545e79702822f002c53840c18bbe002c7098bb7086220ac06040db801a177c33480db00ba00a206dc00b14e2005400680db1056151441782270206114c50e8a1b1276317c41b878f0112001c16681fd11ae006c7bb83b300720c7c10c809d288e0ac40d983fa81b70054006866901970ea4aa64015809600342ef8669001600542cd855b1366111404780cb10c6045c766839b050a03540d787210fc23d7c174853d04f61bfcc7382c681ab46149c287e081972c3400685df0cd2036c783800b002a11144d980690ab6035428584330f1e34142ad85df199a465c33f81c90a7a032c2df40d5a92e051c06a40db8cd2003400a84451366156c2ef82e7161a051c41b89f917c2333433f96510ab60f1c2de83f92f1500565868669001a177c06d8015029e3c1c0b08177844e541caa04161801619a44318ecd0e4206bc2ef8e1b093e021412a8e850fb9053e431800b05ce552c11381032a82553c21998c9039e1fdc1ad826914ee1a546fe413d844e461c16441178cd2177caa0914b0ff9036e00685df0cd2005458680db0a160b9c3c784690051036e113805d979e114a00ac147106e27e45f08b0d001a177c3348453044e163c8c28d0f05910036025800d0bb6002c334805d214a45b403480151e0e045c50e80db1619045e49d8c5f106e29c404483771aa1036ea4b8ccd0cfe389c04480d594e25dfc4ca40c58016067c5868a712a9a525c7838a89018a222450e40c5999a25a48cb40c1829609a4538401590c604f41c99435120d00360258669001a005402e855b214a171c2c780c110c61c8408b8433027a00bc14287e11ebe0ba2060c0690016051c3b9405d803e003200ac00d001619a400a801f0ab642942e380690b1e10cc49f8369027a552c84d94971e0e586c73c878f106e26544fc8a7717c2171c2ad9197199a072433f861c803f036c41c4015801a002c3348147002a42940348772802b051c2378a7715ea2c1c565870d059a2c7a006c00b001a20e44fc893f00ba19a4aa581df09fd00361138669214a09ec89c82c68017002c1b4804b23fa19c40e9800d002a1ae41c8982d2bf22b140b08147107a281445783df07ba2b8c0be817715122bbc2b4854f02c2051c41e89f9198a2cfc4fd894509b60b54594801f068102e657483ad1501005600a8416803f09b40294015801647f4338804b001a57e40b0809103a6005400f40b18a5a1a0c36f408b93f627e4502894517c222bc1ee83df01165734520408b90da21ac62c92d5052e1a840bf817d009e28a203fcb0d25c22b12006c00b23fa0e441b4804b001a15a404580b1033e02e42d0807f107102e69198ae28163002c1c8804b06d247f433881d3011602c203fc9f9198a0e9c03f40b1b05a051c41e8a05115e5782045c6b9001b55dc070800d00160e4478391fd07320e5c05c808b033e0144aa08b0d01624b82045c00b001a47f433881d30722012c0a3830f011502e68fe86710722089c11883d1003d0036025800b23fa19c40e9800d017100a611380290b2502e658680b9033e20e44fc8be1018a109a05ccb0d00d71294213400d80160034035409594822a3c6b58aca801b47f43388399072e10b42ed80510a721d8c113800d09f60b9428e803b031206e2035c00b07223c1c8fe867103a6012c0358147107a27e45f09197161901ae005806b0ab6429418180c080d7002c8fe867103a6051c1c88f07009620f44fc8b3f002a089c00f802907a208cc249830303761ba415782c72dbe2e2cb5e81e9007206d200fc671039655da00ac1470411002e025801f002a002c04885e3068e083c18a8953036e08942b493a110c618bc769867106e607442ca8b5b081a108c035806503c60ba4c00406b800e15a441e89fb13f2267459f8cc500d6138cbf792df013a5d140788cac80d7001c00e87092e25006651d88451151002e00a88632aee29343348673031e1bc43388ed3056e007c025806b0946053c416934301aa002c04a80b900321f743ed828308020c5c07c8d470112022a03fca291c5a29f2035c01510c62934769801f00965b7c3968225003a01ac06a944480d701745e5401d85be005c21d94be802b007c025801d002a4e8403580910bc60d1c1559419036e218c1b992b90b2a1034003971280d7) (q (ReplayFast.packedGroup 6 0x22ea035c8632a9610cc06d405f801a2c3407087a115120eb45718bcf0421012607a83aa8053012c024800b005229c42b4800d0ade017c0358add15062bac167836b011220dc4ca89fb13f2281459f88af150631b46a482cf2ff2025e04b92af008e086a04bc36b059e31b44a28ff31342352417a8dbd0682155c30280f30c0206546db889f11b66432035c0490016525c02f800d005229c42b4856f011220dc4fd8a0518da25144578ae300d6025c4d0406b8e161c3c54286a3074e0dac05f827500d501de4fd89f9167e33145628af9305a01da03ecadf0b422af403bc6931fe638c202fcaef016e01dc00580490052596c04d854516b61a3402f85690aaa153c2ab8a710ade2b1403e8bc70ae902de0068ae2813701dc00580490052596ca4b87270eb20034538856f0136156ca22868d0082017c5e38147106e27ec4fc8a05167e22bc05b883713f6525c1ea807c816f31b454086f323aa26841b589ef259a1c3c383409b8016012401494970eb20034538856901361d642b48839140a22bc4fc8cc5167e21145448ac51f960dacb558bad05b63b1c0548108813720e450288af13f22cfc4fd8a81157a44d419286f323aa0dac5d6870f01524b34383407780160034024802900ee2bba021c36b107227ec4fc8a03091e028c6368945119e414459f89bb0a560bd46a88043048901de53885690ade20e403b8ae3012f15542ab807d93f631b450288af151260b465982751d4602ea03bc83913f2016654485011601012602580590092040c0c8882b005215a4005800d2a8220e44fc8b3f198a01dc03e8add15d65e3496f92f909ca085203ec029001a0124415854502060164aa0883913f2331403b80890ad2025c97c85a700fa2b7a04bc00b0092040c02c800d005220acaa0883913f22cfc6628077032229c42b48ae315f24b7c10a82cd09c901de12f945e80b3012c0248103105600a42b4800d2a8220e44fc8cc515c64be421f80590f1e0224592800680b30124005854514e22bbc580870d00b101260258029013601dc0cf85c9136a552c9ff80970f420d348a58873087616f422a8048812f067caa589b50b9215a424f82f9049a533421184550ec901de57780970016003404d802914e215a405b85cd00ee17342cd87a122961ff476986730ce2216412b816301aa4ffc10281f080ef051cb2c8ae3106e281445789fb18da2be458082cd04b21fa482889ed1bda155c03b81bd06fe225c41940b78052002c0068097013629c405b87c3153e051c2b48865106e280c4dd88ed13f22cfc50089d513f631b4571835d14762be416684e5016262f4385923f031e1a1c4e98148816f2a7c005802914e2003405b409795de026c01480c716b6202ca668b6d08c608ec0f2809703fe3efc1dc85cd129d031e005802914e200340a3809b0ad2031c2e6814f0cfe2a7c2e680bf106e27ec63682cd247e28144578a03137615bc5718b0120961c3482882d1134241742ac807706fe25ba063ca9f016f15a40a382cd106e27ec636923f140626ec5718b0106ba28ec3869051016206244d083af076202cc2ab88c7113206f4985958900e6106204dc04b01362b1205ac83913f659647eb409b801a002c41c89f9198a00a42b4809b14e202d45718a03137627ec05c8aef0ad2153c2d189c508e20cdc2b791d5016e022457c870b089a2ca41698fdd112e18cc45d81c5083d02de577843f016e2c043868fd6816f202c39393171a8e188205ac04b15de0034014814715c602d4562883713f233142b4903725f102d600680290016051c04d8ae314e22b1405b8837140626ec4fc8cc5167e27ec63685690a9e4b7c10691d5017202d45ad87272f160b2c1f3923f134202a41d78053113214ac59640b982fa18dc67d40b7906e28144578a03137627e46628b3f13f609d456285690a9e4be48ea843f11be02d62b4854f153e2c048b8904b0fd20b3494b826681370034422407d8e16087a014cb0d027a002c006856f0052089c2ad9161120a033c04d8a8901ca034466683ad06d60b3c1538a1d14364e04497894506ea1c3c035cdbd01ee02ea014c13d001a002c2b780b501ca02dc2cd807d00d602dc2e4800b016a033c09e8a8906d60eb415b859300d200a433f83ca80530adc8b484230b92164c014819f058e03c402b8b152dea41aa05bc00b016a033c09e8a8906d60eb4167800d01ca026c035856f02da03446669033143a286c063892f128a049c05b938106ea03dc38780ba816f178c00580cf15120dac15b859300d20eea05acbcf00160034035813d016a02dc666867f0d0a389cc758add150229a405c8adf0f221c2c41b89fb128a2684065c6051b7902de6e1806b016a0adc2e48593027a002c16396bd0ebe44e205ac00d107227e45f080b70016003441c89fb027a27e45f08945056e02d2060c247092d02d6666867f073e610c16383ad2325023e8ea85528007000c1f8901280d72c34006806b01ca023c2ad80d10016033c06e8103032245841138137190a3c4c66482cd015228745108a23088224bc4dd88af113a4abc8258275117d01ae006806a811f2c3409e808f0196045c2b7800b0b360034072807d8d0a2a241d680cf06d6333406082a7143a286c51180b512760dd4457804300fa3f3408d4117819604f4005800d1b821a14c758add150229a405c817706d6) (ReplayFast.packedGroup 6 0x2f84062872110d61fdc3ed80c72e0241f2064c721074609dc054846d0462552a063c721297e1f6c768970110c632748408369287a29c2062cab3107227e45f087c310a601ac435859b15de051c54f8839140a22bc4fc8b3f17c228044b887c30d9e214c04b80b7231a02c205bc9ad009309dc0908048812f2bbc54f82971e6649444128827012e38f2058c839140a22bc4fc8be1006e277495687f50b064a12035ca9f15662bbc20d81471072281445789f9198a2cfc5f089fb17d62b14b489293249e4f7c04b88250e1601ac435409795de2a7c5be84ed143d01ae36e8f33100d004e58080130d9e025c03540a984ee218a051cfc914ed025e0258b0d1e0e025c5e88a9f00961fdcbd2871f01461e3c3c381e910722d0484f40a390021ffc2cd804b106a27ec50089f912e22f8459f97a50e3e1fdc544909f05aa0f1467e81e9000210fcaf6848314ad025e025800b15663c1c5868ac52d222f440258801107227ec4fc8b3f00e7096c54482d52a22233c2a8832e80d7051c00986cf0016214c0258b0d153e2a245598f0715de1b8c72e841b13f627e4ac4894517c206dc3f38b390fd21f24400806b00e615241b791e1117501ce2cd867f0d9e09dc1149285058e05140a996bd1b7a0d141a48a7106d20b2c18a406b9566012c22996910262478432940138026012a024c27b04ee010e11482c88053218c768866f0471004e009800b161a2acc0248549005229c441c89f917c22cfc021806306b612f4afe95c3213a53345a78ccd08c602747904063961a2acc5388a9f107227e45f089ad140a22bc4fd8c6d1602160c02fcb0d2a3221ac1669269255e421c45d404395662c04577870d008500a60058ab300921524580896300be20d401489fa80932a7c0058b010b361b3c429827b04ee08a416482c7021a056c5388839140227e44ea8be10092218caa583530492496401f84bd15f2465cb40828f0e2627640ac86a080932a7c559883913f631b45f58b01028e2bbc20d870d0fd215cc3f38d63008664b4329401380962c3441c89f90016004c5808ac515665a4409289f917c23b5c5388b3f13f62d3c16687cf119e02a42a88b2e8027012c009805f009100a65f5802880bf0d6c11684bc809320d400989fb17d6002c5598029993a3b4420581dd1241004e367800b10a6012c009804b028e20d44fd8a71161a27e45f08c6d17d62bbc0148ab30a92010c41290a3083a1a5409286e7247e421c44d4043828e2ca454f8b7d05de0ca2014ca710a96051c41a89fb18da2a7c5598b7d083609f456281310a8e13b43a086528027051c005883513f627e45f58be1193a3b4413b8ab3081601a4b2683a500fd003611583fc8017012c0058a710052004c0068431176e010c3909081029606dc41b89fb18da352454440438052017c0068013001629c42b481d9176e2c045448af914ae0b3c1b585af0f3226544fd806913da069c22f40198e42202c3ee856100c646c43d48356801b02dc014800d0e42017c009800b14e215a42b78a89059e0dac41c89fb13f228146368945167e22bc17a82f3036e42043e9843300322be4c168096803315a440585610fba0ba4120851d060e0d02006c00b00be29c40068013003201242b4856f292e010a024ca710ad263ac5408a9715be0664570836b106e1c4c4fd8a0113f228144d08c6d128a3fcc4ea8b3f115e155c6a48049067a0cfc596889903261bca00cc0130016017c538856f016e01ac2ad9497003101ae014871f00be20c416580b70026002c53885690ade010e5448b01153e60b41b58043107227ec50180a3128a26ec065904a803315a4c168a8916022b142a780428027002c02f8a71001a00a40358431002601cc840843b036e0064417801706d21aca00ccbb70e4210c40a59081036e29c441b87a100e621d457189fb18da07040648cbd2f1618bc165840105ee0d3c0348df90bc60062009c02900d62edc218800b14e2004c41581032a9e052c0674013816e00a402f806b176e11c43d0800b0ad202c43178ed30ce619c442c826b00262be45628839140626ec4fc8cc513f62674340854f01721a4c36c8b01096a4e4a009ca71034e17244da824d27fe0b2c00980c4816300a4218800b01b629c2035c0290f42002c02f8a710ad202dc0358073101621d406385450206550412f80e901c620e434084b101e245144fd40738e426324a5f81031da60322035c029016201ac41581032a9e06740e78863017a552c219874c80d72a7c058806b0f2e2be2035c0290016017c53880b1016e20e403589f9198a03445628af91da609ac3d08859033a18bc5388839140a22bc50189bb11da27e459f8a0113aa27ec2b48b0101ba10ac2c394cd288a586cc9a8a3b00e636da06ec83914022754580833d140626ec2b480dd20961b6c8d38d5881bb2c045388569107228144578a03137623b44fc8b3f140227544fd82cd00e628ec2e6801321c103462b492fb15f102c602f800b14e200a405881032a9e0214067c19d036e4fe2063ca710192031c05e8cba81931c8443183692a9610cc2cb806902f5031e39085691da619c412b935b336e3d7c21582e8817711fc84140b18e3e29c44188879059610ac4a8847f06c5026e3d484a880e71a1c389817f016231b416684e51fe627b446385570bfa2cc4717876d0a5e11dc0648073135e))))) (q (q (q (ReplayFast.packedGroup 6 0x440c04240a9979e2c344ed80a90016018c5598839140a22bc50189bb13f22cfc50089710fee2bbc02f87270eb21f0c58688532a3203140f482a10f1a00a421f8a9f298a46342978807255a1a449998fe6818b546402f8b0d213e508c0628a708153003c051cb0d108a0392031c00f15c5017e025883913f22f84586965100c6017c00780e1161a2b8c7838a89179e305c42d82a9057600bc2238cc322f1018e005800f00be018a042c85d10b60aa48fe4063961a2acc5718b0115de3c1c54487e70fd220e44fd89f917d625145f08b3907d20fcc3e488bb116e41b41a08345023a3a3a02fc00f01c2002c02f885b0e3e302c224885d2a9613e40689011010a018a02fc00f01c22c340058c0b15662b8c5388aef1072281445789f917c227ec6368b010fce3cc402f4079859e0dac7c98d4880bb152431e99a8803f2f8459f89ad10f5004e0868295058d003e025805d0146414c051805d292e004c007801f00f21c842e7800b0f6a34340548cb5186a1d341b48ecd10b2124c2128e790272031c5598a71179228ea063c01b01cd028e009800f003e017403c80a303f21e3c3da814d106d028e39085cf22421e9c22e818b101a32d42f68049085e0ba48a740798026003c00f807900ba3c1c58697a517a101e62e787a708ba1c7c3c486511f39017600f800f002601e439080f301b6042474d829900ba03242e780a310c63bd4768866f2b86058a051c7212a960e5421786b50012038a03ccb0d014601e2054c8630f261d3a051c013003e173c00787a7031617b421794cd2a961e9c22e871f01d216c4159406181ee225202ec7210f6a3b7c15a401f8096003c009805d003e018441c89fb13f231b459f80a30f4e1ed480440a3951e07e40518cb480c32f3c00f83cd1e0e003c02e801319ca33343fb867f00fe1c843ee87db04ee02a41188261050a47f401780c7066a04e409997d1034a05bc65a80610936127418d41098e4252fc3ee8ed120620cd200fc05d001e007c06440f3801e1c8406d80130f4e404465a842f084a552c15a94cd137a231205bcbcf00fd017602e8b0d001601ce5598b01158a5a44544883905aa27ec4fc8be1167e48f4039405d961a017403cd7a51d05017602e800f002602a47469010801f003c0254049845209ec2de402988ba4c4a007caef161a004c0078029011e20dc02489f91e0e2f8462c8078811f173c3c78089000e117439381c7140e16ea03cca8900162acc41b89fb13f22f8459f808f15f21c2c544909f05aa0f1403c408f88ba1c9c67e40498052003c0098049016e20dc04789f90d322f84072d51910d902de04480e9000d023e047883713f22f844ed408f8052003c00987f7011e02763c7808908ba3372047d51915de002c55980130052173c0078853106e28044fc89d517c22cfc05b80e515f202740478a56813b10f40f9809d190e333421f867f0b850396014800f0f861d6406288070f9e29c2047c837140a22bc4fc8b3f13f6546419b820b01d22be4402870b255a2cb401b894b12520b041ee925107164cd41668079aa5a2682014c029161901ae152823d047e075c85e402980963a0c5778029001e01e40448ac5106a27e45f0800b156620d44fd89f90f863b5c66686950d3a151c5448af905b620143858b2d134225dc16e91ff00d6226203cc029158a2f3c00787590f863b5c5448f0710724e8c4fc82d5167e48f2035c415119a138425d40298096003c0058ab315de2b14b48807914e220e44fd89f917c200a4994931100d6022457c870b17be4ef4047402995de2b1441c89f9198a434c5f08ed70052125457c4079958a056ca8c950680531f0c3ac806b100e0ed403f400f802600a403c804b161a2bbc0078089000e370c29d400f9cd22c043868d052f4a2a24666867f166e31a42a2809d001d01e6025802916022bbc386807881bb1054597407995122b14005972f156500a6586801301ba002c01480e501d2001c0258ab314e220f44fd8c6d138a001c5808aef14ae1fa438681c30ae61d743a1920f00f242c2074c45d0b9e14ec0cd87af0d62466c2f68a1702225334c2682b125460d9a014c01301ba00a4072c0892f4a39a4025402987220b7c64e815b26a21b9401495c3166d03765628b0d01ba214c00586cf14e22acc025883913f62fac4fc8be118da151c5808aef0fd21f9c8ea89a301ca49343a080790e7e0bea072c8bb0ca61a541ac40dd993a056c317804b161a002c5808ac52d221a549cc88388027004c02540db85be0e4464e88711189034623f86b4818b1c9c16f83911c8e084cae1825f179901ae393827700d6031414a8287297e11ac01f8395020e0974a5287e3048e5332009c0131619033e9a18d2f21390316407880d018a032e14a803e818f1c841e1846b04560414163406b84ee1c9c06294bf00d50316407880d007e0434090818c81631b3c94240ab8a923f8204bc69f015636b2035c277018e08c4123954b005e00340838ffe8027004c00580c515123c1c035916f0e421e3c41a89fb13f231b45f08b390fee1f743ed9701210206dc14181a51a923b44538886303b6630c18080bd0462427403f406b818a3c1c544800b00261f0c3678853153e2acc2ba89f917c2316459c8a05115e2cfc0a38e5d204a01ac04b81570b3602c2062d519018a004a063cb8f08690316005883913f2) (ReplayFast.packedGroup 6 0x20e2006c2c9048e0032030d1e304f1017e05392e880bb2cfc6bc40598e4e01643d7845d053a3da202dc8cb0ab21a8202cc22903361c9c35b810f239a52cc1238174808f089c060404594e22be41668fde803b023c0a340178a923d02007c1c90b8e156c713861c8017012c007801d14e2016c023883913f631b402c8beb0ad203442a486310aee1034399800b008a42040db82f306fa0da46a4872102961f0cac38071140626ec185808513f22cfc50089d510ca2be454484e508f2017477f90bf09fa14ac01f88a1002e0f9ca66405d8152017c36d86d90a0a3562022c83913f6561c0388a03137627e46628b3f0089016e00e9200808f2b8c068800f0ad21524443885d06d24d4400e949714e220e45e489fb17d631b44d0805d05ea01c4007888710ba0da400e9351292e29c441c89fb18da0bcc0cb856915120e9c02d400b801e15a400e8a71107227ec5f580d10a92016400586310aee1034023958700e220e44fd8a03137627e46628b3f0e6601160228b00808f016438f801d001e202c05d9080808b0b34185863117d647cc2a49051119e268444c889d0442238447a80ad311e471c023804480172b8c007888700b24d4400e800b0269016e4a2834301ea0d046368839140a22bc1ef83dd03020a4447c8917112e414403c40598096003c2b480d1003a016453882cd15de20e44fd8549134231b45f587110e1e2b8c055923f1142561a02cc04b00b200740078a71110e15a4005805b011220ec4fd8a0113f22814636894513aa2cfc45781ed292e0194abc8439074a0a643fb8061134215142a48eb5155a299c557406180ee2bac5418b61255e35240308dbc80ef1c2c57c4065811201dc41d405b80b2003c443805b2af210e403283d328d50196007805b2af20e9444384390d5e0164b2c801d14e24ffc04485230e3620ea02dc059003a003c538886500162f7405a4059801e03441a8866b151200745778a710ad21524062805913f624ac41d873f1a91011e34180fc80830b7c07c840e803b012c00780470ad2002c02d872100c603442a4801d00ca07e43c7883513f22cfc0708631115a103484081db19310076007856901a21524005804700b6018c35c801d03f21e3c41a89fb13f2267459f8cc5008218c4456840d0406420425881db2fde1a04303404195020b5403e401d801e15a40688549008e016c35c872105d60cdc1c882df193a11e400e8017126e18bc21d803f107207546e387db099613044fd804100d212c4017899d08b6046405f807b11aa23c4933406587220cec72340638e42202c2b0822d0fba0ab498b94c308025c0406791b080b720e402d8063001e15a406889fb160215240638af880b7018c00780650b3615a4068854900b6011c35c839105be15946e38069257a0b8422d849103b600ac02080bf10622b8c07887091072280c4dd89f9167e15244fd830b1602267446786090c1a268434184b701fe226446588e1016607bc2f7406380ca034402d804717fe018c00785690a9215dc2068d2f213a4d0c18480ef09e62364431406581720384007856901a2016c35c8839140626ec4fd89f9198a019458089fb0a92031e06989ec81730384068805b001e15a41c882df2b0e20e403489fb257a267417e802a80cb15245f585790aee26744228ac507fe0192031c71f001e002c1c882df181620c464e909d092204fc69784f90ced011e5778047018e018c175800b00b62acc00785690a922b8c41c89f9167e02e4064808915122be416a81828193003c2b485491c7a202c5448a9f1d8e07a401440b99072280c4dd89fb17d627e46628a0113aa03243ac80b8819315245f585770af2267471e80658a922a244228ac505aa43ec1f7952e80b7031c007856900162acc3188ae2808f2bbc06880c7001e018c2b485491d8a38f41c882df002e10ec06d866d00b603244e68883011200fc1d28835115a27ec50089f9140610545f589d5167e26ec2bc8ae306160b7c27e866d00b6011c032870b16621db4191833b1cf5019616f866d00b62a6c22c833b1c8e019428d8a370a4e05fc6b740db81a2003c03185690a923b1471e82df07220bac070883913f628044fc8a0317d6275466289bb0af201a495e831101b602e604485490aee15e40558e3d0e6e2be45628cc50a921a047168d9b01722efc87d807b1306236a06dc00f07220b7c00b843b0ad21c9c06d8a9313360452070c0c715c5036e1c8800f05be005c2b4800b0e4e2d6c087801d060a0782068c00b156503261c882df06762d6a031caef0016031c007856905d62b8c5598b0110721524318870d2b0e27ec5018e3d17d6233c96489a1137602ac2bb8063082a260444f815111b634d2063c6b9001d031630f8b00815314449b24063904e186202fc64309d101162a48beb133a15e402290c4801f012c00780e100be018c05487f7186a1e3c41b89f917c22c345718ef71672031a054c85b10ba050439087dd0fb60a145cd802e810b64b4cd64063961a02a40448e6900c6003c58680a914e2002c5598ae3011220dc4fd8a05115e27e45f08aef15f2333440288030d22219c2b98275255a42a2031c0a90112003c0708b0d00c620d44fc8be1010902a602f800f01c22c34005872700c602a48a98c350f1e1e9c3d49179018a1fdc77b80c788922a22062c7dd0fb626f4b809080810b)) (q (ReplayFast.packedGroup 6 0x601b8a890b361e4441b89fb140227e44ea8be1167e1fc4000812100b500de00f859b01ca02a407080c9006e039c38587910d9e0b5441b89fb13f226842a4805b877a0b545f08b3f199a48f462c83c50d4101161b888371c9627e450293f10c9a2f8445787f1199a2ce404189f507b9007e022801f01ca0384064870b0f2202a4367859b106e27ec50089f913aa2f8459f83bf13ce0b546669049078a26840fa805a803f02245448065106e27ec4fc8c27128a2cfc00f8aff15ea0b547f987f1168a07d41b88c3d0fca04e200fc83713f627e459f8be1151201942cd800115d60b541de87e5003d000605580c72376607c16a83bd209200047f9809e80cb01145448089106e27e45028be1115e2c34367859b06e233340418b39075a0f7428882970d4101162cd8037008a01945869531053627ec4fc8b3f17c228044ea807915d63a945284079984e1fc403c8adf0d361fbc8c78f2f05aa48f434788bc80f31fc40908ea5149d0196a98829b13f22f8450089d5150a2a3c540807b150500de07280a901c2032407180eb0f221c2c16a81f7106e27ec4fc894517c22cfc60b886b18b24bb47979049204a00dc4608001013e247c47b83ed0be611cc5ec404595120dc4032803100890196007848d055601e43c8806515fd01e656e97c1146901961b88adf146e0cc485d4045801e0dc4783859b106e392c31795f909da022a01ed8b9118e0572018c837185a28044fc86350c8227545f08adf15d202d456e401985d6003e0258a71010a003c5598065059a2c3494180770ad1003e032800f006201145db8381161a2b142b482cd0a9e20e46a089fb13f2123c31f864118da268459f8cc50032513c474819716021c64133400f826e003c032855b00620e040228b0d027a21e4166803d085624c422789a8801f156c0188045176e0e04088800f24b20d6c16594cd185a2654215862f00d211140aa404580960214093808500622be402284bd0f320d9452b4045811e29c41668af9070200c43998569185a37fc03c8ed50c5e18d431f8069036e2b8c26f8045208a2a7c99d811d158904f62ad813b0d5e0ce209dc0df006904e631f864111763fbcb434127811e15a45388be71565023e047804a801f08a413785c7001e544c093413584e21c8411883a308d904b6114827b04f204b42254111976e1ea410081351d2e044209bc5351511017e562805f147500ce2848032801f09ec137800f208904d61148485048e24c2099c01306f200fa098c69f078221b2097ccad25be1cec67d412d8452088a093c6f913650486613918f1e5e1d4208ec7130f2e2c7a08dc0eb25c2036a056c0ad1239045e27583832675017641c805d13f104561d689f9091e2f841df9284822324c443c410f857a00ba07ec2bd057e00ba01ad46f0cda4ffc15c80fc8017002c01a401180160042084c00b2e7103f6005813a81ef002ca8140f580161642079c00b2cc903c6005985e81df002cb6c40eb80165dca074c00b01d5037e00580de81cf002c55b40e580162bf2071c00b15cd03860058b1281b7002c56440d3801619f2064c00b15e502a60058a8c80cf1fc43b8403180622bba026c22704de0b22022c38704fa3b52018c04d15f2021402680671f2e1f0c53885690f2220dc4fd8c2716461c2c3f8803113f22cfc50089d50fde22fc461891f008a209c2ac81bd03ea3bfc18e81a10546092a033c04d15f2002c026808900ce20dc4fd89f917c228044ea8a7115c62c3438589e71e622c2c61387f11e6e1daa03dc7f11e62192c3a84067809a02a4033856914e22be43c8883713f627146138c6d010a2c8c3f887ef117e032456285c707b205840224067809a01ec105808515f2019c58640d18416019e3c8883713f22f8450089d528221fbc3f88a05115e033c96a83b727e2290c03340cf8f221c2c4f394110ea200dc1c28929205e30b2064cd7b13f21c2c2a788b0818f1e4441b89f917c228044ea80b506f6114205ac7f10f221c2c4f3876b01570ef4978407b94e2021402695310d9e02a42b7829b13f627e44e28c2718da33143f880b515fe297438581c30fde0e0469c83d905e602ac2e385db104e44145658aa50d2601ea05ac08514e2013414d89fb184e1fc4a9889f917c228044ea8c6d0d9e02a42b78af928221fbc52b81c31a7202d441b89f917c204bc45d80c5870a114204ec82705ba27fc8ff88a5165a3ca44bd889909760fda026c04d15dd009600587af021e0f24012404d811e021406280c7028e2b8c2b48f970fde1cd4405809d009a2b12063c0c7018b0314042808f015203243c78147001615a47cb85610e4e202c0d6810f267a00943c290fd02be115c0dc82e8819329c42b4883713f631b401887e516022a24405835507022b1499c939a818b001c06240c7810a023c5388569106e27ec6138ccf15c503160428a71106e27ec636948714ad030600980bb88c21df205cc00b2c5902d6055910481672b146628be10a9e1a549948c4d13fe394440340ad935a49a47a8836e815704ac09682fa809b013441c40a980962acc047856914e22f9c042408f94e202140328b0c810b002c585407d9b0235d4976829f23fd01ee3c88835140225c44fd8b2923aa0b4c01388bb130a225c2998411088611f203cc389185a04ac4ca407180e220d203bc83900e30bb44fd4065b22e) (q (ReplayFast.packedGroup 6 0x166007826f044e5b42027c00f0122089c2f1990b0b2a0af415f8423005e5c6c0e882c5040d01364f88adc808709ec021404587ea003a01dc55b103500a6489800e804300840074017850e032a000c085008a005c0008029007601ac4fd8063009900ee0078001005215a4022871f002e08b402e835b00ca2a241d382d5106e0dc472593f113f627e45028945167e22bc88f834106863f1430092cd04e623fa014c00f0002005c022803b00522acc31d822d06b630a2014c001002e011401d806b140a22bc4fc8be113f62514613802904ca2c340328a8910aa2acc87383ad07ba020c02783de8077003c01d8045002e00045868a89045a0d6c614862f0c6a2b8c9818011158900a63e1800f008a005c000822d06b620dc01489f88077003c022801700022c34544822d06b620dc4fd8c2704ca215401d833115c500ee0078001008a089c01d8017045a0d6c41b89fb184e0994317885515122c344fc8be1199a281445796d1002228ec56281310d3a01945808a570fda3c1c3bf403b9e0e2c340078001044e011438f8017045a02c4230835b00b220dc21589f926862f84203886b199a119c3fb867f0fba0ab43c5874b024600ec14280f7058d01360078569045a0d6c026406b801e1c7c41b878f18120d6a026c04d00f1012600782292312174c024404d953e2c040268ab280c7018c007405f80be2c32032c7eb160101762b0880b0fba017415691b1262d016600782271cea0d2c0878596808b3e5c02c80011016005c0a3883713f6309c13289450e4e0112008c00f0ab6171cafc90450022163a02ec00f0ab61c9cbef87dd0bce0ab40f24059802e051c41b89f90f8600a6000875915122c3459f8be1005100ee00783c326861f6c11887dd007600bc07a825500ae0c5201dc3c302025f44082402985aa0ef491e83c52745005e0008029176e027c0008029176e00ec00b8073161900ee0078017000200a43d3871f08ba4484b91803b0a4a0ccc2024017800200a45db805900ba005c41c89f917c202a4808840d0155017600080290f4e1c7c22e91210f12203c81a805b845a003a02cc00f000200a43d381b11e0e016441c88ab13f22cfc007800100521e9c38f90110e9e10bc21281d5005e08ac04381052e8a35f45444059801e000411680299f2e00a42b48065005200044058727016a001c41b89fb184e2514132804595122154ab487dc80533e5c0148059107227ec4fc8c2717c2099405480591072016c003804480b72a2402c802901d200044fd89f9184e2cfc132862f018e1b3c02e805b0129017600787af0e4e17a400d832700d603b43ee81852b810166000872708ba017441c404789920162014c04700523c1c05b402980021c9c783845d0b92389c2ad8bc7091605ac3c795c1106e00a44fc81e9167e427a023c00f00021c9c023404595122c345778ac51e0e0112063d7bd156502ce0598b0c816b003c3d787271016351c24084570bcd017658689f9167e2f840008cfd1511016e02d805d1475011e11380472c0d02c61138727005a0afc0b340ab907227ec5f58c270aee6362054c63b1572488455340018002021204ec0bf00f1000604e8001013f15a4032ca8900ca2aca04ec09d000202a425e809e8153003c0548431013a2be45448f731c9618bc1968f46815302740008089013f20dc4fd89f9184e2cfc132862f013e003cb6885031931027e5448e7312b2304a04ec085000215a4571863530e620e2047c9f9198a022e4228ac51c3228ea03ec00f086202442f1832d1bf101ee31d8549276d01e60388ab280cb18ec874404d97d6152446787ed171900060428b0d15f2003c03280010e662a241b8804d1ee62acc31d8c2e80cb2c3457c800f1e0e00043998a8900fa0dc416a84bd0f32295c33c8a3b10725f0402e8114809b0eb403e4037801e10cc0168721006e0cb40284037801e31043aa81db017900c63458a568003000401880e50152038406480db0e161e4441b8a0113f22f846628ccd1672046c33f80f301de01340738109006e54ba026c00f044e09bc0268247046261b4a7640318002019457f8acb151e2bd43858791106e392c50089f913aa331427687e50fe200c45ee8ab905b6193c5df80671176278402a960a8063019457a8aff0f2220dc4fd870b184e1fc454787e51c9613b44fc8cc5140227540008acb006201e407d854f0d2619044f289a105b6015445d82dd112d01e600789f9167e18bc11396d1012900c657a8aff0f2220dc72584ed06e22ba4018861080cb019457588392f522a0c4fd89f9140a01e46138be1115e01ecba1407d906e392c4fc8a0500f22f84457807ba5da4ab4276933a80cb0194542984706e220e491889f9140a01e40338be1115e4cfc1ee404586e220dc725804513f201e41988be10fe24b8440c40658f2220dc4fc8be114022754c5089fb0fe2281445780011512031c090806502621d4403cc3ad27e1019655e8371075a020c058403785b61e4438589d51b120b744ff879f077e01f406e809c803f003c2ed88128003007c2cd80371e0e00045758af515062ab41b882d500ca20e44fd8243022901969a28dc0800300dc783801f00022bfc55c8a8f0e161e441b882d5065620dc4fd89f9140a4fc44a292c9167e22bc3f887e506820d0c0b88fc4800300dc783801f1512000455780890089) (ReplayFast.packedGroup 6 0x2bbc3f8870b00362b1441a854f13f628044fc89a1184e275459f8cc50d26029407d89e500aa029c16b82d901020c3200dc001001602dc2ad94450e5a04f409d87cd1826473407b401395f22bbc0688b0c8017021400580210035002e009800b000202dc090800700fa0d6a00ad221157d004e00d801500260004562809d012220dc4fc8be124422c3401f80b90e3e0404081815d013e10cc075403f816e1c9c4058a3e803700540058001003600fc3c7800706b61c7c3a6874f085e02ac0708279005e041c0468187028500fe01f87330026002c02c883913f6281445789f917c2309c2b48b0d156654645628781255a4f7476b83da807f004c0058059003620e44fd8beb140a22bc4fc8cc5167e2f846138569017e2c345598a572a322b14b488aef0f0227fc95693dd26fe014c96481508037002c00a800100e6016c01f878f028e17a400d80e5045602dc05c805d01820434cce8060807f000400a805b00ba05142b48b0d0016016455980130d9e02fca8c8ac52d222bbc41a93f10fe2019c4fc8a050da623ec5f088af19d9005601f8015011100fe01f809d007e01ac2b48013107227ec50288af13f22f846138b0d1566295c57c9519158a5a449ee8ed7277a4ecc369403f80d600fc03e801314ae2be45628099153d01ae01f8013000202dc0398139010e0534076875500d2103441a89fb17d62accb47857a807f01c4432806b007e004c14d89fb140227e450289d5167e22bc03bcc2701721f0c5778a5715f22b1410b87f10fde03ec50c870b03e627943b6850f089a202407f82970546269a038c06b00260822035c013001615a402c804f958a01265598b0d106a27ec50089f9184e27545f0812527ba3b5c021caef11c62be201fc00b000202dc0908ab3007e01c42b4403f8016000405b81211566004c36780bf158a2c3441a83b313f228149f88e5d17c222bc3c0809710d64ab445d88a30dda23f200ac4bd028200c2009c0010016005403580bf0026016c204835b00f20122009c03f006200040058015002601ac04e403f8002002c00a801300d602fc0a084bd00f1004e2e980b70ad209ec074801304e209e40708123015625b40758c7d019a02bc12985c30eaa0fe40884013845209ec2e980b700860b1c00987010dfa041c277851301c2048c017803f01b202ac1278105051900560278015001602e400e809c809f000401a800a808302a44e340358ad202dc05c812d04ae02d402088c4802b002c00080b70122048402c89b321c2156c3e68667016a03aca0f80b901ee03bc06a81650532108c3ee87df02960ba2005c0150016008605f80208017000400580b7006a101c2b48b0d002a2acc57183d7158900d62b48b0d000200540058ae300ba05140788015156620e44fd89f9140628145f58be1167e26ec45783d70069005603b804f00fa0d6c048800b000202dc00a8c2d06d204c40819258802b01bc00a404f8002002c03b8007002a02dc05c8ae30e4e48ec31a8c2d06d204a4a0f945f18f90056048800b0002005438f804f057e0af407580ab005d013e1138091016e164c2cb81490856037409880d708250056000804f0122002c00a810d00b9005607b80fd044e005203bc00b000202dc02d8127023a053c0a3836901c230b405c8ae30c5e18d402e8231021a0b8a02ec0bb0171006605b82271061002e005883913f2006450189bb198a27ec4ce8c2715c6000419b8635158a32b409788570d02153c08f88f704fe181c27088a280332f842b480a2801702fc0058019004301dc55940198ad22c3400c8837004227f200cc569161a02f4005859b15c60ecc02e88390c8a27ec4fc8a05046e2fac5f08b3f115e316400c40218002008405e8229021603d42b48b0d0016166c41b89fb13f228145f58be1167e22bc666867f001a18bc5598ae31e621a3c00c40bd8016008400080b702a605041b484bd01e230b2005c021000204e4048807d001626cc87080bd057a055408440218042037c044809c81bf0084044859b0ad22c345598ae30c8a20d411b89fb13f2280c5028beb17c22cfc4dd88af006b429c00cc0bf076621ac00c854c8043037c00080b7012200844d990e109f202e4571829b01c203ac01a89f9283e2c345f088c52206010639781aa801f0104007402b8056003a0afcd2f001d0576196800e82b70db4007415988b6003a005c00b001d055e0df800e825350640074019803204a20aac965001d054e18c800e82a3006436a414f92a6003a0a6c421001d052e28d800e8293207c00741418346003a09ed86d001d04e6382800e815f02bc0074137afbe003a098c2e1001d049e155800e82475bec00741218806003a08ec503001d046e427800e822b267c00741119b3e003a087cf91001d0426620800e820b66c400741019c8e003a07bc207001d03d6d00800e81e7188c00740efac9a003a076d42d001d03aeb8d800e81cf048c00740e5a946003a071d809001d03869b4800e81bb480c00740dba6d6003a065cc55001d024e049800e81230244007408d811a003a064c315001d031e188800e816f0b7c00740b5871a003a058c38f001d02ae0ee800e81530744007409f83aa003a04ac1d7001d021e0ed800e810707340074073864e003a038c0bf00e101ae00785d3012257c42ad832108663e62032c7ed0ef101765248799155d)))) (q (q (ReplayFast.packedGroup 5 0x309c5f58ab327ba18ec95d811722e5009e00f883713f22f84666868500061c84000951915c621ac6f58026803f166c41b8a05115e280c4dd88ed13f22f844fd8c2718be000c0058af91476546400f93bd00524a12019c721091100b607080b701960d7c08398ac8053002c00080b702e60ec406183df06d201a40ac40278ab6171c087803a804300b405580da803f4ef4a18817f1e6250140104011876a41c2001c0851f2e000c00f85690f860042001c001003e000c01f8f96803f007c7cb4017816e529400b82c6803f007c3e180110052002c00f80f900061c9c00080b700ba48ec230810d004e30b41b48c7d122a3ffc12b822b001a031c0ba813f08c9009e31780f1004e11b4115823101c23ffa014cf97003e1f0c00880010006008c115801f016e017491d810d004e30b41b48c7d122a0d8412b800d02ea05a413c8231048e00a406940278c5e04cc07840238e4e02dc04181fd0a19007e7cb801f000202dc00180050f86000c3ac8835016627e200fc0010006006e3938018800b1c9c2ad813702ad000e7cb80030ad21f0c0028010802702dc0734005800a000c009883513f6281445789f9167e28044ea856910ca01da009c001001602dca22813b0e5a1cbc60980f901e5000e7cb87c30066000c008c01b1565000e019800b14761f0c002829b13f627e44ce8011158a2c3466280a50a9e2f84000833700fe4ba434a8f29189a0ed405086e70006404c4bb84b9004618fc0d44011800a0a6c4fd8a05115e280c4dd89f917c2309c62f80010ab6009c2e3810f0216004c3178011003e0104028403380662b140248b0d15f200cc562883513f22f840008ed7044e27ec62f8c27140626ec50288af004e09bc099825d051e4bbc4638aef0fde1fc401a88bb070a30ba01ac6cf044e15bc50288af140623b44fc8be1140227540058a3b000202dc3f787f1220a033c08c817927e204ac1d28d1b06be2a7c05a80508067000441a89fb13f2280c5028c5f184e2f844dd88af006a009e0058a3b15c62c340bf8f31280a31c401093bd15f10086a01803c8027001400580f9000202dc616836902b659cc63e941f01cd00167cb80050ad21f0c009801b8a9218ec0008337106a30b445689fb070a0e0c5f5899d256e13ac01388a312f623dc93383eb0065004e0098ab2800b3e5c009804f0f86004c0058001066e28ec559883713f627e45f58c27133a2f8400d863b0a924adc95d917300ea01b41c18b0d09d6009c45183b305e225ec47b8c590009006e41b89fb13f22f8450089d50026309c5598001161a00d46668ae327ba1a44347804280273e5c3e1800b002621942b48a3b15f2) (q (ReplayFast.packedGroup 4 0xda434440098006002c00080b7003e00244158155023605642cb866701c1002600f80010022004c0058569000602dc01381590042024c043802f0792011400481e7005500be00980010006002c00f80270042021c05b815901260d7cb9980451fa200ae017843302bd009e07086670291007e008800b106e27e4662801f011615a2010c0010006004400580f9004215a405b815901ce024c04f8027005612bc02b40278ad202dc1af836104c6015c01c8112803f002c0008003016e51142ad81550236165c0ac862f1855004e001800b000202dc00f802702b2024c01b8115005e02ac12b8021051a08bc009402781c202c401b401f8022000405b80030e4251142b4800b011e20d2008c085004e004458680c5106e27e45f080ad16010046586801f0006000405b8407004e20dc4fc8be1199a2b1476b869d1602004441b951927e227da013c003106e007c00b8027001600664fc8cc500bd005e013800b0002006402d80f901c600841158033026a09e4070802f020e005a019c00b13f23314a47401980021c7c00c40298162024c0ac40278002002c05b909d000a11d407c80e2803f20dc4fc8be12dc22c3441b89f9198a000c0058001016e007c65e805f016e08ac07a825f021607ec01980e118f9007e3e1883713f6000c399801f004e) (ReplayFast.packedGroup 3 0x24000800b016e001400780191071003e000801b001302140018031002215a40048001016e021c0078ab30a9218ec7218a1125760da4009400f800612f4004800f03b1004e9ec80c8802300240018031010e00447218a1d2dc100469b38002801f0024001878f0016000405b8029022900260448003810a004400180010012002c2b48013003e20ec4fd8c270d120da402d800e803f004c008800300c60022009c0110006000405b800924b21c7c2b48bb7288a040c04d803f00420da4616802700dd00260428009000200442b48003001602dc41b89fb17d6004c0ac8069256e2aca009c011106e27ec61380090ad2))) (q (ReplayFast.packedGroup 2 0x2acc00380050012000c5db835a800f00140038002800b002402d80050006051c7cb8009004a0002002c00900b63e5c0018147000a2acc41c89fb13f22fac5f08b0d001618ec8b9873d002a0074026400b93f22f840048001004602dc023822b0066333433f800d04e209e4070802d04ae02545f18c7c800b) (q (ReplayFast.packedGroup 1 0x24001878f000e1c7c002883913f62fac03d85690012001c41c89f9198a2f844fd8c27000a000405b8407161a2b1409280170a8e27fc0328b00800b) (ReplayFast.packedGroup 0 0x4b010a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h56 h58 h59 h61 h64 h91 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3862,Z937,Z937⟩,(R u65 Z1679 65),Z2283⟩,⟨⟨Z448,(R Z3261 u125 125),Z448,Z448⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1823 u44 44),Z2383⟩,⟨⟨Z610,Z3488,Z610,Z610⟩,⟨Z1300,(R (R Z4158 u56 56) u120 120),Z1300,Z1300⟩,(R u7 Z1965 7),Z2484⟩,⟨⟨(R Z761 u8 8),Z3691,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u32 Z1494 32),Z2147,Z2636⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2857 u120 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z986,Z3885,Z986,Z986⟩,(R Z1716 u2 2),Z2317⟩,⟨⟨Z478,Z3325,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4110,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,Z2404⟩,⟨⟨(R u6 Z642 6),Z3545,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u71 Z2002 71),(R u121 Z2519 121)⟩,⟨⟨Z814,Z3733,Z814,Z814⟩,(R Z1531 u96 96),Z2188,Z2663⟩⟩,⟨⟨⟨Z368,Z3096,Z368,Z368⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1748,Z2339⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,⟨(R (R Z1186 u8 8) u56 56),Z4126,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1881,Z2425⟩,⟨⟨(R u70 Z679 70),Z3579,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),(R (R Z2062 u72 72) u120 120),(R u54 Z2560 54)⟩,⟨⟨Z858,Z3774,Z858,Z858⟩,Z1550,(R Z2220 u123 123),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z3208 u118 118) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z4051,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,Z2362⟩,⟨⟨Z570,Z3424,Z570,Z570⟩,⟨(R u121 Z1251 121),Z4142,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3632,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),(R u121 Z2100 121),Z2606⟩,⟨⟨(R Z894 u66 66),Z3820,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R u32 Z1611 32) u64 64),Z2263,(R (R Z2751 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2830 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z950 u67 67) u91 91),Z3868,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u65 Z1685 65),(R Z2299 u61 61)⟩,⟨⟨Z454,Z3296,Z454,Z454⟩,⟨(R u70 Z1097 70),(R (R Z4086 u56 56) u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2387⟩,⟨⟨Z618,Z3500,Z618,Z618⟩,⟨Z1307,(R (R Z4162 u56 56) u120 120),Z1307,Z1307⟩,(R u7 Z1973 7),Z2488⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3707,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1500,Z2156,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4018,Z992,Z992⟩,Z1725,(R Z2326 u125 125)⟩,⟨⟨(R u27 Z490 27),Z3333,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1144 71),Z4114,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2411⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2011,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z828 65),Z3742,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1536 32),(R (R Z2195 u44 44) u59 59),Z2677⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3100 u122 122) u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z4037,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1754,Z2343⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3384,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),Z4130,(R (R (R Z1215 u72 72) u96 96) u120 120),(R (R (R Z1215 u72 72) u96 96) u120 120)⟩,Z1889,Z2431⟩,⟨⟨(R u7 Z691 7),Z3596,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),(R u57 Z2070 57),Z2577⟩,⟨⟨(R Z868 u2 2),Z3780,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1576,Z2251,(R u54 Z2704 54)⟩⟩,⟨⟨⟨Z421,(R (R (R Z3232 u59 59) u61 61) u64 64),Z421,Z421⟩,⟨(R Z1056 u69 69),Z4055,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1795 u67 67),Z2367⟩,⟨⟨Z576,Z3433,Z576,Z576⟩,⟨(R Z1263 u91 91),Z4146,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1923 6),Z2467⟩,⟨⟨(R u71 Z729 71),Z3642,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R u121 Z2107 121),(R Z2615 u59 59)⟩,⟨⟨Z898,Z3830,Z898,Z898⟩,(R u1 Z1644 1),Z2267,(R u54 Z2760 54)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2846,Z141,Z141⟩,⟨Z964,Z3876,Z964,Z964⟩,Z1696,Z2303⟩,⟨⟨Z463,(R (R Z3315 u96 96) u120 120),Z463,Z463⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1831,Z2392⟩,⟨⟨(R Z627 u69 69),Z3510,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z4166,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1978 7),(R u57 Z2497 57)⟩,⟨⟨Z792,Z3713,Z792,Z792⟩,Z1514,Z2165,Z2649⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z4023,Z996,Z996⟩,Z1733,Z2330⟩,⟨⟨Z504,Z3341,Z504,Z504⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2415⟩,⟨⟨(R u70 Z664 70),Z3568,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2034 u8 8) u56 56),Z2537⟩,⟨⟨(R u65 Z835 65),Z3756,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2201,Z2687⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3104 u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z4041,Z1034,Z1034⟩,(R Z1769 u3 3),Z2351⟩,⟨⟨Z559,Z3390,Z559,Z559⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),Z2437⟩,⟨⟨(R u7 Z700 7),Z3614,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,(R u57 Z2078 57),(R Z2590 u118 118)⟩,⟨⟨Z876,Z3786,Z876,Z876⟩,(R (R Z1585 u91 91) u96 96),Z2255,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z431,(R (R Z3237 u59 59) u61 61),Z431,Z431⟩,⟨(R u6 Z1065 6),(R (R Z4059 u56 56) u120 120),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,Z2372⟩,⟨⟨Z580,Z3441,Z580,Z580⟩,⟨Z1286,Z4150,Z1286,Z1286⟩,(R u70 Z1938 70),Z2473⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,(R u32 Z1485 32),Z2124,(R Z2620 u59 59)⟩,⟨⟨Z905,Z3839,Z905,Z905⟩,(R u1 Z1653 1),Z2271,(R u54 Z2771 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z2853 u120 120),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u28 28),Z3881,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1705,Z2309⟩,⟨⟨(R Z472 u66 66),Z3319,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1836,Z2396⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,(R u27 Z1336 27),(R u71 Z1994 71),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z804 1),Z3719,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,(R Z2169 u122 122),Z2656⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,(R Z1743 u66 66),Z2334⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3359,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1158,Z4122,Z1158,Z1158⟩,(R Z1875 u5 5),Z2420⟩,⟨⟨(R u70 Z673 70),Z3574,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2048,(R u54 Z2548 54)⟩,⟨⟨Z847,Z3760,Z847,Z847⟩,(R u27 Z1545 27),Z2211,(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3200,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z4045,Z1041,Z1041⟩,Z1777,Z2358⟩,⟨⟨Z565,Z3415,Z565,Z565⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4138,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1904 u69 69),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3620,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,Z2086,Z2594⟩,⟨⟨Z884,Z3792,Z884,Z884⟩,(R u32 Z1595 32),Z2259,Z2745⟩⟩,⟨⟨⟨Z440,Z3257,Z440,Z440⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4078,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1811,Z2378⟩,⟨⟨(R Z601 u5 5),Z3469,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),(R (R Z4154 u56 56) u120 120),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),Z2480⟩,⟨⟨(R u32 Z751 32),Z3665,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1490,(R (R Z2140 u44 44) u58 58),Z2626⟩,⟨⟨(R Z921 u3 3),Z3858,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u65 Z1670 65),Z2275,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z945 u67 67) u91 91),Z3863,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u65 Z1681 65),Z2285⟩,⟨⟨Z450,(R (R Z3263 u123 123) u125 125),Z450,Z450⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1824 u44 44),Z2384⟩,⟨⟨Z612,Z3491,Z612,Z612⟩,⟨Z1301,Z4159,Z1301,Z1301⟩,(R u7 Z1967 7),Z2485⟩,⟨⟨Z769,Z3692,Z769,Z769⟩,(R u32 Z1496 32),Z2148,Z2639⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2926 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3886,Z987,Z987⟩,Z1721,Z2320⟩,⟨⟨(R u27 Z480 27),Z3327,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1130 7),Z4111,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1845,Z2406⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u71 Z2003 71),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z821 65),Z3735,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),(R (R Z2191 u44 44) u59 59),Z2667⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3097,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z4032,Z1013,Z1013⟩,Z1749,Z2340⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3378,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1190,Z4127,Z1190,Z1190⟩,Z1883,Z2427⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,(R Z1451 u61 61),(R (R Z2063 u72 72) u120 120),(R Z2565 u58 58)⟩,⟨⟨Z860,Z3775,Z860,Z860⟩,(R u27 Z1552 27),(R Z2221 u123 123),Z2700⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z4052,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1786,Z2363⟩,⟨⟨Z572,Z3425,Z572,Z572⟩,⟨(R u121 Z1252 121),(R (R Z4143 u56 56) u120 120),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1918 6),Z2462⟩,⟨⟨(R u71 Z723 71),Z3633,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R u121 Z2102 121),Z2607⟩,⟨⟨(R Z895 u66 66),Z3823,(R Z895 u66 66),(R Z895 u66 66)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2264,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3873,Z951,Z951⟩,Z1687,(R Z2300 u61 61)⟩,⟨⟨Z457,Z3302,Z457,Z457⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,Z2388⟩,⟨⟨Z619,Z3501,Z619,Z619⟩,⟨Z1309,(R (R Z4163 u56 56) u120 120),Z1309,Z1309⟩,(R u7 Z1974 7),(R u57 Z2490 57)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3708,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1506,Z2158,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2942 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4020,Z993,Z993⟩,Z1727,(R Z2327 u125 125)⟩,⟨⟨(R u27 Z493 27),Z3335,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1146 71),Z4115,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,Z2412⟩,⟨⟨(R u6 Z651 6),Z3563,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2013,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z830 65),Z3746,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1537 32),(R Z2196 u59 59),Z2681⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3101 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z4038,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1757,Z2345⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1216,Z4131,Z1216,Z1216⟩,Z1890,Z2432⟩,⟨⟨(R u7 Z694 7),Z3599,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1455,(R u57 Z2072 57),Z2583⟩,⟨⟨Z872,Z3782,Z872,Z872⟩,(R (R Z1581 u91 91) u96 96),Z2252,(R u54 Z2706 54)⟩⟩,⟨⟨⟨Z424,(R (R (R Z3233 u59 59) u61 61) u64 64),Z424,Z424⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,(R Z1796 u67 67),Z2368⟩,⟨⟨Z577,Z3434,Z577,Z577⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,(R u54 (R u6 Z1924 6) 54),Z2468⟩,⟨⟨(R u71 Z730 71),Z3651,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1482 32),(R u121 Z2109 121),(R Z2616 u59 59)⟩,⟨⟨(R u27 Z900 27),Z3833,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1647 1),Z2268,(R u54 Z2761 54)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2847,Z161,Z161⟩,⟨(R Z973 u28 28),Z3878,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1698,Z2304⟩,⟨⟨Z466,(R (R Z3316 u96 96) u120 120),Z466,Z466⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,Z2393⟩,⟨⟨(R Z628 u69 69),Z3512,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z4167,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1988 71),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z795 1),Z3715,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R Z2166 u122 122),Z2650⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3052,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z997,Z4024,Z997,Z997⟩,Z1736,Z2331⟩,⟨⟨Z507,Z3351,Z507,Z507⟩,⟨(R u71 Z1153 71),(R (R Z4119 u56 56) u120 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1854,Z2416⟩,⟨⟨(R u70 Z667 70),Z3569,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2035 u8 8) u56 56),Z2541⟩,⟨⟨(R u65 Z837 65),Z3757,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2203,Z2688⟩⟩,⟨⟨⟨Z391,Z3158,Z391,Z391⟩,⟨Z1035,Z4042,Z1035,Z1035⟩,Z1773,Z2353⟩,⟨⟨Z561,Z3410,Z561,Z561⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1901 u69 69),Z2439⟩,⟨⟨(R u7 Z701 7),Z3615,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R u57 Z2080 57),(R Z2591 u122 122)⟩,⟨⟨Z878,Z3787,Z878,Z878⟩,(R Z1586 u91 91),Z2256,Z2738⟩⟩,⟨⟨⟨Z433,Z3245,Z433,Z433⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4060,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1800,Z2374⟩,⟨⟨Z590,Z3443,Z590,Z590⟩,⟨(R (R Z1291 u28 28) u58 58),Z4151,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1940 70),Z2474⟩,⟨⟨(R u32 Z745 32),Z3658,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,Z2126,Z2621⟩,⟨⟨(R u27 Z907 27),Z3840,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1656 1),Z2272,(R (R u54 Z2776 54) u56 56)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z2854 u120 120),Z187,Z187⟩,⟨Z979,Z3882,Z979,Z979⟩,Z1707,Z2311⟩,⟨⟨(R Z473 u66 66),Z3320,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1124 7),Z4107,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,Z2398⟩,⟨⟨(R u6 Z635 6),Z3521,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1339 27),(R u71 Z1997 71),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z806 1),Z3721,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2170,Z2657⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,(R (R Z4028 u56 56) u120 120),Z1001,Z1001⟩,(R Z1744 u66 66),Z2335⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3372,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,(R Z1876 u5 5),Z2421⟩,⟨⟨(R u70 Z674 70),Z3575,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1434,(R Z2059 u72 72),Z2551⟩,⟨⟨Z849,Z3762,Z849,Z849⟩,(R u27 Z1546 27),Z2214,(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z4046,Z1043,Z1043⟩,Z1778,Z2359⟩,⟨⟨Z566,Z3417,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4139,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3623,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u121 Z2093 121),Z2600⟩,⟨⟨Z886,Z3803,Z886,Z886⟩,(R u32 Z1601 32),Z2260,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3258 u123 123) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1812,Z2379⟩,⟨⟨(R Z602 u5 5),Z3470,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4155,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R Z1952 u118 118),Z2481⟩,⟨⟨Z752,Z3670,Z752,Z752⟩,Z1491,(R (R Z2141 u44 44) u58 58),Z2627⟩,⟨⟨Z925,Z3859,Z925,Z925⟩,(R u65 Z1673 65),Z2276,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3864,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u65 Z1682 65),Z2289⟩,⟨⟨Z451,Z3291,Z451,Z451⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1825 u44 44),Z2385⟩,⟨⟨Z613,Z3495,Z613,Z613⟩,⟨Z1303,Z4160,Z1303,Z1303⟩,(R u7 Z1968 7),Z2486⟩,⟨⟨Z772,Z3696,Z772,Z772⟩,(R u32 Z1497 32),Z2150,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z4015,Z990,Z990⟩,Z1722,(R Z2323 u125 125)⟩,⟨⟨Z481,Z3328,Z481,Z481⟩,⟨(R u71 Z1139 71),Z4112,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2409⟩,⟨⟨(R u6 Z647 6),Z3547,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2004 71),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z824 65),Z3737,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R (R Z2193 u44 44) u59 59),Z2675⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3098,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z4034,Z1019,Z1019⟩,Z1751,Z2341⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3380,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R Z4128 u56 56) u120 120),(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩,Z1884,Z2429⟩,⟨⟨Z686,Z3591,Z686,Z686⟩,(R Z1452 u61 61),Z2064,Z2570⟩,⟨⟨Z863,Z3776,Z863,Z863⟩,(R u27 Z1553 27),(R Z2222 u123 123),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3211,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1054 u69 69),Z4053,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1789,Z2365⟩,⟨⟨Z574,Z3427,Z574,Z574⟩,⟨(R u121 Z1260 121),Z4144,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1920 6),Z2464⟩,⟨⟨(R u71 Z726 71),Z3635,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R u121 Z2104 121),Z2610⟩,⟨⟨(R Z896 u66 66),Z3824,(R Z896 u66 66),(R Z896 u66 66)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2265,(R u54 Z2758 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2844,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3874,Z952,Z952⟩,Z1693,(R Z2301 u61 61)⟩,⟨⟨Z459,(R (R Z3312 u96 96) u120 120),Z459,Z459⟩,⟨(R Z1105 u118 118),Z4088,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1829,Z2389⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,⟨Z1312,(R (R Z4164 u56 56) u120 120),Z1312,Z1312⟩,(R u7 Z1976 7),(R u57 Z2493 57)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3710,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1512,Z2161,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2943 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z4021,Z994,Z994⟩,Z1730,(R Z2328 u125 125)⟩,⟨⟨(R Z496 u3 3),Z3337,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,Z2413⟩,⟨⟨(R u6 Z653 6),Z3564,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2016,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z832 65),Z3749,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1538 32),Z2197,Z2682⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3102 u122 122) u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1031,Z4039,Z1031,Z1031⟩,Z1760,Z2346⟩,⟨⟨Z556,Z3386,Z556,Z556⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4132,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1892,Z2433⟩,⟨⟨(R u7 Z695 7),Z3602,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R u57 Z2074 57),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z873,Z3783,Z873,Z873⟩,(R (R Z1582 u91 91) u96 96),Z2253,(R u54 Z2707 54)⟩⟩,⟨⟨⟨Z425,(R (R (R Z3234 u59 59) u61 61) u64 64),Z425,Z425⟩,⟨(R u6 Z1060 6),Z4057,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1797 u67 67),Z2369⟩,⟨⟨Z578,Z3437,Z578,Z578⟩,⟨Z1275,Z4148,Z1275,Z1275⟩,(R u54 (R u6 Z1925 6) 54),Z2469⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1483 32),Z2112,(R Z2618 u59 59)⟩,⟨⟨Z902,Z3835,Z902,Z902⟩,(R u1 Z1649 1),Z2269,(R u54 Z2762 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2849,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z975 u28 28),Z3879,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1701,Z2306⟩,⟨⟨(R Z468 u66 66),Z3317,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1834,Z2394⟩,⟨⟨(R Z630 u69 69),Z3515,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),(R u71 Z1991 71),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z798 1),Z3716,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R Z2167 u122 122),Z2651⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4025,Z998,Z998⟩,(R Z1741 u66 66),Z2332⟩,⟨⟨Z513,Z3352,Z513,Z513⟩,⟨(R u71 Z1155 71),Z4120,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,Z2418⟩,⟨⟨(R u70 Z668 70),Z3570,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1426 u91 91) u96 96),Z2039,(R u54 Z2542 54)⟩,⟨⟨Z840,Z3758,Z840,Z840⟩,(R u32 Z1543 32),Z2207,Z2689⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u54 Z3178 54),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4043,Z1037,Z1037⟩,Z1774,Z2356⟩,⟨⟨Z562,Z3412,Z562,Z562⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z4136 u56 56) u120 120),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1902 u69 69),Z2444⟩,⟨⟨(R u7 Z703 7),Z3616,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u57 Z2081 57),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z880,Z3789,Z880,Z880⟩,(R u32 Z1589 32),Z2257,Z2739⟩⟩,⟨⟨⟨Z434,Z3246,Z434,Z434⟩,⟨(R u6 Z1069 6),Z4061,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1803,Z2376⟩,⟨⟨Z596,Z3445,Z596,Z596⟩,⟨(R (R Z1292 u28 28) u58 58),Z4152,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u70 Z1944 70),Z2475⟩,⟨⟨Z746,Z3661,Z746,Z746⟩,Z1487,Z2135,Z2623⟩,⟨⟨(R u27 Z913 27),Z3841,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1659 1),Z2273,(R (R u54 Z2777 54) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2855 u120 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z981,Z3883,Z981,Z981⟩,Z1710,Z2313⟩,⟨⟨Z474,Z3321,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1839,Z2399⟩,⟨⟨(R u6 Z638 6),Z3522,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u71 Z1999 71),Z2511⟩,⟨⟨(R u1 Z808 1),Z3722,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2183,Z2661⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,(R Z1745 u66 66),Z2336⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3373,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u32 Z1168 32),Z4124,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1879,Z2422⟩,⟨⟨(R u70 Z676 70),Z3577,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R (R Z2060 u72 72) u120 120),(R u54 Z2553 54)⟩,⟨⟨Z854,Z3763,Z854,Z854⟩,(R u27 Z1547 27),(R Z2217 u123 123),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4047,Z1045,Z1045⟩,Z1780,Z2360⟩,⟨⟨Z567,Z3420,Z567,Z567⟩,⟨(R u57 Z1235 57),Z4140,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3627,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R u121 Z2096 121),Z2601⟩,⟨⟨Z889,Z3816,Z889,Z889⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2261,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3259 u123 123) u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4080,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1820 u44 44),Z2381⟩,⟨⟨(R Z604 u5 5),Z3472,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1297,Z4156,Z1297,Z1297⟩,Z1958,Z2482⟩,⟨⟨(R u32 Z755 32),Z3689,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1492 32),(R Z2142 u58 58),Z2630⟩,⟨⟨Z928,Z3860,Z928,Z928⟩,(R u65 Z1675 65),Z2277,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2829 u56 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z949 u67 67) u91 91),Z3866,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u65 Z1684 65),(R Z2297 u61 61)⟩,⟨⟨Z453,Z3293,Z453,Z453⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2386⟩,⟨⟨Z616,Z3498,Z616,Z616⟩,⟨Z1306,Z4161,Z1306,Z1306⟩,(R u7 Z1971 7),Z2487⟩,⟨⟨Z778,Z3697,Z778,Z778⟩,Z1499,Z2154,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2928 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z991,Z4016,Z991,Z991⟩,Z1724,(R Z2325 u125 125)⟩,⟨⟨(R u27 Z484 27),Z3331,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1142 71),Z4113,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2410⟩,⟨⟨(R u6 Z648 6),Z3548,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2005,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z826 65),Z3739,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2194 u44 44) u59 59),Z2676⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3099 u122 122) u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,Z1752,Z2342⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3382,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z4129,(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R (R Z1214 u72 72) u96 96) u120 120)⟩,Z1886,Z2430⟩,⟨⟨(R u7 Z688 7),Z3593,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R u57 Z2067 57),Z2571⟩,⟨⟨(R Z866 u2 2),Z3778,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1575,Z2250,(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z417,Z3231,Z417,Z417⟩,⟨(R Z1055 u69 69),Z4054,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1794 u67 67),Z2366⟩,⟨⟨Z575,Z3432,Z575,Z575⟩,⟨(R u121 Z1261 121),Z4145,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u54 (R u6 Z1921 6) 54),Z2466⟩,⟨⟨(R u71 Z727 71),Z3641,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R u121 Z2106 121),Z2613⟩,⟨⟨(R Z897 u66 66),Z3825,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1640,Z2266,(R u54 Z2759 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2845,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z955,Z3875,Z955,Z955⟩,Z1695,(R Z2302 u61 61)⟩,⟨⟨Z460,(R (R Z3314 u96 96) u120 120),Z460,Z460⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1830,Z2390⟩,⟨⟨Z625,Z3509,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4165,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1977 7),(R u57 Z2496 57)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3712,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1513,(R Z2164 u122 122),Z2647⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z2944 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z995,Z4022,Z995,Z995⟩,Z1731,Z2329⟩,⟨⟨Z501,Z3339,Z501,Z501⟩,⟨(R u71 Z1150 71),Z4117,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,Z2414⟩,⟨⟨(R u70 Z661 70),Z3566,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1422 u91 91) u96 96),Z2022,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z834 65),Z3750,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2198,Z2683⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3103 u123 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z4040,Z1032,Z1032⟩,Z1763,Z2348⟩,⟨⟨Z557,Z3388,Z557,Z557⟩,⟨(R u57 Z1223 57),Z4133,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1895,Z2435⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R u57 Z2076 57),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z875,Z3784,Z875,Z875⟩,(R (R Z1583 u91 91) u96 96),Z2254,Z2713⟩⟩,⟨⟨⟨Z428,(R (R Z3236 u59 59) u64 64),Z428,Z428⟩,⟨(R u6 Z1063 6),Z4058,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1798 u67 67),Z2371⟩,⟨⟨Z579,Z3439,Z579,Z579⟩,⟨Z1277,(R (R Z4149 u56 56) u120 120),Z1277,Z1277⟩,(R u70 Z1935 70),Z2471⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,(R u32 Z1484 32),Z2117,(R Z2619 u59 59)⟩,⟨⟨(R u27 Z903 27),Z3837,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1650 1),Z2270,(R u54 Z2770 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2850,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u28 28),Z3880,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1704,Z2307⟩,⟨⟨(R Z469 u66 66),Z3318,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1120 7),Z4105,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1835,Z2395⟩,⟨⟨(R Z631 u69 69),Z3517,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1321 u122 122),(R u71 Z1993 71),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z802 1),Z3718,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,(R Z2168 u122 122),Z2655⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z4026,Z999,Z999⟩,(R Z1742 u66 66),Z2333⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3353,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4121,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2419⟩,⟨⟨(R u70 Z670 70),Z3572,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2042,(R u54 Z2547 54)⟩,⟨⟨Z845,Z3759,Z845,Z845⟩,(R u32 Z1544 32),Z2209,Z2693⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,(R (R Z4044 u56 56) u120 120),Z1039,Z1039⟩,Z1775,Z2357⟩,⟨⟨Z563,Z3413,Z563,Z563⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4137,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1903 u69 69),Z2450⟩,⟨⟨(R u7 Z704 7),Z3619,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R u57 Z2083 57),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z882,Z3791,Z882,Z882⟩,(R u32 Z1590 32),Z2258,Z2742⟩⟩,⟨⟨⟨Z437,Z3247,Z437,Z437⟩,⟨(R u6 Z1071 6),Z4062,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1806,Z2377⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,⟨(R (R Z1293 u28 28) u58 58),Z4153,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u70 Z1946 70),Z2477⟩,⟨⟨(R u32 Z749 32),Z3663,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1488,(R (R Z2138 u44 44) u58 58),Z2624⟩,⟨⟨(R u27 Z916 27),Z3854,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1661,Z2274,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2856 u120 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z985,Z3884,Z985,Z985⟩,(R Z1715 u2 2),Z2315⟩,⟨⟨(R u27 Z477 27),Z3323,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1127 7),(R (R Z4109 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1840,Z2401⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u71 Z2000 71),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z811 1),Z3724,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),Z2185,Z2662⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3095,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,Z1746,Z2337⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨(R u32 Z1174 32),Z4125,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1880,Z2424⟩,⟨⟨(R u70 Z677 70),Z3578,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1449,(R (R Z2061 u72 72) u120 120),(R u54 Z2554 54)⟩,⟨⟨Z856,Z3771,Z856,Z856⟩,Z1549,(R Z2219 u123 123),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3207 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,Z1783,Z2361⟩,⟨⟨Z568,Z3422,Z568,Z568⟩,⟨(R u121 Z1249 121),Z4141,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1912 6),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3629,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u121 Z2098 121),Z2604⟩,⟨⟨(R Z892 u66 66),Z3817,(R Z892 u66 66),(R Z892 u66 66)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2262,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z3260 u123 123) u125 125),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4081,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1821 u44 44),Z2382⟩,⟨⟨Z609,Z3479,Z609,Z609⟩,⟨Z1298,Z4157,Z1298,Z1298⟩,(R u7 Z1962 7),Z2483⟩,⟨⟨(R u32 Z758 32),Z3690,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1493 32),(R (R Z2143 u44 44) u58 58),Z2632⟩,⟨⟨Z931,Z3861,Z931,Z931⟩,(R u65 Z1676 65),Z2280,Z2820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
