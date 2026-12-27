import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438535 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136904835801273) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 138550545711156) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866543) (lf 1135030266031145116)) (node (node (lf 117110136283283) (lf 3375385) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 59930162520133)) (node (node (lf 2214830107) (lf 3342663) (lf 2214830107) (lf 2214830107)) (lf 103915996881045) (lf 1053962173398221003) (lf 16712016101)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 1744981) (lf 61030076833871))) (node (node (node (lf 368669) (lf 210015244632158) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 123710025195679)) (node (node (lf 10604437650) (lf 3309861) (lf 10604437650) (lf 10604437650)) (lf 8781505959783715651750) (lf 113263121064130) (lf 130307497435301)) (node (node (lf 1302559) (lf 3473749) (lf 1302559) (lf 1302559)) (lf 8120639541) (lf 1941709) (lf 61030076801099)) (node (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311901) (lf 123709622493385) (lf 17114718383))) (node (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 15101321425)) (node (node (lf 88520954912905) (lf 3309873) (lf 88520954912905) (lf 88520954912905)) (lf 1466419) (lf 110514274869385) (lf 135805726957799)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472885) (lf 52232909905947) (lf 15906513073))) (node (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 2064508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734143692867) (lf 6913024035)) (node (node (lf 50031738707987) (lf 3178813) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 58829979623499) (lf 66527500754985)) (node (node (lf 106113677910173) (lf 3178861) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 15101206733) (lf 15906726061)) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 8523358271) (lf 16980386011) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 1121531562716496056) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 1144019871287689374) (lf 1826911)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (lf 1026932878649893058) (lf 57731139018789)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (lf 846776247694688404) (lf 5436448837) (lf 136904835899561)) (node (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 1531270608053633044) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 140204310388927) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 128655746220096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3457321) (lf 18143619768329) (lf 18143619768329)) (lf 1369121227842879528) (lf 1646665) (lf 1062975421309026468)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 95509714830349899919622172) (lf 119311307448473) (lf 140203773485263))) (node (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 125358553464916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 15101272273)) (node (node (lf 119309428007061) (lf 3473717) (lf 119309428007061) (lf 119309428007061)) (lf 3557187603) (lf 119311039013061) (lf 135805189808295)) (node (node (lf 14966579351) (lf 3539301) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 16040845519) (lf 68726792478821)) (node (node (lf 1026919682631049378) (lf 136349643374616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100905971869) (lf 1558297154224275482) (lf 1071986469257216176))) (node (node (node (lf 46732801122323) (lf 3244303) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 126458467762266) (lf 15906218155) (lf 15906218155)) (lf 55530505183301) (lf 15772459235)) (node (node (lf 102815008792731) (lf 3211583) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782372) (lf 12175328513094859710530) (lf 57731139051561)) (node (node (lf 123708011454623) (lf 3342701) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455804051482) (lf 6107603027) (lf 139104127639757)) (node (node (lf 126455515512999) (lf 139649252048936) (lf 126455515512999) (lf 126455515512999)) (lf 4228341791) (lf 14698586269) (lf 16712130791)))) (node (node (node (node (lf 40134926082057) (lf 208915598770236) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 126456320278586) (lf 128105521160329) (lf 128105521160329)) (lf 35738356260913) (lf 69825498701903)) (node (node (lf 954862087519273109) (lf 3440927) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 13134550210374361710628)) (node (node (lf 12684861595) (lf 3457359) (lf 12684861595) (lf 12684861595)) (lf 1396149973103820822) (lf 13758980293) (lf 15638012073)) (node (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 14295916741) (lf 16040943847))) (node (node (node (lf 385055) (lf 140204243271870) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 1144037465621381278)) (node (node (lf 10330428900450345598984) (lf 3244331) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106114751783081) (lf 44535120437257) (lf 61029942616103)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (lf 35737953542169) (lf 7449731143) (lf 130307900334251)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 136904298930329) (lf 9372022478413690945710))) (node (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 138552693194836) (lf 4094009387) (lf 4094009387)) (lf 14161584323) (lf 1013431976446263456)) (node (node (lf 7969714099905612644488) (lf 3408183) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 128106595131529) (lf 9076843046387410583718)) (node (node (lf 35736342749209) (lf 3457383) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184553) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 56627600613411) (lf 102265856147496) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401632412) (lf 14967070875) (lf 811091))) (node (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 139652607492186) (lf 12684992677) (lf 12684992677)) (lf 11953940561512800755778) (lf 15504007363)) (node (node (lf 120409073885339) (lf 3440961) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608667668) (lf 129206375243971) (lf 128108608659657)) (node (node (lf 123708011454617) (lf 3342703) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 6107586579) (lf 15906676909)) (node (node (lf 89464347826477860678582308) (lf 116560312827956) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8523341871) (lf 16980386005) (lf 25233924200)))) (node (node (node (node (lf 110512261243017) (lf 16980484285) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 12913153249393756454942)) (node (node (lf 1252017190694215698) (lf 3424547) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 125909316706469)) (node (node (lf 1319069) (lf 3277139) (lf 1319069) (lf 1319069)) (lf 1515577) (lf 1712333) (lf 61030211084363)) (node (node (lf 8338730055520019054755) (lf 3416479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977645) (lf 14564368533) (lf 17114718439))) (node (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305052832) (lf 193520556818464)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (lf 11879686313) (lf 12101532530700077006856) (lf 13208364209916567371814)) (node (node (lf 10805829787) (lf 3440993) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 14027448519) (lf 131407411765419)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021037) (lf 1117015867454554264) (lf 16040927441))) (node (node (node (lf 14161207443) (lf 3178765) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 1867876) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 6778806339)) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824099) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 53328528777241) (lf 3391851) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120764072) (lf 14027448521) (lf 13429788191944845393964)) (node (node (lf 6912532515) (lf 1376296) (lf 6912532515) (lf 6912532515)) (lf 4362592315) (lf 122610245001371) (lf 2023651))) (node (node (node (lf 99516071190675) (lf 3162391) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 8634112179769926238370)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (lf 99517816152213) (lf 129207314800843) (lf 15638257833)) (node (node (lf 1008911880453062808) (lf 3424627) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105015911276699) (lf 14295916691) (lf 139104127590573)) (node (node (lf 97318121824421) (lf 125356405981236) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 16980287693) (lf 206716307046456))))) (node (node (node (node (node (lf 548883) (lf 136905708339416) (lf 548883) (lf 548883)) (node (lf 101716168335497) (lf 139650057355316) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866527) (lf 1135030266031079580)) (node (node (lf 99516339658901) (lf 3408153) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 1946378261) (lf 3408201) (lf 1946378261) (lf 1946378261)) (lf 846777897163571364) (lf 1679437) (lf 15638241481)) (node (node (lf 6644097059) (lf 3375481) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 46734814781461) (lf 61030076833839))) (node (node (node (lf 630813) (lf 210015244632126) (lf 630813) (lf 630813)) (node (lf 58827026554915) (lf 123158187999296) (lf 58827026554915) (lf 58827026554915)) (lf 106115691421873) (lf 140202833862863)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 126457260597442) (lf 1062977070778040516)) (node (node (lf 2214846491) (lf 3490133) (lf 2214846491) (lf 2214846491)) (lf 4362543145) (lf 1695823) (lf 61030076801067)) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 136904298930389) (lf 140203773485287))) (node (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 123710025179345)) (node (node (lf 101715631349909) (lf 3375413) (lf 101715631349909) (lf 101715631349909)) (lf 434227) (lf 119311039013063) (lf 131407143526599)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 810742502202319010) (lf 125354526933016) (lf 810742502202319010) (lf 810742502202319010)) (lf 139101174472877) (lf 52232909840411) (lf 15638077617))) (node (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 2080894) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 58829979639883) (lf 57731273269289)) (node (node (lf 123705863954589) (lf 3195245) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399019) (lf 15101206729) (lf 139104127639781)) (node (node (lf 127005338427555) (lf 128654135607336) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 15101288605) (lf 1728691)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 1523770) (lf 128104447385737) (lf 128104447385737)) (lf 1144019871287591070) (lf 53332690034767)) (node (node (lf 810733705035423890) (lf 3195163) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 1026937276696404162) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (lf 846777897163456660) (lf 7315529805) (lf 128108474212521)) (node (node (lf 12013838499) (lf 3473785) (lf 12013838499) (lf 12013838499)) (lf 35738222026805) (lf 1531270608053633044) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 140204310257855) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 136352327729216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 1144037465621479630)) (node (node (lf 18143619751945) (lf 3522857) (lf 18143619751945) (lf 18143619751945)) (lf 1369129474381430828) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 2080595991) (lf 3440987) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 6375989323) (lf 13355938164155175485482)) (node (node (lf 10773132750418941878306) (lf 3473791) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187765) (lf 136903762026649) (lf 140203773485231))) (node (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 15101272225)) (node (node (lf 101715631349897) (lf 3506485) (lf 101715631349897) (lf 101715631349897)) (lf 483379) (lf 128107132035269) (lf 9076870068535266394310)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 1026919682631073957) (lf 138548666662936) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 7084401006900703232156) (lf 1558297154224209946) (lf 130857723101360))) (node (node (node (lf 29139004497941) (lf 3260687) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 55531042054213) (lf 15369789635)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608782356) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 106113677893785) (lf 3162479) (lf 106113677893785) (lf 106113677893785)) (lf 11584825526706189451290) (lf 5704933443) (lf 139104127639725)) (node (node (lf 126455515504802) (lf 102266661453876) (lf 126455515504802) (lf 126455515504802)) (lf 8523341883) (lf 16980336845) (lf 17114783975)))) (node (node (node (node (lf 145138219417609) (lf 25502392380) (lf 145138219417609) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 128655343566906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356228129) (lf 69825498701855)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 138554169589866) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 13134568226422339960868)) (node (node (lf 1286299) (lf 3178833) (lf 1286299) (lf 1286299)) (lf 1396146674166186006) (lf 1679563) (lf 136904835670185)) (node (node (lf 15235080355) (lf 3219847) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 14295916693) (lf 17114718443))) (node (node (node (lf 647199) (lf 140204243140798) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 1638472) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 1144036915530023070)) (node (node (lf 10330428900450345582600) (lf 3260715) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11879702697) (lf 12101532530700077023300) (lf 61029808365607)) (node (node (lf 6375596055) (lf 3342687) (lf 6375596055) (lf 6375596055)) (lf 66524816023605) (lf 7449862223) (lf 130307900137643)) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 136903761928345) (lf 16040960233))) (node (node (node (lf 14161191059) (lf 3178761) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 139652204838996) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 1859683)) (node (node (lf 7969822190145161576596) (lf 3424567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550840499) (lf 119311039013001) (lf 9076870068535266164902)) (node (node (lf 53328528793625) (lf 3506535) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184537) (lf 1513254010252525640) (lf 68726792429645)) (node (node (lf 3154452519) (lf 105564391079976) (lf 3154452519) (lf 3154452519)) (lf 9298010295745849426076) (lf 14698569931) (lf 811059))) (node (node (node (lf 10182836931263069331474) (lf 3195157) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218149) (lf 125359358771296) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 15504007331)) (node (node (lf 102815008776339) (lf 3522881) (lf 102815008776339) (lf 102815008776339)) (lf 101716973740197) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 864779649745649816) (lf 3482023) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 12470404363979179180050) (lf 16980484301)) (node (node (lf 89464347826474012186542088) (lf 1474612) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8523341855) (lf 15101239453) (lf 206716307046456)))) (node (node (node (node (lf 11275534473) (lf 16980476092) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034123400) (lf 109964048269376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779502624) (lf 12913288357382577569822)) (node (node (lf 87421443301523) (lf 3522851) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 130307766132933)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 15906513101) (lf 61030211084331)) (node (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 119311307415701) (lf 16040911055))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (lf 869299194036617376) (lf 1585320401457250336)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (lf 12953460909) (lf 114912455614661) (lf 13208337187768711561254)) (node (node (lf 10805829783) (lf 3490145) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 14966989007) (lf 129207851638955)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 1117012018828214424) (lf 16040927409))) (node (node (node (lf 12013756563) (lf 3195149) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 1884262) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 6778806307)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 53330676293661) (lf 3441003) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120764056) (lf 15101206735) (lf 15906726117)) (node (node (lf 6912598055) (lf 119858042454056) (lf 6912598055) (lf 6912598055)) (lf 69823350956091) (lf 999919527894007962) (lf 2023635))) (node (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 138553498501216) (lf 3288719403) (lf 3288719403)) (lf 125907840311491) (lf 1876069)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447589) (lf 129207314768067) (lf 136904835915977)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 14698569923) (lf 9298226494919463764140)) (node (node (lf 101716168335525) (lf 126455917625396) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117051) (lf 16980287645) (lf 136905775456473))))) (node (node (node (node (node (lf 548899) (lf 136905708339384) (lf 548899) (lf 548899)) (node (lf 101716705222821) (lf 105565599039546) (lf 101716705222821) (lf 101716705222821)) (lf 864796144299262110) (lf 1135026967093543068)) (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 55531981545509)) (node (node (lf 4093878299) (lf 3457353) (lf 4093878299) (lf 4093878299)) (lf 846777897163571348) (lf 5436448843) (lf 15638241449)) (node (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 846779546229620890) (lf 186922681647172) (lf 69826438324303))) (node (node (node (lf 630829) (lf 210015244501054) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 125357211287616) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3408169) (lf 18143619768341) (lf 18143619768341)) (lf 35737416622121) (lf 126457663258823) (lf 1062977070778040484)) (node (node (lf 2214846487) (lf 3539285) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 123709622493337) (lf 131407411994831))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 1736788) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 123710025179297)) (node (node (lf 119307817394325) (lf 3391797) (lf 119307817394325) (lf 119307817394325)) (lf 3959857203) (lf 114912455614601) (lf 135805726941351)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 1026915284316102818) (lf 126454038577176) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472861) (lf 50033349713947) (lf 130857723298000))) (node (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 3309885) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286613) (lf 58829979607107) (lf 66527500738633)) (node (node (lf 106113677910169) (lf 3244397) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487963) (lf 1008921229322191048) (lf 130307900350669)) (node (node (lf 95668787273890) (lf 136350717116456) (lf 95668787273890) (lf 95668787273890)) (lf 69823350956063) (lf 14698586317) (lf 135255098540210)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 123157785346106) (lf 101716705222793) (lf 101716705222793)) (lf 1144019321196232862) (lf 69825498701915)) (node (node (lf 954848893111279762) (lf 3244315) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 1026937276964839618) (lf 13134568226422340206660)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (lf 4228276263) (lf 7315497029) (lf 16712016073)) (node (node (lf 15235063971) (lf 3506553) (lf 15235063971) (lf 15235063971)) (lf 68723839311931) (lf 186922681532436) (lf 13503516619794991923246))) (node (node (node (lf 1679533) (lf 140203773386943) (lf 1679533) (lf 1679533)) (node (lf 10994736881380318609451) (lf 138551351017536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171377) (lf 1008928926708908190)) (node (node (lf 10330428900450345598996) (lf 3162411) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106114751783085) (lf 44535120453641) (lf 1892455)) (node (node (lf 4228112411) (lf 3490139) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 7449731147) (lf 131407546245323)) (node (node (lf 10773348923201055662114) (lf 3506559) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187757) (lf 136904298930377) (lf 140203773452495))) (node (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 128657088397396) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 15101206689)) (node (node (lf 119309428072601) (lf 3522869) (lf 119309428072601) (lf 119309428072601)) (lf 417827) (lf 114912455598217) (lf 9076870068535266394278)) (node (node (lf 8191210140627843104918) (lf 3408231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 1712209) (lf 59930565189677)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 9298023808194401697964) (lf 1558295504352788506) (lf 130857454665904))) (node (node (node (lf 46731190542357) (lf 3293455) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 102814874558611) (lf 3375425) (lf 102814874558611) (lf 102814874558611)) (lf 11363446580124630417428) (lf 129206509478091) (lf 15638257893)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (lf 11584834533905444192282) (lf 5704933395) (lf 16980484325)) (node (node (lf 1384489) (lf 105565196386356) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 16980336797) (lf 139654621749478)))) (node (node (node (node (lf 145140366901257) (lf 208915598770236) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123428) (lf 136351925076026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738222010401) (lf 69825364451407)) (node (node (lf 1677910035) (lf 3277089) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 139653681234026) (lf 11745452199) (lf 11745452199)) (lf 56630151028807) (lf 128108474425541)) (node (node (lf 10805813397) (lf 3244369) (lf 10805813397) (lf 10805813397)) (lf 1396149973103722518) (lf 15906480331) (lf 9150634525732254580904)) (node (node (lf 12013887651) (lf 3375485) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 117112149942421) (lf 16040943823))) (node (node (node (lf 647215) (lf 140203706269886) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305118384) (lf 1843297)) (node (node (lf 101715094462613) (lf 3309867) (lf 101715094462613) (lf 101715094462613)) (lf 12953460911) (lf 12101532526851584983048) (lf 56631493189671)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (lf 31339638497305) (lf 100949364644900102929465414) (lf 131407411962059)) (node (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 1117015867454554312) (lf 16040960209))) (node (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 1785946) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 3473719) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170915) (lf 8560262142083443769540) (lf 9076870067985174806694)) (node (node (lf 53330676293663) (lf 3539303) (lf 53330676293663) (lf 53330676293663)) (lf 136901614182553) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 56628003282983) (lf 109962437656616) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 14698569883) (lf 679987))) (node (node (node (lf 10182981046451145187346) (lf 3227925) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906349229) (lf 126458870415456) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 15772442819)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (lf 101716973740181) (lf 120410416439491) (lf 16712016103)) (node (node (lf 1008894837821505688) (lf 3359091) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399648939) (lf 14698586323) (lf 16980484269)) (node (node (lf 89464347826477860678582280) (lf 119858847760436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96114251527134608856825886) (lf 16980385997) (lf 25233924152)))) (node (node (node (node (lf 13423018121) (lf 2089087) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238511067168) (lf 123710025195727)) (node (node (lf 10201784466) (lf 3178789) (lf 10201784466) (lf 10201784466)) (lf 16040452263) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 1286293) (lf 3391829) (lf 1286293) (lf 1286293)) (lf 3825639465) (lf 1679557) (lf 59930565173323)) (node (node (lf 29139809902627) (lf 3473789) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 14295802005) (lf 16040911023))) (node (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 128656283091016) (lf 129204361715875) (lf 129204361715875)) (lf 869298094524989600) (lf 1585320401457250336)) (node (node (lf 101715094462601) (lf 3244337) (lf 101715094462601) (lf 101715094462601)) (lf 12953460905) (lf 119310502125765) (lf 13208364209916567142438)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 125905692598437) (lf 1245208) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138605) (lf 1117015867454455960) (lf 15906709713))) (node (node (node (lf 14161240211) (lf 3244301) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 1917034) (lf 7315234853) (lf 7315234853)) (lf 8338874188302428700867) (lf 7181492323)) (node (node (lf 50031738724379) (lf 3440955) (lf 50031738724379) (lf 50031738724379)) (lf 837768498751226002) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 53330676293657) (lf 3457387) (lf 53330676293657) (lf 53330676293657)) (lf 1116994424494424216) (lf 123709085556937) (lf 16980484331)) (node (node (lf 96218610196643) (lf 123156577386536) (lf 96218610196643) (lf 96218610196643)) (lf 4362592303) (lf 15101288661) (lf 2023603))) (node (node (node (lf 99516339626131) (lf 3227927) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 125908377182403) (lf 57731139264581)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447573) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 14698569875) (lf 1957999)) (node (node (lf 128104447402149) (lf 128654940913716) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117039) (lf 1135030266031145164) (lf 136905775456441))))) (node (node (node (node (node (lf 141841429446674) (lf 136905708208312) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104984289445) (lf 109963645616186) (lf 128104984289445) (lf 128104984289445)) (lf 1144019871287689390) (lf 1135030265628426396)) (node (node (lf 117110136316053) (lf 3522841) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 954875284611965122) (lf 59930430971973)) (node (node (lf 2214830101) (lf 3490121) (lf 2214830101) (lf 2214830101)) (lf 828761849185206420) (lf 7315497035) (lf 136904835899593)) (node (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (lf 855786745484361882) (lf 186922681647124) (lf 69826438324271))) (node (node (node (lf 147339658756124) (lf 1720444884026638398) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831861283) (lf 126456722931776) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389105) (lf 140202699612367)) (node (node (lf 13745439023113) (lf 3424553) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605737) (lf 126457663250626) (lf 1044961022799544484)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (lf 8120705081) (lf 6376005711) (lf 13355938164705535475754)) (node (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 131407411994799))) (node (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 123159530176596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 123710025113761)) (node (node (lf 101715094446217) (lf 3424565) (lf 101715094446217) (lf 101715094446217)) (lf 3557187619) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 12819095703) (lf 3506533) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 16040714439) (lf 1941613)) (node (node (lf 1026919682362613922) (lf 128653061865496) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100905971885) (lf 1558297154224275530) (lf 130857723297968))) (node (node (node (lf 46731190509587) (lf 3211535) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 46734412161093) (lf 15504023779)) (node (node (lf 87421711769747) (lf 3162431) (lf 87421711769747) (lf 87421711769747)) (lf 33538661720085) (lf 12175256455500821782594) (lf 66527500738601)) (node (node (lf 123705863954585) (lf 3309933) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455804051498) (lf 1728595) (lf 130307900350637)) (node (node (lf 126455112851618) (lf 138549740404776) (lf 126455112851618) (lf 126455112851618)) (lf 4228341807) (lf 16980336853) (lf 17114800375)))) (node (node (node (node (lf 13020446866) (lf 25502392428) (lf 13020446866) (lf 13020446866)) (node (lf 128105521225897) (lf 125356808634426) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 53332690034719)) (node (node (lf 954862087519248530) (lf 3277083) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 1026937276964864197) (lf 13134568226422340206628)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (lf 1396149973103820838) (lf 14027432139) (lf 16712016041)) (node (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 119311307530437) (lf 13503584176538449985582))) (node (node (node (lf 13691617436) (lf 140204243271902) (lf 13691617436) (lf 13691617436)) (node (lf 96218878664867) (lf 139650862661696) (lf 96218878664867) (lf 96218878664867)) (lf 106115557171361) (lf 1144037465621479582)) (node (node (lf 10330428896601853558792) (lf 3195179) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11879702701) (lf 57729796874309) (lf 61029942616163)) (node (node (lf 6375596059) (lf 3277151) (lf 6375596059) (lf 6375596059)) (lf 35737953542185) (lf 6375989319) (lf 131407546245291)) (node (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 123709622395033) (lf 140203773452463))) (node (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 136353669906516) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 123709622460577)) (node (node (lf 6789122479188201341064) (lf 3359031) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 128107668906181) (lf 8781695141208057757862)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 2751782947) (lf 98967321215016) (lf 2751782947) (lf 2751782947)) (lf 9298023808194401697948) (lf 14967070923) (lf 129757943038128))) (node (node (node (lf 46732801155093) (lf 3326223) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 11953868503918762827842) (lf 15772475619)) (node (node (lf 120407060603027) (lf 3408193) (lf 120407060603027) (lf 120407060603027)) (lf 11363464594523139899412) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 123708011454621) (lf 3309935) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559987) (lf 6107586627) (lf 15906676941)) (node (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 15101239501) (lf 2039929)))) (node (node (node (node (lf 145140367032329) (lf 208915598770236) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560081976655523119240) (lf 138550948364346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 69825364451359)) (node (node (lf 2080579607) (lf 3391779) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 1468216364308684866) (lf 130307497681061)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (lf 1396149972701069334) (lf 14027432133) (lf 1925227)) (node (node (lf 15235113123) (lf 3391869) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 14564368581) (lf 16040943791))) (node (node (node (lf 148439304618014) (lf 1148553160883421374) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305118368) (lf 193520556818512)) (node (node (lf 119307280507029) (lf 3457325) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766697) (lf 12101532530700077023240) (lf 13208364209916567371846)) (node (node (lf 86441664369572614550798358) (lf 3408225) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279119913) (lf 14027448523) (lf 131407411962027)) (node (node (lf 125905692565667) (lf 105563317338136) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021045) (lf 1008925627771322520) (lf 16040960177))) (node (node (node (lf 12013723795) (lf 3227913) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 1835104) (lf 4094042157) (lf 4094042157)) (lf 14161600707) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170899) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 35736342732825) (lf 3359083) (lf 35736342732825) (lf 35736342732825)) (lf 864792845361676440) (lf 14027448525) (lf 13429720636300764741676)) (node (node (lf 6912548903) (lf 116559507521576) (lf 6912548903) (lf 6912548903)) (lf 1564735) (lf 14698504347) (lf 203416228479026))) (node (node (node (lf 10182981059645553156114) (lf 3277077) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8707709976289488486564) (lf 128657893703776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 15772442787)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (lf 103915996995733) (lf 129206509461699) (lf 15638257865)) (node (node (lf 1008911880453079196) (lf 3391859) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911276715) (lf 14295916739) (lf 139104127590605)) (node (node (lf 89464347826477860678565896) (lf 123157382692916) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405487) (lf 16980385949) (lf 206716307046456)))) (node (node (node (node (lf 13423149193) (lf 69826438225983) (lf 13423149193) (lf 13423149193)) (node (lf 1400875) (lf 1572928) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 140202833862875)) (node (node (lf 10604445847) (lf 3227941) (lf 10604445847) (lf 10604445847)) (lf 16040583343) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 1548445) (lf 3424597) (lf 1548445) (lf 1548445)) (lf 3825639449) (lf 15906480325) (lf 59930564976683)) (node (node (lf 55528088969251) (lf 3506557) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 972894631594852500) (lf 17114718415))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 193520556703776)) (node (node (lf 119309428007063) (lf 3260721) (lf 119309428007063) (lf 119309428007063)) (lf 864788446912544936) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138589) (lf 1794139) (lf 15906709681))) (node (node (node (lf 7748434236364146507923) (lf 3260685) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 2031736) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3522875) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 1663051) (lf 66527500755017)) (node (node (lf 10625612834976808796184) (lf 3506539) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1116998273120665752) (lf 14027432137) (lf 15906726093)) (node (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 4362592287) (lf 15101288653) (lf 1859795))) (node (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 57731139264549)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 1053955576194228418) (lf 128108608430249)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 981901281160872082) (lf 69826438324327)) (node (node (lf 101716705222823) (lf 136351522422836) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117023) (lf 1008926177527169180) (lf 136905775325369))))))
set_option maxRecDepth 524288 in
private def p2438535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2202652c2cb0fad328e1c4830299430c3c5a888d2907b264c41e4c9f82b62b4e5698036993b0b0c1884c9b8e561c9c28384e699331d2455c4c978efe306a64ac15507be1072035c06b05d5324e1c5841899230ccc162838b05d1323e3a38b3890b321640134c8d86721fd2645c39d06663226640881295632ac44c34c8780de161a41dc6e508d61a3241cc83b107132161eb83890871320e4c6884d0b0d32064cd88499092261c3fa4c7f873a204a63ec06f05d531ee235868d128a161263cc0370f1a21b4498896e98ef088411385c90b8e037407084e509c22b2a484c99112110f3e227851109190f361e78029079931d663985f916f531ce40d8c718bf62f02637c6550cae2a2c3c88a9098db204c635c99510a2268c55d4bdf8ac22f7a5bdc3c516f531a628d85170d45319e3ce81e30d9931962fa8b9f103617dc5bd4c638a2613f2630c521005e17dc3bd4c5f8a3a121a62eca330b5a295a62dc51d091931663ce87cc98af313462ac77915c1314e33386a698a33134627c77515c1313640d83c315c1312e00880b29893311c51d86e913c1311e36d86dd13a9311609d814708712b862f68ae098871e7c2ac87cc988316bc3284c3f87820c1261ec49d0d952c6e3ce8b1a98771bdc3664c3982322f0261bc4770d4d30d619987f498672bfc3f84c31853a086a617c7cf185b0a4c3e24c2b856e0872614c9851545309e4d48bbb0fe124164b98904984b1d1c3514c238f321b32610c1cd061d307e5b88984983b09c40174c1b87c2208a60cc653039a1b3260bc34d100d30561a6880498270c644024c11901e303e5b18994981b1e4c5864c0b9336203a604c9a5127d301e1f08824980b09c41834c03967e24fa600c1bf0e0a1a925ffc775078e206a5fec6690fc92fee0df87050cd21d6c3524bc98a4e2f225fcc343175d2fde1a18b8697eb0b4c1d5830290df0d0c15e8432908b00dc422886e97e70e4c1b44bf18fc21cfa48ec91d133224da5f7c78910412fb607c838697d71dbc01748ab909e22aa453c989114d2fa65b1893e97cf2f744094be596f22cea5f1c4830d452f863b987ce97bf1dbc3e74bc18ee62f025eecaaf118d2f6e557891e97b3195435d4bd78a8e1f325eac7ad105d2f4e5b1893497a30a6c01f4bcf909224e25e6c6f510052f2e46288ee979314a44104bc791c20ea25e2c347100d23164cc88c497871b7c3fb4941933225025e0c775005d221649e888496a32d444114bbf8e1a200a5dec4830d4d1afe3bf86be91db233c4d288ec977721244c34889932222225dcc987131223c25b7c71316dd2ede0a5840a976b2094299882297670b4c1c04bb1806e0394433888b9326222a5d7c2bd08752eb61db838097571e7c5d4c55b0f952e9e242802e974b0e3440948a9919207cc425c84b11512e8e3eb88c3134a25d25d0c4f90bb52e7e3bc802e973b1bf45cdc35110092e663cc8830972f26145cac999132d2e4e4c28847908e265c4094b9196c6230a5c7c3fb15792e36423894c971718344124b4b969607ca5c4c3b710352e1e15e843c970b1df43664b8389f6176a466c84f11992e061a88b7f857a086a5bec9850fe92dee1e1802e909b21344914b798b1225164a2897312412dde1768b7592462dce49e88ca9207240c5b8c99912392dbe1a5880896db2bbc4644b6b8eda206a5b4c343037e08525b3c82316cb260c5b1c9a513452d8659f898296bf125435b4b5d8b46200a5adc9a310a22d664c187f491b3214446c4b4b969622a25abc6ef1005241e426890696ab1d8c40d4b538b4e200a5a8c98913512d3e1a3880491ff260447f4b4d8cba1f5a5a5c84b1693262c3fb4b4790a2260c3fb4b458fee2bf657e88c4916725b44594b43858a0e4c1744b4185860c740eb82ed0d76230c59fc9a512952cf628e802e967711ac3484b398caa1a3a59bc7e70b62201a59ac30916670efc598c3bd005d2cbe2b487d6965b0b0c4d189a910a2212446188ed11a60bac20c80a506212cae13d822896531a9c352851f0ee200ba593c6a70d4a147c2434b258a8e2c3a591c7af1643151c01f4b1f84821d1258ec1df0dfa1b4258dc79b007d2c663c88744962f1fa43f24b158cae1d243924b138cae1d2455c8725162326544abc9a512ad2c3e14f803e961b1f9c4174b0b89f609040074b098a2a09a40174b07934a228a582c23107052c0e33687e496031e7c4174aff92822bf64cc898495f723544a8c97312a12be60ec81db15ef2ad40034af580c2161a579c19b0d51015e02b87e495e30fe41c04aef90962512576c46b0b092bae0eb830e95d3148439e4ae787021f744184ae58fb21cf2571c847123a161a564c00703522b22570c5eb005d2b7e1dd876895bb0b6456dc2db001d2b6639f874504ea2b5e28a802e95ab07340cd819895a7219c568c027107f20fc42d48399072001a567c67509f61d0a566c0711597001c564c0271072264442c4ac7861e2b164c18ac3934a233a55fcabf10c92b064848abf9322244a3b4c76b0ed200ba55ec2d307560e0255dc3eb10452ae61ce8810956f13d422e4ab5806e20f44c988669567219c01b4ab1901e2abe424899a955b25d44d289829557114c227873c9553077c3684aa783620c1a552c0870b3d2a8e19387f4954306fc3534a9f953a2a7c1958327037e274a54fc31906062a76190832713d9) (q (ReplayFast.packedGroup 6 0x34ba6d6c6551b59387e3348e1e8d7f197435f4de986aa37a25ccc7eb17312e6e3848b9a9bbb0d546ee4bad85a62eb2604c6dd1811319e3398c66963319bc58c4b1d8ce62c726f2c2651bc937261a38bf496570d0c6e4424d849a2caa6c3c5111b0d395e38488089cab06c40dd82449ca7057419884189ca3047c3038e4f805a0f52726c01901ad2d3627c874292ef26644bb8b4c9c971d7440d4e498762391e61c843c9c8b05ac21e4e438a9214ec3e64e418f8e14f43e74e3f89f2152a71ec7cf1c7731a42b2495d92e6257271cc9970fe938de6408cb09c6b0fc44114e3380320362718c1bd005d2e763f48b9c9c5f24242734dbd9b7a003a463c989118d25664cc89589c5b043421b4e2b8fd620c2712c7e71061219e705878510b700dc433899310b638944074e298a6e389e28785649c4b1d443a780269c4708c41504e2189021aaa70fc7650e7a14443514997932e261270ec1450701386e3cb8e198f2a00fa61ccc391035385e11c802e9c2b1d7c3b0802e9c2708e41bf486590ca00da708c4ed0e79383e13482449c1b053c31f4e0b874a204a704c28b05120c3a703c3f31c0b184c4124e0387e22b4a6e6cdcd0d55380601f8dfd95ba37f26ffc18906fd37f6079838090c3009c49888609bf71f4434640f381e6003a6fcc64f0f9d146e3e3851b0f9937de3f388049beb04fc21d4df382de10e26f8c655149120f641e8006907f009c41f88ba97e32fc41bf4def84fe09f41874ded87120dfa47cc99311f137ae1d8881a9bd31c4c2d9880a9bcf0144087808e9bcb06240e44de38032033a6f0c191031e0dfa6efc7e10cd219b4122837e9bbb00642d980d6932f26644cb88109bb716cc4044dd984ca0dfa6ebc77d106d37560ec86610d71374e3bf8820957f154c55f80369ab318346ac4dd184820dfa6e7c2d306fd37360cd82e89b9711dc3514dc9837e2fd26e3c139021a05d26e2c16901ee05326e1cb610fe1370638488049b7f158c3e64dbd81da0e026ddc4810d4535be1c3837f02222b625f5c77117d5339e02e8ce688130b2c1f58368880f102401c840696a3266c49c8d6f1025253e5a8894e9b73128429c85470f9136de14c82449b6b17ec2fc802e9b6717d42fb802e9b6318345e74daf805600b41e54dad8db21fcc5b086ba9b570c1c181811b011936a6509838d1451369e28d856498f7195463d4da58646368e1658da187b20c3a6cfc70f19b136764bb87d69b3706cc3524d998f42365e20088309b2b0acc3d087cc9b2719cc6c8c29b03c92bb62b48aec9b1f1c043554d8d84da0f2a597c46b165e1a34577897a96db069c5b68c089b17002c0068d5a9b13195432b8a8890cb26444324b6d96da0ba26c3c44f09fd361635b8c030d1925ae4c8896a9b070b141744d818b0a25143484d7f95f60c3a6bec7e7100535ee3a4880e9af31d1c4074d77871220526bac7910d95247e4c4891e9ae71e8c417493b927624f44d68c06928726244a14d679ace26aa6b8c3e11ad70b0c63f831b1ad5341e32a86dd1a0d35be08486389adb19743bf8cc09ad7266c6b4c8d30621235e47a88d69acf254435b4ccb801601546654d658e760e1a6b1c05b01f535863be873e9abf0d3c2194d3782ba18fa5a3c7991a6d252e5a3894a9abb2d9441049a3934620926adc2dd0fc935666138820979b1fa45e64d5799f620826aacb970fe5354e1c48b929aa31df44114d4f85a62ff26a6cccd0ff1352e3f88c1f0b09352627e87429a8f1c0c5f14b738cce06fc37986a69247248c5b982ea9a8b117c2c24d4387b6208a6a0c3b716d534fe004800d0afd34f632b868e90d321a401b4d3b972e1fc269cc6ed0d452ad600381d3156934de3f5882e93472d1c4d14d358efa1f2a5e9cbd30c7134ce38788049a6324f449d4d2f801603e46654d2d96221c9a695c7e309f62b3c1be85da9a531d1c3524d278726204a692c73d0fc20e02691c74715612c1e640880e92eb1f5c0f98b0712e932be32a8cae9a43204c0d389a1119a0ba268fc08701b1347660788129a37203c68ccc0f1041345e31c8d159026344e5ca89369a230b0c1744d0f87ae20c266fc49119bd34260308d089a1b02041844d0b86b2021c1af4d0988be167a673cce70fc930260d38b38919f302446748518fee260c428894b1981341e0d386909a0b1cdc1c34d038e8e1a32680c15d0c7133fe03782ec971b075c3eb86b9171a25da67ec9a911a726244694cfb935233e64c4894e99ef069c1748b6d167533d64d6884d0b0933ce0378c830fed33c6337873c99df0cfc3fa4ced8eda1a92064c0c9017e017a652cca5061e25dc4cc88d099d7260c1618ce990a225d43eb4ce78012002c33c4bcf867e05743fa8639130f2f3c4c34ce58712204a178c1a705e1338e37587f699c31df43e44cdf8efa1ada66ec6e518662cea66dc3210fed33661a5880499af26143fb4cd598661a3a669caff0d1d334636c8aad8fae2ab43fb4ccf8fea33364c188511346301a665c4ff0bb533261ed8b8a91e71064427c84f11e5331e3bf86b6998b0b2c1884cc38efa33060eb86b8955f2abc4a14cbf8db21fc265ec3270fed32ee36b87f099731dfc35c4cb7861e07bc20b4cb588d21a32659c3d9062132c63a48810995f075c35d4cad8ad615b45654cab958a0c42654c6570e9611b43464ca78dea2012440c8cf134a) (ReplayFast.packedGroup 6 0x9862b8856f01be2bda0e9ca6d03a6298453182611d2e291452f89d914aa27cc52b8569066e1fd44c28983131a2dc446f8b631a62161c2e4882500de037c7524ed99a6218da270c81b0a263b82130ca631d2e29144ec8a5513e6295c2b482c50e023b8c52e8ed914b639844d489a7135626b448f889111be34c42c385850cc6199463b85c70b9218e4038806f00d2117c003883909c21c7406f8c53112a21640cd815f071e0a9c1304ee587d63a52771c6690ec6206c351851d1dc3047c2ff4ecf83ca00340c38b2683a729b476781d314c13b7e42789ae83a7298c4f981d314ad32de38086a48a6b0d4c40541d3858a3a5c4ec8a551cc226a44d589af118e234c42781d3196e287a0e9c8d3058a3a9c52e85350ae215bc76f8a5b0cce1bbc3f48803100a3b0c2d38319137a0fac188830f1466025c0e681cf03a53b7e16283eb063a2baa29ac8d31db2224452d86530cc6199437787e91006201476185a7063226f451983eb06220c3c04b8095039a074e0e988410d9a1b44434877d0922138c2a785349dbb21d44464edb87d60c4276cc65d0efe23d44d388209daf151c2504ed58cce1bbc3f486ca9d9f27cc5318e9714be3b3c4ec4ed38eda1a8a768c57708fa1172767c3371d9b1fd4759ceb313053b2e33386a29d4714e42b24a6d94da296265bc3db065e0e2c65b8d8294db18ac1b08ea314d93b261f783ed15a53b1e4b98afd18693a8e2c08e9714c629844ec8a5513e6295c75181a7058a287c7538a5d0cae39844d489ad118e234c4488d310ae215bc1f5831d061e0c446c182ed039e0e4441c887100ea029431c4ec580ea001c43b4ec18fd23b02070c0e115953b0e2d58c129d831bec4014ea78bf617e43b48e9b96f6206a536ca6d07ae3a6c7538a0a9d630b0c47a4ea79d4e29645228a5f13b229544f98337034e15a43fa8ea913093a9e52c8a450fce0f5c4ec8a5513e62c340d38569058a3ac44688ec112363a9c6744ec18b0e1614037846b137a28cc2d9880710060c6437d8aeb14b53af616588f49d373a5c5058ebd14c620944d48bbb1d36297a75fc2c511e93af65228e9714b2298c4ec8a5513e620940d385691d62269a609c353100d29b65368c131d771f9c4194c139826282a080c125009604040714c1393e629146098a589d4b0fb41ed8ea49d672d8c7304eaf90fa21a2609c2c51d2e29542b48eb313d23abc5b888f50b0a1954235868513c2275475487e90df6304a75cce611d6f23d44d34eb39d2e3aca75ac15f10862252759c1a70ad2298c7578eb1858a2dc447a8ea90b0a195418c846b14b628cc3f486fb10093abe4d38e609d530b145b888c511ea0bb46c186590cb601c4034838f1d3b20e442c8b8d88da1612536ce9d106a1df47548a4f13ca2a0c5368a1513fe15a416288330fd62a2c32a86dd17193ab632a88f49d5723d432a8a5a9d533a745228a0b13e60b1475489851d353aa641a8a550ad223d452c8ea78caa195c52e87a314b53a7652f8a0b14c63a5c74e4ea58ad218dc31c8bc910be22540af8101020e17242c3891f12553a8e1ed897317222092750c88b15653a7e74f833d0666273a74fc9d3066e27b274ece6113522eec74dc7f51d330cac19089ce92e70e2c4b94e9794c6295c3068a549d2b0b2c1874e9384661d02748c53b0a8a136a747c3d91d1b0e3420b4e8b848235ba744c4c9099e1f22743c089077e0c12742c32d065626c2741c14501f93a0609f81749cff2fac01784850d5139f60f186d49cf7090470a873e9cf3385439e4e77807a150473ac745127a090a739c6f70d9539c60a4809e9cdf15142534cb98cba32e2732ce611cc939ae7358e6d952a1d245434e6b952a398c5434e699b12399e3a4868c9ccb301c5024e638cae1a32730c3eb104932be54389e9195e2a3a72fc0390c6118be33b82d50fc918ae317803b0c5539762bb86750fc9396e0a480a09cb319c43654d9d85aa1f940c683029b0b0c1418582d503892db6191832513612c7630189a5823a167a4ccc2d70af21f924bfc5e512fd264e131873e9323021c069497d80120b5c4be49898d5224b60c4892c9303069c5a1497f8b9e17a449e802e92fb02044bdc307060a09c40e249798df620224b9c2c5065e069c174496d89f611724b1c707101124f639e82690e8924c60ae833b083d24b613281c292530b2c1ec832303ae0c3c4768416924f069459c49198dba2db2475c7e91639009e4758026806f24c401b485f92da217a421c96d1085001e4b68006921b25b448648bf92da22fa420c9811081227e4c0889e90fb260443e4875930221d242bc98110ad24464c989629217264c48548af932622ba439c99310e5239e4c888e6915b26444564879932221e2448c989112121ae4c4886a91eb26646ce41859332061246fc9991251236e4cc88da916f2694493486391ea218a44dc8f511bd221e47a8886913324f4496453592e614d2130c97304c11f5e4bf87d6912f25f43eb489192f21f5a436c97b0fad15ce48c85728a6b244429a4261916e09820c2c897030921ae44c818490c7226c0c24137912204da01bc86d006d217e4358036804f218c013485d90ba009a421c85f004d001e4218006908321040034b1f8cee2c7a596c31f165933de3748cf699cf19546c24c7b8db631ea02dc05b19cd332e2be8cca99e70ce46794d2f8afa))) (q (q (ReplayFast.packedGroup 6 0x1cf27bbc10f00a2022a7bac3eb1ee71b840eb87f3158a3a521c8c7630d5101ae162839100d53bf61628efc84a70e54408825306cd3dc61f783ed15653dbe3aa89269db70b2c76d4f6d87b63d9a031c06313e53dae41283ed07de204c40786371dde0e542858ad29ed31b840eb8ac7958e1fca7b3c38d1ec7057420c406380c6298a0acc3eb1ec5018e52b806302b20fac7b18a549ecb046406c4f638c1a349c60788249e5b04ac02580e480c7018c5314bb18262049c05842858caa1b7434840638b7e056403189dd07d60c7416283931a5229e4693899b132a231c46c8b6305d60da44118825176a040c0228285025e2ec2694cc811a4d018e694815907d6018c4ec4f19863e26c2031c31d00c60b141c98f1880c716fc16283931a4e266c4ca88c711b22d8c1758369104a011430980e5111a21d403180749e33382c4cd8995118e236479640638c22184c16283931a4e266c4ca88c711b22d8c175836906ce208c0318f189ec32b447778ab29ebf0aec3e74f5d8b5626f27adc4f30ac93ace24186aa9b07360c759819d15953d665d189809eab223c0724d2994c605641f58f5514ad0a1616283930f0e1e2c1428a7714ea0d9c33786f511ba226c46389a11b062604408819b1a5229ca7abc88910b11c8e391822a9eab349c4ca8b63104a1844309882307260b1446c8367050a0da44cd88c7123e16fc7a9885f1566223c072807105de161c0bf8f209ea715b403485869ea3195467b4eef8c223bba0acc15913e53d3e3f486d49e9b01b40594c5598aa206a033c86515663c84641858508da119442c806710793d2e4858ab282b3056452b4f498efe29da7a3c845126618627a2c7030f8d05660ac8a609e87321c790c56b0ada20f2465c8cb109a23245778ea89e3f19a435241d3831e090a0accf2102b2074a626c5ed0ed231320acc15914c53bf61c58bca84f716cc77e415984f6056478f89e518a23a7a78fc15904f63c7a79bc46b0b11056662881589d5311ac37485850fa22cea45fc281051207c2459c44711e9056613d85bf117e22cc0ac86130c223cdc51587f5130a2aec40f8ea91e863d12754c8c512820b140d386e70b063aa27a2c7f5130a231479888db058a206c1c4836906ce3c647a0c56d00d2320a79fcbbb11b93cde2df827b117e0564309861107b622cc41182c507162f2c1628f3711862b0c46c83111d5e012c1b44f37858a3cc417580691d5e3cdc4684eaf8622382475780989e6f236c1b48f1906cd3cd62c2865308be1aa20acc5bf11660b1441283ef07da0f6c51587f5130a26344628d311e623acc31c8f3502be313c0ac4f3591262194777cbc90c6d056603782ed033a0562459c9a9177622cc3fa8a2a916726a44638eb31e620b144d7884f134e236c1ed838b1e6a105c1b483671b060bac152817f00d20394446888f108222cc79b822a917f0b142df89e513a60f6c1c588bf0fea208c41289850c26184446288db1e620bac1b4836700d23c6213dc9d9063a31444ec827b1e823bbc304881f189e0d843be82c510360e246d785ed1b060f2c461826d04ce23641b480db1e7e29643e387cb0dea1c342b285370bb61d042b38d8919d13bbe4ec8f41189e3bba349c46b0d253bbe3be836110360e242f68d830796232c1368d311dde18da7a0cc51034e3d047a1c76d14b13d061b0881b0bda0f2c40d826d034e1df452c8f3f8e021f1a0acc81b071201bc17588cb109a34c4643858d0c7218dc78381590a12216279ec65714b93bf6383880284f72aec77e86110c2631444d488c71e6216fc13d8a1e9dfb3bf44108c4f07de269c46d89a911a60b1440d838906d204ac1884efd87d616fc4ec88211352269c46d89af109e3bf44638f31058a3cf41c482eb06d201a403780e51112224c0af8bd29e7b313c40d4f3b8b663b0277ec8c711a63bf279cc70110093cde2b5866311212f2e0378e5317960baa799c677046e1cfa45fc9af109e269c46d89a9118e0e2c1ed85bf1b063cd479988be9e6b0e2c0aa84189e670e3c16281a9049e277c1b38c5707b6274a45fc9a9118e3cc44d7884f134e236c16283db071609ec20b836905d600d402280e5111e22fc1544f31858a0e44750c07105d509ee4d7884f134e236c4d488c7058a0f6c1c5836906ce0bac20b804501ca09ec7504f2183a63c845304f2f827e10e2796c2eb02060da2795c7270a0e1caa771c6a70d46061c7714f238cce1d6c7914f298cd21d9c3544f27802212e2792c6671e471bb43524f218bce2912780c1a70caa30243c58f009e3f0cdc1978c5114553c760d386e7168a360a78dc1a70d253c661428bb09e2f314450e4f158ed2206a641cc830fe93c4e32f866115ed3c463c388229d3b1b9c3f9898516e2231447a8f0f05da196432d807100d23a72787c3371d670b14759458385da1f442c186909e1b06740d18cac9e1711ac48f858496ef01bc5bb8c869e1314942744f078ad615b441c4f0580de26c2781c5711081268e1ed833d13453c063488ab30a1a2b4277fc759004e25a277ec3db0716105c6c181ef1d293bee0d38d089df31bac51c4d09928223143488d0905d93bde3bf8aba9deb198c779c56f11e93bc60ea81d115ed3bbe2a687ca9ddb1dfc6aecd5d0fe53bae2a886369dd3053c21c4ee78d4e1a8c771c27303853ace1c78ea583460ba2536ceb30fe1) (ReplayFast.packedGroup 6 0x18dc31c854f02122b4a886c7af07fa20c2885c2bd0f9d0a064118bb5217e0a04559510985ae19bc3ee82d5001e0b4c73a84550d961b54883c6f903c9441685c82cd1081440e01389690ead3fee3418ffa921b13a4486888ea2030b0c18d830ea1ff056c31c501789ba405c26c50fd94b63e9450550fb899e317a87cc30700a636aa7a1c06f02ba43740598f4310aa005a87bc11f02260e0a87ac5a901a143ce28884fca0830cfc820484993520c9c42450f1878e36d2877c265048543b608c8174a1d7044c07e50e986420b0c5a250e78cde1fac36a50e5860a0c241a581c4959311b42328ac8a1c7195487090df117e438a86fcb39124e437a871cef1156607c412c8ad0917f075445f86b8a1c3069486fc19f159543760d082c705d93b062d68ec0983f307c2c450db80de2de286cc5ad2111435e387880aa1ab1c3c4014bdd97ba2d0a869c66f0f4e41527e0c7a310612de6374846b16f23f02706c54d1c190a9e15381a503e112d600884b4a1a30e2c1628918a19f185c4124fc1834e3f043e98b3aa19b1dfc41150cb8a9a0a8c3e450c988c6196434844b5892612d2863d0930faa321a862c3e515a5430e2a4873ca1831ea43138836a17f049c0948824a17b2e5447750bb859223d21c8c669072142e6167856d11e9149e31f85270aa542de2308acaa06711ac819883aa16b1d1c71c50b38c4620ba858c3b706113a962b4858687330e6475250af87320ba4856c255082d42ae37c86cca15314bc35b50a7930a42965ca8c7ea1470a7c20550a1847e10041c3509f873a0f84161831b135226bc84ec8c711a6213c174830f03de0e7420b4ea187363a825dcc7f517721062649c31b07b2324a84dc465108142664128bb51e8d425e2b48c82a12b2e5c5515093873a423e037908ea1231c3c1ab508f85d6231c465c99b18fd220603788ca815f02bc4408312a11b1f64401508b86a616cc844c70d10153f060d386e91f81421e7c98810a10b3c84559508383ca1b32840c1e50da941fe3c28864a0fb0fcc1888133104941ee3a9880ea0f30114071507787e6025c1884689912e1f5c47a884d119a26142c482ed0d121fda471c60d104a17241eb80db07010ea61d4884311c541d61838421061141ce1908d28a0e3110c27350698ad241a2837c7db105d41b642188e3074d41ae3128832a0d301bc7f8506799d2260a832c3ab06fd418e1f78e04a0c310740848416a0bf0684790505d87e62aca82dc61f106541660d4839905d1415e1f88e091045415611f873ea0a70f8418750519306413e5b18c1aa09b2e544078b7111ea1a042c2468b85da1a2c2c64b45968a0ba2825c79b0d99334e37381a719a61fca824c14b028a0e0a823c6231601411606a813b0141410e15e821ca083057420c88f1177633ba44ecf07113a06aa81fc6cb207b1b443ce81e4a07719540eb8e9511a223544a0884b120a254434681f509721ae43a382a30a9a34d281cc6590cb620e2465c1a711960bb27e0c46b16760bb43e88fc09247248c2c6503786aa201a81ac1d703e140ce3e88588a063196432d8acaa05f16b45df502d81b2035409d8176a0571d7439e491d923a18e2814c3fb1065409e2368465159540966748994a04704fc0bb48178eaa0e7c40b4d3d835234f23b2c7670eca00ba810c34d203f021c182501d805600a43bd501b87120c2280cc70d09b9405e22b8539094d0f261e383c9005d2cf640d83c707922cf280ac81b0d4a047c60e50138ad2321a808c99b1021403e2b184daa01b1134253500b91ea2342804c77d0f8d401e4a686b8a00b044c1c25003945e0f6450c42838fba0e041c3826707a908a61c08267070d06061418181045140065d98385052e383a7ffc1bf0d493ff61ce832f034e250c463868f1ff71f4c1744fbd9f7a1a32564c1a1159135d63378d749ff30e8c3aa88109fef196c16388f49feb2b447f34ff3958633a4188830f0cbe025404b8af89fe30e4c1758fef96ea161a7f6c34517e93fae3388fe98ce6003a7f3c52f026a2aca7f2c311050e0c4a7f1c59f023e2e9a598ce8716613f8600c84d89ceb1f8473a4fdf8dce1fca7eec61517dd3c7619b8f1c9fb71e443664fd9890a34e27ebc61510413f5615d84389fa715a42e44fd185761f2a7e7c2ab03e13f360378c8d15fb2bf4175471b91ba26a41b3871b10453f2e4ca88b70b8d3f2644d89a09f8f213444b4c7d866231f225fc4bf089a122279bc06f1e6d2d5e3f48b569f8b115429f84a09f8717bc2444fc196ea16227dfc5a3100d3eee2fb8fba9f7b2bbc4364b9f834e07ca3bbc777173d3eee78a8fb9878636ca13ec1f703e609f41554fb7804e245a7dac7e90dea20227d9c33b1ed93ec61cb88129f5f24e45a88eeb10b1344e689880e9f5b0a0414481f49f570e544084fa983ea07cc12a82aa9f4f1d444084fa583ae3a527d1c66103a21ae27d0c44f0a2212227b1c3db1ec53e7e689863e9f3b117c7cdc5690b093e661ac80d89f2f010c04c49638b66258a7cac6a50d521c1c2434bdd97ba349a7c9cbdd05d53e462ba8e969acf1e2424a8d6717dd3e3e241859e9dfb0cc477e49798b6625e27c6c8b712693e2e32a88909f130f6c4124f878eb61a8a7c2c2670e7d3e0e3548f81925a1d0a676c6ed0cce33b2729c38b1ca53dfe33b87e49efb051402f4f7b82be217c44a4f7989be)) (q (ReplayFast.packedGroup 6 0x1f6c93a4b31a03e0c1c5988271252f047c1e8529584ea09cc1855293a17a45b2948c083068a3612581c7e10fbe1f64581928f8cd6003a70ec7690e7d2f1e0df83068a9f044c90244b782963872208c4950a9e12da12bc31d03ae1b7432a81a70d2224fc4a48b3f158622ac46691830d760c3c18988bf03e20ba417685310262095c208810b10ca2f1a946c7dd0fc21b4472c829d03c94a2e2f792898be600ba943ccfb23054a163a1873d0532090a941c09d029949f639e927d0e814a063ec88290e7949fe3c98e790e8220c493ec67724f70a5c12152798bd617b41e48f14a4ef0474182527589061a8c35389a50a4249ce139802ea4e31f9c403526f83ae1b8c35d50d786a2435a7bec7e10fbe05247be526d8a7e115427e526b801a13dc12252698bc600ba933c7e90dfa1b32932c2d9001d498e3d78836a2371b642b4911aa40b050490252618caa20ea92fc6e508d612ca92ec6f10d99496e0788384a4b31b644fd52578efe27f28fac71123e949560b88650a0f317342e3812f20f1494e38887cea4a3087c13b524f855e1f2a926c6571559492e1ff924987fa00fa923c14700bd344e3e687c70a9a1d1c6898636a317462c106c20d003549161aa8e32a4870fac1658316a483026c007523f82d200fa91ec06313d548ee4078c0f180d48e63e3923784c60afa91ac64702de48ce70a87caa4631d1c63d522f9a86303c8b6522d83be0862673c46b19cd48ae47a89a7104d346668c8d7aa45315145e8522784e20dfa912c6f50d99488e8b69221981e3e2290fcb9522d948763bf894ea4372d8c45b88251042171c145852d18f1399e32b8e66a43313e490bc4fb0941485638685630b5a42241a983510036406426d844d18b5339e36d8ce6a4271c342d684d4a4230b2c4f5520f8a2613fa659c31b19654096812880ea41b283c0d389d0a417051c20252098bb6044c07d52078052181a902c05501f5480e4f689b313d6107e192841ea40315ac0d08acca3ff0f3c2ed81130a3a181a48ec15d123a321a8fec11b07a947ee3d58830a3f3129c26c84db0a2e12328fbc019043947d600c821aa3e70a7401f51f1a12626f28f7c74923db1e4c52e51518db64542440c33511013fc62b48ff09f9b0ce47e64e6985be47b269ec7171cd11b4e3a68d3c8d9f043c01746018da61b3a2fec5fd00561802882c7d322093fc61628ff0a3db20740315069858a41a2669c33719a547ae1b08e64a1a30cbc86850938662424a1ccc32f07313f663b78fd8924f1b744934e778a9239da663c65d198d3dbe36e8f6ea2271e7488949798fd225e273ec6731cf944d633b9134a1cf1e8c87351e98fce298a768c66b1da1074e14a81d2a1df06248774c3d987a00fa8f3c07b00bd47965c987f8a3c700340e14887910e24928f0c39d1a230c6c68851df80c216328eec77d1835476e4888ab2a3b30e2487451d785b21f9264fc155193d47563068636a3a730542db51d1830e1b428e7c92d06fd33fe004808a915300444548cfea39b1c045a751cb9a7e1f928e4c393210d471e037831f05d5471618f8cfea3870e741f08b2d180d47063088beea37f021c8dec349060d2aa62508aa8a3770e4c40851b986860c0a8dbc7eb0fc9465e8cb81e4a36b0f8488051b38dda1b328d8c19103c946be0c887e4a35b061c0f251ab8fce3b0a8a8c65522a146a61aa8d32a34f06240e251a580c20c2a8d1c2410e7d265e4cb87f0a0230e747fe90109bf72dc44a08dfaa3430d242d480871c65107e1ec8f6684ff106420f827f0551467e3c9919d87f620c26fdcdfb0b09466e1618312a333196c0be868ea32f00342504c3b8fd61e6461d519585b20dfa8c9c78b10460a1c8c151919aa61fc28c7c00b0115463668e88229f6b16ac7da518ba032403426d51898a1618fa8c3c2570551461632b8cd4a307195435c50c78662431a8c0c38903360c0a8bfc33d1fbd253e1f086550dba075c4a786b8a2fb1834603517b8742204a8bcc4670b0945de3778804a2eb4134238517387ae35428b8c1b9061145be1f1878b104545164d489a7123e2e548a2858497b72f6c752516d871a20428b5c08d0611114622887e4a2d3054c31c445988b2129a8b3c259082d45963f88aff0d21458e25384d6a2c303e41c2515f8e921a3a8aec39305d5456e5ca8e0a8e33171c38c8820a2b339bc26b4d559aaa203a7dbcfb70aa5455e2d985a70121455685e841897a705745e9515388a612328a8c46b0d1a453e577899d101d45362298488a2970c7448c40598dc233ca02bc05900ad45260308c82a28f261461a514588be3096612880e8da71f64369514381ae036402780a0a2831a443e982eca27f136c80684dca27b115439e513b857a1f1a6e7c3b71b9d3f063f58fc0a27328646b68a12a26f047462f800b011944d61208742a25b0c1c181811b225944ce169830322630ecc1da802ea25f0b54336830706061a94353811b0a3e44b613a802ea257100411f87ab225320dc3ec873ea24f08fc1bf829f0e7d44963ee8381070e047c133802ea2470d2c1a6801aa24319b4354511f8a42047c0174f038ade3c0a88ec2d3203d446e30687f1130a260c4c68d591a96237c5b18d3108da11ac7e988251dde18dc096828b157d44662fb8db31782445e1dc881aa22b15a455651138df244460f086cc996b1d4c65a510f9dd6) (ReplayFast.packedGroup 6 0xc2a9a0c72712b22532632c5f718c92f0e19c8bc2a67f07543c186b89f9f07447e7533d857a1be410d533b88d625045b88ca924032cec7a9858d24021612858c2d321614ce697a8308a66f1f2c3e2828d04c61c1415f53358b0a4cce2b48a54a66311cc26b850f08b94cbe0178b3325d548b60d8922c9883158c620532d8e0a4a6a98dc5a126350b461688ce8a6571e8c41b532985ae003a993c7e1060d4c4e33381df26254c9633386cb0daa1bcc0f2532383662c9a990c1bb06154c7e33386f30d99038606e80e0a63b097c88752df8cce4b7a98dc6670de249d27e4cfc906d14c6607b803ea62f1e84418408b8b3e269404553158562084a855c79921554c4e37986d0a6230aec7408438a61f0a443e54b0f8a92052c5874f4d82ae3d32986c7cd0f8a09bc15f530b913e2172984c79910694c1e27d9284a60b0e3450f4847871a3d9c42388eea6071ea441b5301972a203a97fc34100222d2a97ec53909414bee0dc8306a5f32e5c5d252f785661f2297ac2d725e70b540074cdb8db2336a978c52125e210e421a811906a600bc134838306fe371c09c82db0bc203f2978c52104de00bc08990f707020a3416c875d04894bbe3a0873d032e090a83fc78720fd4bb61ff8830a5d7020c18252e7927a074a972c57b25c715f400752dd8772384a967c32d064e26da878d0f118e54b362d392bd8e1a35f2835c267048d3b5e0d986a69aaf1dfc6ab8cb8977b17cc70a4ba392e619545d14ad58d9a3b5c368459383721aa22c8c5930b22298c56a8a0b07d62b545058bbd130641ac0e68ac31d2941ae5de898315862d8c4c2859114c62b5450587db0ace1f7c835877d05960fac83e830f1c1223d43598a5b25961b3432b86ed14b141ae55d8a62977b164c3fa45918b22266c5dd8bbd0b261fca553c79f007d164e18c85790aee003c3f18321065a0cac4f989bd13b2021c55345918b260c642c88a6115aa282c2bc8577001e1f8c4098d27071227cc80f830303623a122c9c5930b2229842ba8a5515aa282c2bc8577001e1f6c2b387df177a204c4078d2707121d1c4f9906b07fa0ffc01f82cb0fe61e7c4c2906f11be23d430485410b8e1cf438e8a5ca0d71d1c41988310a921e848f7803f14b204fc0dc84390f761a9278ec3ff20d5164e50f85930b22298456a8eab943e308e505838d19112ef63ed87df0dae4b3c5de8c2314b5164e2bc8577001e0ccc19e89f313b206c42c9423d847a00fa638c14b0c4649222c9c7e3257916466388c75143e164452c8ad5141615e42bb800f0fc6159c3ef8db50b264b344f983330716206c133827103322ef41628f1d0fe627644c281df1d554b363f181b5078e0c2295ec319067e0c1c04389bc8b2315e42bb800f0b2206dc6da45918eda1f7c2c84e838f5e20c22c8c5910d5137b63c38ad295ab4b344c2898316c637b452c8ad51d060e245ca92dd23b3204c5304e8394c615e42bb800f0aea1f8c3ed87df1d0647641bf8189046a39fa8ecc3d710461df48ec8385028603f2741ca6300523a0c1eb882525163e428ecc241031e297486692e29d071f8c7414dd78efe296a56acded14b215e42bb800f0aea1f8c8ec8ad525ce00bc6eb8e8382260e026ebcded14b247643f185750af215dc0078ad525ce00bc966898307ae100c1fd8401007e287c3cf92bd158615e42bb800f0fc61f6c2b387df1bae09040c78a5d1d0627cc1618ce90cba4b8e8d98a5a9d071f8c04483089baf0e140cc810f039a4baa56acded14b2476496689831586261446285790aee003c3f187df071244c44f98dd707ae0dc41fd8a1f1a222b548804dd79bda29648ec92cd131625442bc85770aea1f8c3ed87df023e003c5f5802f25c606dc1338a5d0d4a3c940cc83870dae296c0e68e830cba375c35c51d98af215dc00785750fc61f7c015802d1fb239fc52d819b031206e496792e523b227ca975c30925d344044f952e7805208d4972c37f070a100c07e52e384821cfc89a87a909f94b861d783ad005d4b7e3788c3ca5a30eec1dc802e9bdb37b42ba92d1259a260c5b18985172a15e43f192dd14c2204c1c490eaa5bb298c2ba8c752232287c96dce97180d37b66f68a6125b331cc96bc3b91b6937b696892cd130a2e542bc8577001e15d43f192d70f3e1e848f7803f1022100c6f652d78fbe35ec52e873f0ebe2c7c27e854120dd4b566bd8a60a5a70c0c6858308a5a315e42bb800f046a4b344c28b9525a236d453052d18af215dc00782411af62972696c65719621d246964bbda59e296c36b85790aee003c3ef818703be276437386eb14b22ef451952cda59a1fd2967c6d70af215dc00787df0dbe1b8436c8a3313b229640d98bbca59b0c844f98319064e0cb450f89bd07564472965c823176a31e28b3c25f22cd42b612d90aca5930c8c16681cf20a54b1e18c83071d314b163cb803ea5874b0c4ef86e114fd4b0e36c86e713c14b0654286e713cd4afe12f906ca1d70e14875837ea57b00240c4838521d7050c87552bba0ce1fd295cc56b0ada2be295bc6d903522ce412f82e8a56b1bdc3cd849d0c014ace32a86d90d194ac63ae8740a55f17a42f2802ea55b021c598515f8cae457a955c27103914aa6338800ea54f19b400752a58792206c951c27306114a86313929f8c5200fa94ec74922a14a6e0df8fff0d4e147c89652998fb2)))) (q (q (ReplayFast.packedGroup 6 0x4f8600584fb28812d969f0944716c94ea630e86412751511e0a58ce3081a18c414f82910c821f2a9f0cb6502964f82a21d3db274d2d965b2800b0af651229efca4d27be294aa1dcbbb26ad248e5278a1513ca27244ff806f066a0b1449153dfa19a292a7d2c11d023e0c22671c03b28752d967d294210b3a4c3c24185dd0aea1a7c28e83d70e0a1bb43808b65080e504483a942f05aa4f7a5b2c0631426284450a89d1143227ac503877f066e208c5b28ce2a8672ccc9a14fa5a61e50842ba943f0bce4abc2ce85e90bba1a7c1eb86d70e0a1bb4380943327b614f43e1803d0a6e20bc20285db0fba03ec83a8009049209dc1c48a5f1d323e947b95433a55e15d4a1983fd288e510aa19c575287e4e9c2025421a61e507e3818c5e885310a43284fa590263e944cd53dfa7de176a987d3df261e052c2e79415283e509c555541fa7be4c3c2e794150296507c957851d0912132c0a5840d029620b47e88404a83f147462d9153001a5082987d3df283e132ca198475261e51625a6c237007e19dc5a654598bba15d438686f70e221fb4a2e8797081a050c2ed873528b2516aa2ec4070bba4abc799938d001e25f4a2dc063141551664cc862f001d515e1c9838d13d950f602f800ea61f4f7ca0f84cb09a2133c28e8793155612342ce85e7255e3ccc7e88793161a1bdc38883d70dae4c3c202920b027a03441af800f12fa5154a1e8f72a8ab3a7c5b68a2aa87b3e944cd943d28a31fcc4c18ac328114c3e3c9930e9ee7285c5468a971ee6279aa1eca15174a28aaa18ca0f174a28927d2c8d317761fcc50a89e51f4a2a2aa0fc51d28a2123a9efd4310bba4f7ca0f814b2879514e5998304a83f50c49ef8575283e50fc20654518aea3e84a288488a30b018c5098a0f142e28549068749230951460059440a83f50c42ee803d27b64f7c957829f1fa2101a9efd4310bba507c31393db27bd513e3868488a89b03441ab544b8ca61b549b3541fa86215d4a0f800b2893113ca20541fa86215d4a1f92af0a3a1224265941f28861014a23c79f1fa151168208a83142a2a4454b874927d22bbc69e50418fe226145ca881314f628b482089caa88750fc01f5441a85e176aa1fc03b028650e66c385daa86314741e78c5b22a6002c2bd942f286217842ed814b287250f6318943b807a1032a1cc57b001a002c415943790360f246ad54318a3a123c62d93cd079e0f5c22f86d7286250cc38693d4a86b0b2c7de5433879e316c005942f0af6176aa18c00b285e15ec2ed93df829620b431393dea85f044c0a180faa85b11dc007542ba2620c22a14c7930e7d509e2a4803ea84b098c3e554238296508673b803ea83f132c9d3541d92862eec34887f328370cb44e1541995061a44a0bc94126b1505614f8e9324f9504e07c800ea8232ccc686c2d71a19503e5498a8d1ada279a9e1ca5f2786209289cca1122722742a06c511089e121aa05c511089e4e82a04d0fd13b1501e313803ea80b28544ff82c506d1500e77e89caa8032d8c9ffc82514c54ff6162838b06d14fee0318a18a7f30e2c7e653f79452433451353f58c62003c2a4853b08f24fce7e8802ea7a718249e953f18efe209a9e9c45f27a54fbe227800ea41b48344f55257a4ae27ea9f6ccfd104d4fae22684a0a7d3262c4ce87f122da28aa9f3ca9327cb1dfc54653e3a7b61f2a9f0c627105a187c9ed93dfa61e00fa9eec34906094f6e26585170ac94f660e38276a7af2a7418d8a2aa7570c9c50e538fa75639ac41289a917761fcc9c753d58c124f4e9c288251352269c5dd8b950fe22a0c5488d7b152d4e9602893a4a7a31a345778a0b133a45b2735ce6b15354f3e50b8a01145a25cc4f353cd8996145c24753cba2ca4ee29e4ca25073a27e29e3ca87140627a45478a2f1cda0b0c18e839d12314f160da8276a78726a45dd9390a78315943e553bf847606629dec4012777100c01f53b3a59e1fca9c1ca9b150e4e0c9d953b993be29fc54093b7a19a4ed667d8d6ca76727a48bf8a2ea763018c9c88a14a75f0a7c14b873ea75b27a454c8a03066e27a45478f6915314e269c48a98a75724fc5778b63131620943f98a98a75300fc9d3c291053e1f2a9d2c10f01f5091e0148246a747018c50b4bf3858a2fca9d0c703090d4e7e60f87f0a73b197435c539b949a197452553998fe22a429cbc943272629629cac03d0076102a9c9d3670d2234f44fe81a713c54e4674c87f2a71f2a445418e67152d4e3621387caa7170d1480f538995222a0c5458a97219a2fa469e5387a19a296a9c2ca9915361fc49c1caff1cd54e06540877f14fd4dfe74f87f8a6ef4ddc501537d8fe22a0a9b9d37315354dee8b28a84a6f345945435377953227a454381a722c94dd615f87caa6e72a644f48a871cda334c501537183ae355a9b7c34b06054db65428a8d13ce280412bc2c304ad4dae3398b16a6d307a40cc53679b122a0432e8a7ea6cb309c41253638fda1f929b0c30306120d24046535f8cae45929aec33326b70b0c7b45359930a4d5e3f88a5e97ab1fac5ea535589923fce28b84869e273fcc67483f11e254d4e28592bea6a300bc2798e78a69f0b4c39f875f1c2a496e898925a8283051c0a08386a69b0a6c205534b828201540505349834e0cbc0f9494b8db2252c8c1534785b60e1a9a2c3e707d22aca9a1c1bf0686) (q (ReplayFast.packedGroup 6 0x35ea5a4ca991cd62734577832d169151ee742947b0fe151fe50b8a8d1dee2a4aa13d427141d51f616583eb08122aec83e8253176a0e5c7048ad2a84f399c5094fdfa7ea3f7a9c4ca0f07b628927efd37d08be1b5c8ff92030dee1c4496393850fda4e24a3e9185010e3f7c3f09426a8fb3a149d9947b9316260c4a88ac3227251e61f59408a8ef285c1ed8a2ca713285451583db271151d650983db145151ce50a83eb27114df65a6937d0fb620cca38d317254151be0d38a00a6fb4df4a32c5e718b54df690184cb27ea1c445a6937d28ca4a84a33c7a1056a1f2aa32c71109a247fc419883508fe1f743d0879f0f76361c2ce85db2696519401f8139087643d41ae546596664e2c6e38438a7eb177462d537d97321b5c9fa86290c4e4fa4963845f0fba4df462d542793324bca9fad2c708be1b5c8ff88330fba4df62ce8fdea58f285c54b89e7145a0cac1ec8f729fbf4d9c87d899b12862eec9be8d3d0d222a444f1819b258e3f7a9f4d317007d4ede3a48d3d26b72bbc4c593e90fe22852901c51d091143eea1888131af636a25b2d20313ed2d365a6870116ca2d34a13857b28ca4abc2ce85dd280e3cf4226844f001a1c3c9ad90fb08160eb49db93c3038e4f561a38304a76f51949578b65169a509c2bd94071e7a113c226935b0bba43ec20585e9001a002c9fa93d486df4f0c1b7535b88024d6c9db8b0d0a7a00faa32cb4d0a3a513e386848ea87f18742a55427969a506628e93a8a7870b4ca3753a98e02513a5a6cb65169a386688b8ae0969b386434f8b65169a15eca038f3d089a113c28e93c30bc600bc9d493d58af6176c1bd837304ee1f0c9ea53c39c321bb428e8b65169a113c226857b280e3cf423e94190e0a1a7c1eb86d70c0e03c408e85db285618249e193aca83b4e4452f54198af610049ad803f0a76156c2ed81130c0d501e229844f0af61d0c9d78aab06f6176c0a59426a76f1004a034e19969a114c2278b651c324abc9e58b4d1c3211d495785e70b2e16742f485dd08a61134227857b16ca0f5c22f86d71e7a5064a0e93d3276d50e619089f8a83b38642f3845f16ca2d34227844d0bba17a42ce8597255e11d42bd8f3d2832114c00683d70dae1be4a0e83f7075a0aec01f81e50f361b549e987dd0bb6152c1bd854d04ee066c0e38a5f27161fc44c5890528724d7c52c543993c628f479389c6a83b43ec20554198af6002c36b840107f64d6c01f817701421f0c29d8bd50bb61c549b3837b06e609dc0cd820b03760344a0c937ba6f650748b2899b26f3289463f89f89c332d34229844f16ca38645709379279708e43a153799c322d94570851d091e1c4437b93cd169a1134227857b08be3cf462883b926b61b5c20583d7052e0a4413b819b26f22a0c54c8a9113ca2a2c90e8a2aa6f34d9c9e593789c33147424786f716ca2d34227844d279a4d6c229857b1c324ede9db85daa7ab09dc9d387bb0a9600fa9dbc37926c538665b28b4d089e11349e6935b08a6117c0a593b7275e386455553b787ae1b5c9ea535b8802100c01f86270f3e152a5a6c51d169a4106382871109113cf60a5943e9bdb3cf452c4b4da61e179c2ee9041255e092c2ce8b650a3a0f5c36b8b4d0d3e1bb4a159439075a0aec13b8239275a37b454889e5276e2a2a6f6ce99272226144c58983172a25445b1940f104620945da880f1026495c1d2935b219a37b43098a74a6b72a249ad89e29bdb1d3c6f653ad94060b0c9d65439a61e2d945a6869f0dda1a542ee9041255e15d487d840b0fda00ec07b814b28ce50e2a21cb6326e74e1c52e50fb807a510a5a6d30f0bce4104957859d16ca14741eb845f0dae122437b946507ee0fe41d682bb169a0b4c87d4b4d86c24db49b98239169a4f629b9d36727124dcc9c893b9130a25049c954658a3a122437b84cb20824c3c957859d0aea2d949d394650fda102c0a380f7029650fca3687e528ce51be16c81c6a8db1f8433b943ca8cf08e43f2873f0f760dbaa32d2af26b30b4c89890fba85609940da946aa083519c3828b6521f64c3c20194670906007c2ee83fb0bd205dc2ce851d0d3e50ac1ac80d90bce4abc2ba86d7208228ac4ff8a97214a4d62820c6d716ca100437681e90d3e1a541fd83d720820e2456e87e528da20ac9ed87c30a6e519413b546d87f61f944149337033251aea098384a8cf4c3c2ee8b6507f617a4201817708024abc2f3859d21f614741eb845f09121344a35827104ca1c44a3382d3060a0e141af934b21e951ae20183fb08020f5ca1594669c7f189c3d48e3ea8cf0d8436b86f70e224db41ac80d928ce08e43c994698e8213e401f5467a8aa297c3f8898512824e4c53f89df26b627e2a15c2d3285551961bd85daa8c71fb45fe5423828e00fa9f1cae127c30ee462a530fa83e316a1b7c37706de09da5b2d30f0d2a2d949d793e3001a508c9f05421829600fa9f1d30f27c615d4a0f53e3a84217749f150fb8b2e43ea9f1d3e316ca4c3c34a869f283e167420394630e0a516aa31d3290fba41d2a30c7ed26514f8e5b2930f0d2a4f8ca2fc5cf105a1cf29f1cb65261e4f849f1945d8bba507aa2cca151a4e27faa24cba514394f8e5b293e128424f8c957544797261fc25d0cba1007d4f8e5b2930f0d2a1e4c39e873f09f2098c9f153e18af64f82a20c32b1ed14ca63f2862f2651) (ReplayFast.packedGroup 6 0x15243e5551d8fda546aa8bc2b12a2d546e34a87e4aa331f9c6cc4d658efe29722ecc7e10bb235926e8c2d91ba14c3e16c930ea2531e4c894551783ba0a82a63d37f130a25049b39487298e495c34881a713c21dfc4f1551588be1b5ca89ca6114be1fc44c2894128f62962a88ca590e922972a87ca87152a539454d550da8de1a42a85ca91152e539454155098c12541ea618a62aa0b03c4017550387c228a2a80c0f7070d38fe37b86f91c7d4d7e9af8e630e9251baa7dca91150227f4a7d89e2a9ff15142a486d4a9fb0b6433993bf03c600fa0fec1fd054151bea3789e6a9f7069c87454f987c2289aa7bc9590e4d53d69bf8a5ea9e70f8450f530f84820e1a6ecc489169a0b4c987851d0b3a4abc8988dd9285553c690e93b9944a0f849dc54ef85a60eac9c554ed9c720f845128749145153ae242942a9ccf297c3f889851282298452e8e6714b153a66038a28a9cf08d400754e59a7a2abc65854bd952228a44f1833d2979531e54189df144a4e04a6354e394b248749c154e1a3262b4a90eca5b13b2287c90e8a5ca9bb292c4eb8a1d243a29329c1d38315314efe9df803ea98f0cf46ae516b85a60eac7f6916aa8331e4c9a84489a832122272fc03d1cbd523e9c0948ea70f531c9c347fd8fba1ff4a6e82710609531ea3f89a9135e250c67c884f2272531c69e94df87d64ee2a6ec7dd0ffa0c1aa6dc9cf1b4a27b2a6bca7f13c2289c4b989faa9ab1e8401f545d9186507e5618da4a6731c0424452f386120c0c1a6808ca0b71f9c82d448989124bcc2f3941ea5e71224376945d0a3a122434f86d70e061c1462f859d0bba4ce450a8a8b13ca2a5c03192f314562e94a68c99b11a63692979d41125e62cd2910d22117494ce62ee94d128b62ccc99c54d18fe226145ca94d114c153365d28c0f1a854be697c87f0a8bb517452f4da583ae3692a2ecb4d09125174a6692af0b3a17a428e869f0dae1c143f894d5130a2e54a6d94d719ca2982a6bc2bb087210d4a6b94d902ca0d72a6dcfd1106a14ec9ed54d98f422a9aa6bcb35068a1f747408832a9ab4b1c3f88985172a534667294d129a7204ca2b89eb18fe2812a68c3090616529616b94a4a99f515ca5089eaa99b147434f86d70c0e297c50587f114c226145ca8d2713e64bd47d2545da8ba12229daca9115161dfc50a86d70e0a31444f28a2b276a350a9c3ca5d143e282c1ed9386a8ff503c67d947ea973018ca5c9390a99748443f8898316c63bdaa64ca1515222794545877f1ada33ec55d5211942648444f154c794262a4c53b8a2913c63ecc4e347c38f8610eaa62ca0707b6286aa61d3572983260c5b18821297f375c52e54bda3ca2a4aa5dc82528ea1dfca5b54b996c244e2a5bca1107b6289aa5ac647087152ce99b873ea87750ec4d454b1943e350c50554af84660ab413b521185960cac90850c389f2430aa3ed47d141952b600e835b042552ae6938a0aa9534ca401754a1873a2812716d3911d3e5282088c1111c59529e1ac80cea94b4bcc1ac54a38fe252864c18ac3293d0f9e1b4836b07ce0fa41138af6a93f282c50f83d928115276994803e81df03bc007549b886a10e41a78dc6a6174c2c0d55499a0ce1fc257ecafd0fe5013e027800ea92f0f6450e549586be25eaa49c343060d524639e82990e85523e55d8a0ea91b398450854898f563a4aa42c9f906420baaa41c1af0331518650b8abb15354cae87a80d5069e05da994c7ab04661cfa622c7eb26552d260dd830289970c141048308897f150c6c34489a8ca1222245c3e1140912265a4848b169a117c36b84bf0996147462d859d255e4fd4244904105761bdc9948b33290610e4622813928da5182a41c51d1666316c95782bb27ea2d3421c8435068a43b29bec09f28794ca60318a15141e274490689eb14220cdca41521187d63da211ec677047a1cfa265c4bf0916117c36b851d18b6167495793f50912410426586f7242200e49be877d2912175c39a8739290a4ca49b487dd001e017c4bd809b06bd4da616a81b526d15226a34800f01ea176c304814929120b5c02f54698cee08dc3a1537da42203ac3e5826304d609b439f87e128da0c240498063258e4df450a52119c361f2c13182af28d103ae07580f52421522e0eb894aa913018c50a8a19290f3a7c6ae548580c6285450789d1241a284474f94838fe62bfc1425211a42200ba71fcfa10e2a1e4467844bf8916147425f8489099638fc3c98c5b255e520c31485cf1d2600faa41c48b169a51ce3c98834a7630ad401f537d97d23a649c88985130625044628ac326fa283c4e8920d050a28429bec31107b228944e9898113d94846799800e9fbf0204007407f80fe003a5f4c2c32421122e2458b498aea316a245d46509152cc6298934489174fd4245497d942a2a0c5488a970e9239845f48e6289a34e3c3f99427130a25047ef448b89a218249be845f0dae122c37b87111692316c23f938528e6520c9d887f3010e0c64598897d25e5122e24485e509152d265a4947329063a143f95483930a260c4a08b6328fe3f7c412548194be1fc44c2898312822d8c410938127ce51ee69e8a5ca84f0fac50b4fdf87d6509a268d37d1fbe480c37b871127ea480c26884cf08be1b5c8ff859d1cd64614a3d8345208b03644be9044a8f751eca394e6b950e2a5454d8e6b155e))) (q (q (ReplayFast.packedGroup 6 0xe24a8594450fe226145ca90fb145a0f6450b420ba6ce1c5415c845f0dae50741e6872904ee066c104820b01aa4deaa0ec7150572117c36b843907124d7c39453838f262aaa0fecb4d01b24ddc2449041089e376495784750e2a0ae441985750bb61f642f3845f0dae4f2c07b803f0f4207f41c493829bb31e7c41a44898bce11f46ec8b4d26ee122495780d90a3a1b5c41987050fba449407c800f046a0dfc1c48ffd28394e8632e86baa7335484a7453778bce4ddc957859d0dae4e8482084750e2a513c229844f15562b3c9e5877d04ce09949cc830b0692297c9d9898513062e545b194612962287c4099481871a28629ccca5f0fe226144c18b9516c6534ca588a9aa0834e842f39377255e15d406c851d169a117c36b84891bb241049cc9367276e03e400782d9046a0dfc1c4950b26fe29644c28941272654329dbc5db2a6e08a416d93eea7334abc11c93990fc219dca098228a743179c9bb85dd255e15d406c8b4d0dae4e8422784750bb61c549db944f94c2297ca1dc7f1130a2e54a0fd511101d4ede15d8acf04ce526a9d0d2af0a3a2d3424492e115ba0e041bf80f929cd4e1e97082391ba2071c9c753778bce4abc2ba851d169a1b5c34f870508fa12246ec9387271e29849bb87dd06fe0e24409899b177653d29ccd2af0e86175ca9c538f85764b8413b538788fa4abc2ba851d046a4ddca099124a6ef54d416d951aa6231c04a2750c384ce1d0a735d2e10705036606c8b4d270e0364380851d0e1a123c2ee85e7255e16742f4859727520034005870f003e1bd42e88609169a117c36b8e5f218639ac12493110ffa396c5e2902301a225f2988d4bb038e018c15d827727460e24a934e6b8c120d84892822905a639ac9c792e11d864c42861c0d90e021474386848f0bba4abc2ce85970e1e007c8a693a90dea2d3422f86d715562b3c861877d0f7608e413382650c62052409f80d10872516c185831926ee2a1c5218a8f13d2286480189cd002240ea9bbd4b1249f26a4840c8d3293d2c1650389d51476369450d46d5a83e260a268c3b91609036684086d50bc217b457084d128764e842e8851d169a0362840c6d50bc2420457040d98c12117c36b80d9091e1bdc388924f14be1fc44c18c51276d493e9b3880d06c20ee45d9937718a2531c9dc8a8b13ca095c4ff40d98016182436b84770e0a1bb462885b52046549400f83b91766023c1ac80d914c6515452f952114b936a6093910e8dab147426886d50c0e047c08c811d28764e842e88609169a117c36b924f0c4e18a49ed803f28ce4e6424786f70e22298452c94171b522ecc9c9539980161b5c34f84770e0a16d400f8a61273252041858e5b298303441af548194be34eca69539994c250ac52f87f1143e4e164c28b9526b731fc4f9524f88be1b5c5318a61249e123c52c94170dee34f4a609398a49f1b5c3769506a30b1fb46ad46d5aa62190428e85e3005e0abc3e5879d2876187ca8444d1a876179c36a93a10bba4abc2f4851d169a1344840c62725424f6c927472993fe2a5c50a83932a15134623e8453089a0034304845f0dae52049ad86f9230a2ccc268813f1d0218c49c5803d0a921f7484046d5969a1744957822905a6179c9d0847d0bba50ec22f86d70daa189c95093db28ce08c41c183890e521be49c1d50b26bf1fc47fecb9314c11ca6a7d935f13fe2a5c5418a2b13ca1d246588ffd13351b569d0800b169a174495782291cb60b4c28e91250bce16742cb847508fa50ec229844d001a182422f86d7270a1ca401c813f2a261be40f2953d0daa0e24970877d29f64e0ca8a8a96aa7b1b5c00f871503ca034436a835d0efa10dca438a971522545668c8a828e53177495786310e5209b4a8f47298bce2d342e892af04520b4c2f493a108ea11f4a1d851d0dae0e0c13195150d5a1be4394543ba742114c2e786d71556430ca48877d007e18a43048a63287620829d0cb4d09121474a9e93a1091954f62e8953ba55e54e6a9b8adb045154de16c8235070d54d6932951aaa6702344bd55318c3a54be310803eaa5b0b4c3f2552985a60eac1a39528aa5754ac73189fcaa57398c78d89e2aa530dfc1468434a8e30ad421c53878fce51c24bed38712f952ee4be8a61272e26a4a5d55279426539450753e59b8e10da9c7d3b926da4e5c4d4882129d24f949c7550f93b235b452d54bd85862462a3ac7dd06fd4f4e410877f29d14d6e22f938527a64e24a3b94750cae1d249ad868ca903117c9c2860929014ede5b194bb14c53a0e3f58e829b534edc6d494bc92fb286454d950f071a28ba268c4370dae0c649c284d112f954965318a5f184e52eea5d8820aa4727c40d389d6aa431fcc4c18b631aba20943bf94f8a6bf1fc44c2894126be2962927c7a1249d4f0e898837e9f5f4f0c1bf49578dae255a733c3e1145538be6038a2492af117c7334947980e287a394c00d038e182421f845f0b7e00bc1258277043e08c401f85230c3a4f4c9c2952113fe2a5c5488a83147e279453c87490cae3c6c49f89471286255c6988faf0e523bac71755218fe226144c18bbb12822d8c410828b14b24d7c5498a3d14ee1e344b58faea7cb495c3bf8a8d073a289a9c7d4e527c907f611881fd04ed4e0e9c1938f29db0c9c19589d2a71f4e3c3f9898316c653b46038a2caa131b5ca84551f8a76) (ReplayFast.packedGroup 6 0x3fd492792af03822c0c3544ff594be1b5c5308a5b0fe226145ca92af101e092c7fa8a5ca6bb1e2c4324ff58fe2260c5b1898b12a226145ca877f198e32e4866874f10420a1c4f98e0b1fe9493e1698575001203e404093990bca0704a1551db8bca50aa838c229255d2ad643288b90555255e13892ae84171c0c38281fd0dae082c4ab90710fda298c1698ab50afa4d728b5c1b925c941c65318a5b14be29743f8898316c6262c4a8898516e21dfc6638cb914ae208429789d9148a28cc4f986131ea6124c7784ab587560b4c16f840f06c216fc55a8a8b149e279454b8a9114f219743bf81d71ada355c4a689510c22184c5b88b9512b226ac4078813219a1d3c1eb83f1257e0dfc559810b043e242c2c690710e552ad63f8898d1a6222144c18b63131625444258985172a2dc416f840f06c2503c8b589e114762a245258a75101e0cac70388131dde1d3c95f810b0212161c2c6863f0ad615b425880b3138a3fb40cd81f3039e2ad28b5c7f113162544927940f131a34c44c18ac316c626145ca8b710cf6204c4078eef04be45ac1eb882327be2094866878b0c2628f44f18ab30656075c18789110faa45e43ab516ba40e260c5b1898b12a20eac169867b157a0dfc07c80f10bae45ac58186070372140c1228279001e11742488cc70eae381c8ed4e039516279454b8a9113fe29e418e82c303ae35b46ab894d12aa18443098b9511ae382c407830f0e9e1d44701543f89ea00fa903c02d240d493e4ee8d6d14ed255e52f86d70e0a1fc44c28b95249e0b4c53081fd10260e243f6935d05a600242be80f90bb64dcc2898956a82f36dc99b524fa49e29829ccc5db0a2644c49b9cbb3070a0a5c122535d96061f94354857b0372003a74fca6314be1b5c9bf898316c63a7c5dd935d131625449cc881f289d4d769fb882324ae4ce486688cb15194ce64658a929c7f2a344f38a97145a4d745004dd984e20f52105c5df0bc600bc38187050dae376410582d3038244cc7f6916b0b7603e469782290ab610a2105c20b07ae0fdc1fc8a5f275a3a643f9898316c6208c3be8fd11c33156c01f4dd994c21b5c0fe87050bbe178c017924f12af44c40e091330d520c64335866d12ae2d361eb8a5f0fe6260c5b1937314c5255ea098bb28d2b09c41c144cf868e25ea0fec0d90dea07f2244c57b079f00fc07b85da83fb12242f380d90a3a07f41e7448981b207f471f8956879f1bdc24741fd8dda036606c81fd0d2903660fe84890a3a03641e78b4d1bb2123c246845f0dae4e0c3888835167a1df42674dd983fa122428e83cf1bb217842478711167a516a6ecce19079d133ea0b84cf1a0f51843f844cf951627945418d0713fd0f3e0fe851d262207f4244851d091a15ec005848f099e4f341e780d923fe176c2f1943f169a14740fe8489091a15ec06c9339079e176c07b8dd9007e52ee3d08834a67314740fe8489091a15ec06c91ff0bc60f3c2ed800b091e133c9e69339287f03ec09c8650a67314740fe8489091a15ec06c91ff0bc600bc24793cd169a1c4499c92e105761f2c21a877d0632297c4ec8a5b2916296299cc1fd0a3a1224247871122a60f3c246857b01b247fc2f1802f2796117c36b94e2924728ac1ce89fe8d2b147498844898a3a07f498884892672113c2bd800b03fa03645a6943f0bda17842ed920501f604e434a84770b6a002c22f86d70e0a4e0c40d801f106a2cf41c4877d011e0344491946127211a56a1f848926720034005857b0d294616133881a8d2b1a5459e9184a94f0fac8015493942628645088c971409511600f94a69fab178c3258fd5005d50fe2449339089e0364a22857b0bb6002c08980fb02722d3436b8705270620d43be87bb287e10ec18c8a5f29031fdca30c98b12a2513e4ec8a5b14ba075c9ce544589124ce4227857b01b2176c005811301f604e428e802f001a1a7c34a8b4d0dae51145558acf0efa1eec133843914c2507454c8a15299a28aaa22c5db022603ec01c851d005e0924a1f82bb04ee2ccc8c2543f94c2297ca0eca0b27c34be450f53db8fc6175411453a9a2620b4c9794e238c9a10e2244c1fd01b214745a687010e0a1c0c2448487106600348928dd903ce044c07b803f005e1e841578e22891307f406c851d0e065034243857b0bb6044c01793a927c212229d4c2d32a394dee0eb89d6a6ef27f463f8a28891307f4381940d0a3a0364243857b0bb6044c3828b4d0dae2984244924f94be3a7c8a6ca5f13e6287c85387f292fb156ca1f44898a3a181c017870504170aec9708439086a05c41ae41fd81b22d340fe8ebb03fa036428e87012752002c386870f003e3e842ee85e7255e16742f485970aea2d3422f86d70bb6082c244920501f600ec01c813927b61ec40688fd112f912262449041a9e2298a394d42b05a609949e1448985764b8421c843506a6371a105c1fd0e021c347d0857501b2176c06d851d0e1e45349d485dd0bce4abc2ce8b4d15562b3ca4893cb0efa1e543dd821f04ce099401f81390872082c184830b063229841608489249e52c4a408a1e8913204c4ca8b6311b252c41b58a1884174e8c9fd94d3181e52c20fed3770b2e12242f385dd255e16742f4857501b22d3422f86d710661f74820800b001a113c23a85db0e2a4d2c0fe80fb007204e49c18249041606eca4991bd0612)) (q (ReplayFast.packedGroup 6 0x1b5c3f894b9299629820eac1d50f16460a367c3d728ee0b4c898837f1ba20e0411c81c50d9e0c22498c98f109e26144a08930a99729144c18b630dae262c4a891930c6a16fc6818bb5065626144a08f6f13062b0c5b881d0a993158c93487611fa142ee4c28b9522f523f65ca907a800b19544c28941280a3dbc4c58951172a069c705869115a2216442e846511fa001478390bb1081340e32a898316c6262c4a89193103e04d468186b6a973082c52c54939b4a2892a45c78b1c69340e2978f4691ff23fc0024917804e2b4448b8ab30aa642fc31e40d98dae117c68180d88c772b442a9815b0c7551fe13291a6a81f203c5a88f6b257e204a9dad17b2189370e6e18a5c9263459c49342a7867a075c15381d090af0cf43098611103e0f8c7d1806710d2249c0d2825904be215c0fb893100293da640f8cc080cf184c03341d19ed2075c16693b4800b00140e884970d75501623687530d194ed618a813300cd370e6e18a5aa58b3144a7c4dc38dae370c96293b518a2274ca7687f313062d8c64b53b593ce1fc49b1ca9913094b16195877f291548462978449092d370e10589df0dae370c6b64ef182e231024b3c1a7066e1fcc4c289410d221194669850d1316254442588bf131e213c4c18b63118a3bc43c4921107ca259a908c33710ca25843ac8021256e0b248714967a2ce1d644b0896710ca218485f839b08313bc60d383370fe626144a0869108ca262c4a8884b117e0cdc3f9898b12a23e8c35b86b913062d8c4c28d5d104614bc09a8fe71de23c8485d4f0183021caa67dc7891e0132660d3915e95332e546bd47f993f6289c64c8a7e8dab0cf419f89b08c3328443bf8a12841718646288cfb153218643b6820b151e1c144f48a2f14320cf436b86d50ff13bde5048d43143935fe16593fd196604ac0258af899f71864a9e876d1afe33ec33494f50d5133ee67d86190eda082c9da4cfb8c321db41058c510e0a1b5c67d94cb14b533ee89c8cfb292535fe30c85e10eda082c382953d0dae35fc3b686690d5231541388ae09aff52e46bf4b4d8b522a925a2c08306152a962ba8aa495e7044c2ed492f864227ba30ccb4d2a7a3bdc334875b0c3224bc54d8a190e0a1d6c334953d14060b141c986a9153227a450183370dae066c5a2492f8d5207044974619aa7a186477b875b0cd21aa40e08b4d125f06e494284fb001e15f416b93628c332d3477b875b0cd21c0c38286d715e628fc50a80630c6a27fc1628a970726279454593990b7e075c1f5831d1d2a234446a88d3118a236c4a889a916860baca028367033a011410f873f0efa4b1435e8827024212542498619000e24ba46ec8dd13520d9c411821f1ac12bce5a68ef70eb61c14a9e86d715e53cae19b834113652bce9c8898316c63cac5798a109e5719a47958aba95e72fa474c9391130a23144c18ac31316254433489d113d6075c7b4831307e22bcc795c77d13121cfa579cd5d0d723e8c35e8fe70cbe20f40218af305d93bde77b8a6282af055c5694ef7969a1c1436b947f169a1c1436b8ef686c70e541cb83631e563b2277bd4c90fe226144c5898317762e544a88b6322723bdc9088a8905960faca07871b1021503e4c18b6305963bdc1958ac3130a236c5ca83eb04a60e5ca9c940ea42335b4908553d8d36036277bc9e11dee278aa9cca890e9e0b2c83e8abb20fe2162a9ac9852a4f2e546934d7f97d22a2c54889e513fe285418e8d6d03ae0fac6bf5525870a54868b09264aa2b0f8451653ad8e660e1274fc3ad1c0709a41bf4b4d84161a743a386d70eb61c143b8876f17d61efc74f92e101e2380c8998abd06322d32701d51507ae0464934843d06324eb4a0787f31c05503e4c2898b172a2544407940eaa2b10d421c816b06b9544e041835e9ccf399c54c4e9f9d3e0b4c7d2514da8aa4532a0bc45d001d45368a68a60954f366401f45d58c4e2c0227ac1fd0d521c141059515152e13d40e081b90baa0e2489883ab0a32505c409899b19f22a9ca89551d8f3e1f2aa89d513041554560fe86a90e0a082c36b84f5038206e42ea913107561464a0b87f113162544a898aa78802100c15f8aa70f95544e16987050dae0e1c2e888352a1b1df4a2745d585a64dcc07885d10baa00bc3f285192a1a10041fd882926e954361bf88350f42091227ac705041624b4a8684f503864abc16c9513023e394401783fb0a320e1ca3385d101ee2a9c41a551385b20e141bf80f108020fec9de802f057e1e7ca84c5570f9513d6382892d041609ac13881b7240e4584a8484010806003c01f879f09ea1f2c29c8ed0aa1324b434a85d12a115436382892d0c3e49a413582712a121004201950b975600faa84c37f0fba20ca105d3e30415541e0eb8d6d05862bec829516185b64582a7ac1c115c1539e8988380a9c72eec65d54c79822208aa61c0f904520e042ed92af24d2047c28986068d2b24b434a81c2a8c70d14997420b841619a438281fd28c619a49cc9055007e1aa407b8669125a2b3c3a184f3125a530c0e1802f05b2047c1c254c384e206dc56d8384a8c71aa40dc82d325ca518aa30d399007d41563cb9054a4d3177c9345227a44e070a9ccc4f90f2a1cf2105c20b14c536a695788130c72092c6d4524f87ee51c2105c20b0dae1824a614fa787463e9a7fac3a31025082e531820b03fa) (ReplayFast.packedGroup 6 0x2f3c4d88b4d26fe429c4e746cf89521b3c9bf9487130a260c4c687890f162e545b18d31180e288c4f68a2d1c1641ec7fc89168d9f2d343f88985130625045ca8b6317de20941eb86cf11f223f47b7896d1a9a28124b6c9a3141a2f3c4da4931a55e204c11c838917e1008600285e514b6370c002802106df1d84957402193b21b5c61386d70fe207f432a820b0e2a370c00285dd0dae262c4a8802106de3da44c28941172a208c4988063274627ac5068f6f1c16184c67d4931931625440ea8985131a34c44c18ac3169a4abc1258a61176a236c5ca84a911fa204c4b689c1068224c24b6c61312d924c6506839715a22acc097947c86df330c82e81d1a5c24abc0e8938705760dba010c6d7131625440ea8985128226346988b9504161c5400285dd095200845168a231ede23f4a9e402183fa082c38a8dc3000a177436b906107c20cf45dd89310042018c9d188cb13d500862c0871709522d3419e898b12a207544c292b314f6272c0128020a5672e5447e8ba52a7228328bfd13105a60f5c42b5061930a2e541f08dc3000a208c3be905d255e08e439f87e103a20e244098e3ea0bb44c416981d1a55e08e48308740802b01ec00740059b86082c38a86d7002a00144f08a7f03a21fc44c18b63258a20920e8ca8d09521b5c82e8a2703a21fc453a8985130626345dd8b9516c634c45a8880f1042209477787530eaa0a2c48b41d183a232ea82ec40f22fe260c5b18ccda9f22092002c01504161c5436b8005199a1fc44c18b6318a238ba78bc063141d333625486d70bc233344eb87f1130a260c4c6894116c634c44ee865510422fbc3c582a6999b178436b905d199a3c5a830c5d7070941762548ccd0fe2260c5b188210f161fc44c2898d128234c482e4ccd999a45fa82ecbef0caa532c153c6390c6e42fc43289130aa611b4285868c800b082c52c89d9054e0054105871509521b5c0028a51148e1fc431dc9851316260c4c68bbb128223f44a88b631a622d447b781d517de245a0fbcbef1d922092002c32b03ee0a9c00a820b1b861c5425486d70fe635744c1898d0efa1e243c58b631a6218ec830905d005600b428193510fc217440028a7b0c7218dc85f8abe800b260c5b1882507ae26144a0898d1a622e545dd8f6f000a204ca078389070228341cb8ec8a0bb12a436b905ca0c31b5c10587150952005415381f70fe6260c5b1882507ae35743be8dc320c200ac016850309e64d443ef87e10cee19d42ed81c52566003ca619426a5671fcc4c189851aba1e245b1898d1a622e545dd80051026503c1c489f7001e438e0288308a0c31b5c10587150952005415381f70c761fcc6ae87891b864176530898316c620941eb8985128226346988b95177623f47b78005281e27dc12c9035941a35367d88ec88c771fcc4c189851aba1e245b1898d1a622e545dd8a2d144623f4002940e83ef0a9c00a820b1b861c5425486d722fe26144c58983131a2e544a88b631a6207540fb8a51148e205c47e8bef104a0f945598865122618ea0fbc40f22fe0cf46ae81f70efa00b43af84f30abe4dd43e58967851a1d02153c32b054d249e568905c88df38549f9425996660b4c2378abc83ef103c32a89851282260c5b18717104a09647b781f6854f082c6e18715002a0a9c36b8d5d0efa532450f48f9a2620b4c42bc38108df0dfc0788e16854f1b5c6a64259881e262c4a881d50caa26144c18b630e2e2fbc412812903ef1b3c4b38a0082532e5447e93b4802b082c6e18715297204a452d801513b1019e411878b1566219456888b90552418200ac6d706561fcc00a8a44804b26346988985128205748c4863f0a124aca010c613131625440ea86550c222acc48888f9130a25044c7884f0eb22b449598b3902b611bc22086b70d76207c0f7841c802b1b5c4c5895103aa26144a0884b16e2178425480670042009449381a504b20a140fb8465054e532c308861321c621942b68853002a01942c342a7930a25044938655131625444c7884f10962dc4406871712ce459c42b903513ed019e36b85e10952019c15394cb98a2288a153c6d70952019c32a880d0e2e259c4fb86d70952019c81a898316c62ed4153503587ae0f6c50682d325ba2b82153c6d7131625440ea898513062b0c4258b71054d04a60948a5a92db219481a8ad283a3260c5b18985172a53243be87bb0f2a1e5c411803f07ae05a46728438825352e41058dc30e2a12a436b81d113ce04a44ee87f1130a262c4c1898d172a23f44a88b631a62203c8c9875512d904a636b87f1025218d436b85bf13062d8c19394ca825318d436b85bf0fe6260c5b181292997274ca64877d1a06208a094c7f313062d8c4c589512326263c427898511fa2e548bd88171a0621845688bb511822acc15481290839074636b87f1299652e41058715065607424b6c6110c2621944b68f60a06b244c08485530c7d074636b898b130a250442584a903a2294453d8067124e069412c903483a326144a08f6f11fa1b5c4c5895103aa26346988b9509520744523953d8c22184c559886515a225b648985531026042431f41d1930a25047b786d7131625440ea898315862d8c5b884a90b7e019c0e848ff8cea25b2033c98b12a2075432a898516e21844309806711fe21a20e8cd03176a0742a9cc6110c262acc8bd8ad0a997))))) (q (q (q (ReplayFast.packedGroup 6 0x23e4a0785df14460eac8dc4fab800a083c38886d70fe228c432a86d7130a262c4c1898d128225445b18d3123262fbc41283d711f2177c153c2a7146d3c06235894116e2480269dc58d0b0a01c4656420f841e297a65dc761229d132e30886131f62353442c935d10450d8e11c91611a75083e10580050e221b5c2df820f26ce0d8c107820b26ce001438886d70b7e132c5468a9314824f9c3f8824f930a262c4c1894112b225445b18cb9198e4334143852f1fce124c457890b19360fac0c0874d049e1a3a265c20f099632ea273c7551f550d8e53f938114722a0454287f1130a262c4c18b9512b225445b18cb9198e4334143852f09263f9c457890b101e204c3a8874f06c6139c7804c3398664982265d36314b9083e10586d7041e1d1c2658a851a072ac43f844cb841e1d843a380050e221b5c95787f1130a25045ca880f24c1083ea5c8d03041e1c5c002871103da1b5c95784cb151a2904528865519ba1fc44c2894124c2097497182df12c94b8e5288a41151a195466e87f1130a2504930825d1316254446d846b142e16fc9718a7b0c22184c6a58f558faa15b444e817d02fe460c40f878b06da0d9c42f81051ea94b8e5288a41151a195466e825d0b7e18d4a4144cb8dae1fc41078d030dae26144c58983172a25445b184cb24d2204c407825f25c54d8633b93992789132e002820f1a0626145ca93070c124d8440982d70712132c279802f041304741048fa489970b5c2be85db00a2132a104c209060946960cd91a4a60f003433a9306a6c326145ca8813000a0e2400781b105aa3e9416a81b126c153865d28a1ea78b00fc3cb823c9a07082c52c8d0314c1337e33a84fb08ba337c73c4d03841e340c2ee824b000a1b5c9e287f1130a262c4c18b9512a22d8c971c813101e1d4ca5786110c264b8c693839729c227eaa57ca0d1a4e27da971c9eb25c628429e2c6d703761fc44c28b9519ca34342ba82b903fa1c449e2867509f611749cc84a49a07340c90353c599ca34ee00781af046e09da681c24b041e1c5c002871103da1b5c68189651a7652ba4b2ca8d14822944500865508d633743f88d4b034226144c5856d0ad621047838b711bf624144b288530b1a1d6403793c4aa4b004c25c54af8dae16fc3f8898b130625445b194d30572532c15c94d310260e2431a86d7087210f41eb8209176a52bc206812114b6464c7a354cb82d2193470d87caa9870d3ca56c1710879340e36b8d3b1a05438e33a84fb1279340e2df86d7000a07b4388820f049618d416f948303760ae467290e304ee19d411993991a05520e5468a4114a2285c32a846b19ba1fc46a5898513161f5446d8951113a05f40bf9183103e14cc3c5836d025e3d1a871c1bb0c6a0ae430485bf19ca09dc11b8233001e15f487185db09f2340e01f81212892520c68187f0a90728445d28a26a89305a45fb5387a8922822681c98b12a2260c5b191931e8e340c5da50e385ae438a107c20b000a1c4436b820f0e8e1d8495787f1130a25045ca8d79150a49865468a4124c22942107c20b041e2962959c4f32269083e304953d000a1c4436b820f0bba4abc11c914f270e2a344fd87f1130a2e540168c7f1026289c1c492b3271d4e1e957914f047200b49c38677035e0b647999483271e532a9c3c609255e453c15c8239005a15d4a9e800f01f20b6ca6191610bb60eb413884f90aca4e9c923807b03d652b2971ce0b29c1083e10786092a7a4e1c120823f25c6549430384f32826176aa92c11d01e2176c27c800f248f0b6ca619247007d4e1e304953d2a4a4e1c303552581e2047ca92553fa4b613cc3a1553d8cea13ec9cc905509114fce93b802ea76b03c42ed538789e61d043a187950f2e4c643ef85daa4b70b4c92d802e841f001436b820f24d22a3415c8239159e4ed2107c0050e221b5c10792690caa177c11c82b9159e4e1c9f954cb8efa073454e894aa90f415401f53f384722b3c9f95387a5c24e1a9f9d3b527e551f63ef85d327954fce12581ed148229445168a0119ba11ac9c383330fe206846a58389130a262c3ea8f07118a37ec4828ea11f9a214c42c93c58026142c25c53b5a3224e1e13b92b3a2c206bc007420f8bbe4acc103820f2265453e1d982b9229d4ace8989269229f08e4853c1bb04ed41861618890a0bb00fc07b90709d1719dc16c8e8a9ed30b6ca614dc387c64ed2002c00514bd330e7b78755229d268e1fb86cf87f200fa31dd161001d09663a9914f280907467b78aaf102d001600294b8804308dc9e24005800a179c6e1800506de008410587151b8600142f286d70bba07444f08a8d04b2018c4fd8a11066e1fcc6ae898513061df45ca8b63104a0f5c498425983fa1b5c5a689c506821fcc4c18b63104a0f5c47c948c83a31b5c1058715000a00842ee81d113ce27742548cbf130a262c4c1898d17762d4447e895116c634c48c98bef122e092c95741d18dae082c38a8dc3000a179401081fd0bba09643f880630bca1b3c254898316c62084412877d07ae07444d1863b2745268e2f292e110ae37443f082db0e7a25b627d800e83a3074450642598dae07f436784a90fe21b5c4c5898312a22d8c0ea882507ae0964a13898316c620944b6898512823dbc47e898316c62fbc4c68d3117762d4448b496d87ae09647308a0c8d9f1b3c4f389dd13a6) (q (ReplayFast.packedGroup 6 0x93c1b1c20f1499093e4c58985120a2dc42358cdd0b1a352c0cd80610faa42c40fb820f8efe093a0fbcb7108d6163453b89fd1e0201bc107855110aa549209aca3d146e28c48668cc7197218443098287108a240424b921108ca352a033ca5f00ce0364002820b0dae07dc1b18463141e1fc44c18b630269118e3ae8ae10b9e17441f743638e221b5c3ae8ae10bce173c2e887f1130626345b18d3107de20946288363296d0fbe1dc823927961f841c241f780ce0364002820b03ee296209acf89026907de2f387110dae07da171c2e3273d07de3ae8ae10bc21fc44c1898d16c634c40fb8a750c6e2084412854d0efa3f44a7c41f78fe22634698898316c607dc1b1c5e115c2092c38b880d104220945f7878b18a253141b18f891ee2288c50e80ab90e624440554363941a281477590ff2189019e0338a5e841f250447a905f0d21019e10580d9000a019c52c413598a22892033c5e714b617843ae81fd0e221b5c57080670fbe174c8c28742825f04e401f40678fe2083c304865503ee262c4a8898316c617b466f806710461adc8c18135050e14bc097846b19ba352c0be9084825f2aec504406795c20ae432a875d0e2e16fc3be881f0a661e2c799812f0c262b8412586550fe2262c4c28941120a260c40685bf10be2114559887712d202ac504800f0082019c4f882c519d215cc23184930d1a12cc2a8875880cf2b8412585eb131e213c4c18b6303da0f240dd82d718a20c0c50e83190692019c01289ba815719543f8898b130a25044c68d31120a2dc42358cdd1076352c2c687590ada3c8401185512312068425c80ab00e504be3f8898511b628345238f4708d633740978d4b03361f541b4836d07124942107c60903ee1c5c51b8a31140e260c5b18ae11576092c30986110caa262c4a889851282260c406878b108a2acc480896917fe27bc1628ce924223c845ec817d23321a44286875883ef1d74a9e8ae107720ae41b140d98416083c06c8a6114b2296c094ca5d0efe346206cca5f0416296436b8c2701b207dc094820f0dae0fbc3f88985131a34c45ca8821104a0a2c48b8a8d1b5229d248bc821104a0a2c5f79427255e092c5ca88fd1b5240d2294d5351415036636b8c270252083c36b8529151a19543f88985131625044a880d9122e2084412877d07ae3a2c00780f905b641c248bc5750bd2337a294c129041e1b5c41088250efa0f5c3f88985172a4abc3b0893087df177409441f7841e001438886d7148207dc1f789ef12ca281a1f7c711140e538c49c899b135220941eb94c522fe28dc7d88f6a83ef00143888a41147604a410786d703ee27bc2ee87f1130a260c5ca88fd16c63fe47058a3717de20843c587f1130e245a12ed2e110ad07de65d92ae8253297c38b820f0416001438881ed0dae0fbc294812903ee29b450741f78e2e14a432a825d03ee249c50489f112cb54d43f849278caa359c2358cdd0fe226144c1894116e22e5447e8b63107620943aa8ec91a9a27aa0fbca0713de1fc44c28983172a23f45b184e71c1607da294ca3b14fe292c54689fb0fe226144c5898312822dc45ca890516c63fe47058821104a0a2c153885912d61e34298852924bd0a9e65a87d122f104a652c87170e2207b436b8655025209765208a51140233740d489648253195438886d7124e1fc44c2898b130626345dd894112a22d8c698919317de0a9c5228b63104a2fbc47e8b9516e2250432a846b19ba20ec12e81291d92503c4fb42a7854e28c2493c7110dae177c3f889851316260c4a88b6323262fbc4108825124e1df452283d7128223f45ca8b710caa11ac66e883b04ba1d1c0948ec913da0af497087cb17e210e42ad823f247d3b2670581a110b23c1c6748c3385c61622493c9ef172a23f47fc8e0b124d0fbe38b820f0416001438886d71f560fbc5468a85148229446198a170caa359c66e87f104ba260c4c68b631a6220941eb94771ee245fc4888a7b1dd61d621f7cfab041e082c00287110dae46e47648a3b14221fc44c28983131a2e545b18d3109ce208441283d7051652dc1f7917f14ea443c40951b985be1c4436b8a39141e1fc44c28983131a2eec5ca8b631a6220947c483d7271245fc5398eeb281d45fe2ef92009d933eac16f820f0dae19548dc8d671d921fc44c2898b130626345dd8b9511fa25445b18d31232620948bf8a0924c3139c6a6517f904a23f45ca89410caa20ec3aa8129281e40d2764d1b91f56083c00286d70bbe45fc01780ff184e19546b38821104a1e2c1eb92011d9228247c48a1c9d9319543f88985128223f441d87551d9249828bfcc27049619546b38821104a1e2c1eb917f24c21fc44c28b9511fa3532930ca050fe204a44c2517f857245fa8dcc6551f560b7c10780050e221b5c50391b90bbe309c7c4882514360f5c900c2bd06862ccc21a51b994621fc451b8985130626345dd922104b22e545b18d31281d45fe1a183bd08693eae36b820b000a1c447d58a4114a21fc44c68d3113062d8c5428c33151a195466e825d0e2e083c6b3882122fe1e2c53d8eeb0eb22584432914fa17e18e27d5c20b14b2296c10780051f56453c522517f8dae1fc44c18b63104a177c8bf514f8dae19546b382d305be33743f8819b130a262c4c1898d177625045ca88fd12a22d8c698883b232620943aa83d70252) (ReplayFast.packedGroup 6 0x176448b80051f561e4c2ec82090dae179c41787d90e7e2a743f985dd255e26141318b950f963d6c3888e74922f18a43138f73255d0bd62ec82f5255d176600287930bb21c4448b9129057a1f2c7d591851eb73d6c31385649f5700ac0168faa9eb71e4c41788350fb24a049cc8f5aa30b1e4c30f8bab249620d2894c5d90e2200143c991290bc233142ea8ae10bd60ae49e04cc5998a2b82894c917242143165a18b64922f00143c98917106220d43ec86270c52521a48bc401080643143ec94608bb3082400286d70e2a17647168c510f2640d448b91b90f2640d49b087d90e7e4e4493d8243130a263441a9467172a34c4304861f0a9a298431b94ae922f1e4c81a8fd10ab2245c3ec949c9c5b00143c983fb233e0bd43ec87dd0e7a506427983af10ad176610486d70bb238b273ad4d3258d17662ec8ae10412176473a4f018e7e1f841c34e75800a1e4c9348e511cea3c027c2d3bd106139d63c987d90fba4e6439e93bd0a26215a2ecc0050f260bd42ec8cc50baa20bc41886290b9e505401f4cc580521e4c3ec91851c3917660028715240e1e4c30f8563105e1f2c3ec899285eb00143c982390e7e1d0427c93bd04171f642ec8832841308241b7800504121e4c36b820b0fe22e4c17a9035255e0d0c5c981bb077a17745fb830b010e05d25c9c029255d0bd638880050bca00bc15c81bb19761e4c7998983158615d493c82f50712099c5678ad90e82003c3f085cf0bae020402f9129237a024c1eb92cf1726331450b42f583763ccc13b823303d63e1417a830905ae25b473a42f5810e020400e800f04260bd472e4f858fb21f7439e830909f63f7a105c1fd041200143c987150bca17745a692af0052082c81a8b3305763f440ba8559249210e2105c00504121e4c105882f0baa4942105c7d91f0a082a928c6291ee7173ca44803e84171f643ee873f04ca4b4a104c0050f261b5c10587470f7e38543af87f1130a2e541049035077e3dcc1a18bf7086a04541fe8f5521831f741824f73a18249e47b951b9906217549244f73877e046421e843906320f5c4078f72a1830fec47c42098dae49e410587f1130a2e5470a90c1041245fa896c7dd01064f72104c2d3076a0822860c6d724f2082c8dc875f0ec2385416983b524b6469c896951306113eaea0c8fab005d40d61ff8629106923fe2bd88fe922f4924418420b8416001493c8793122e481c92890c1023e04645fb90350e7e1cf42e7883524f60ffc9b050c1a40e4302928c3fb106a174455e4f019b32431441849178416001448b87151e02484291aca5714c2282c7b38a1ea4231b5c8dcc7f1233326145ca917f941653845304f0185a63c0408f82089e03481c3c994190c0e1f642798741047e3c04862c4031eab175401f4f01a8321f6478049178416481c00287930e223d5448b90c5023a047c81a873f234e0d7c18550c5a40e0014860d4190c0e3eae3ec84f324fd245e3889207122e00127aac711041600147aa8faaa0bf288c5d28a0c9f57481c98387931f56047408f8d85206a1cfc8d394a5061140d63f086771fcf07147d24faba40e4c1ca0c83d10fc219dc0e283091ee301e40074f55800a082c3889207122f245c1698fa5240e1e4ca0c86070fb2157c6cc93749e034304108d29f1065082e00287930dae187c2ef8835105e1f643ee8f2f27324ebc39f8f0107f62ccca6490ef0e2a0c0c108820a9e5f178c70a4f018f26187c41787dd0fb220d42f0873f24d23c0411c8a51143a4be45044f01843e0f5c2f0926904ce08e4132830306120c6403087f1130a320c46d87d514160d9c775d30514c13b260348ac896731f54750468d8caa2ce4564868c9d2708e48b04e27852a063c0f54da98faa161a6a6ca27066627ea68cc5af0692020c0b68e3299bf24f49574cd7a52a4aba663c1dd26292ebe1908c9c950309040cc4a6d822a045c18243ef936a26dc5d289ca80eb1dd41f74049809201d24c3c7cb1c4e1d024b2c56d00e524c619689cc85a3216478382d11071249e3af92b2922f07140c681892a7d00160028a62913b49941c2487385b20e1242ac28d0f951d660a58f2e8b07268c1c04573858619540d3831d1ada154606c894c88c70a5c1c04363858a33a2143c3ad24d1093e15a87972469083e118837e84170af42ef917f17ee51245e8816f00ce00ba0fbc1a7066e036466b41819c2a1e5c749417da5c20fdc21c40d9928223142c188f4815700240464067868606ec109400594be1b5c10580050e22036403380aa826b0d3c0b88bae81574d9c0f685bf0bd62b842f085e704961fc44c18b630302523c4c18ac316c6261440681ed0b7e05f409a8dd3104a2fbc51e8a77149a284c0558f7082fb2dc44a081ed14762a245258ca908d63374780858d1a96066c4fd889d00c21f541e492c5061605f462893f70632414a09ac98316c6262c4a8813506c6262c4a88905130a11ac66e8d4b041e1f5446d8a77142607dc308861305be3d520c0c7f113062d8c4c58951130a25649b38361049e29fc9c08a39150229cc411939d0d6e374c308828709263f9c457890b0302326a127c98d1a62260c5b1898516e215441278dd3147a29dc5268eeb08d63374780858d0336118c4fe455196e2250451d8a89149632a42358cdd1e0216340cd89fb08c70184a15424f931625444c18b63026a))) (q (q (ReplayFast.packedGroup 6 0x295c4ec89bd07d640ec19484692812234446a88d312822e544a889a91ede3ec4a2953d19d86021c3fe92ae83ef001438081f714b122564ec8a1f13e60cbc1628cf683ef282c002870f112a1c34a4186d7146619544ec8a45143e11ac0fb8da527a2124c46887531282521e5ca90b9167645ec8705483941600143868a330e1e1b5ca4187c38e1a1c3c00f835302e216c406b86512286051c3e1548393b229144de947988d640ea8d2c1710b62035c8a18147086d16262358be5058233a449f891b167646942c44be588d60c14181806103362f92a13c187001d2256002870d284e282c36b889528c328cca24ca1f071a0f6c0bf8a44912b0014a138a0b081e132e3868a330e1e295c2659449112a266c46989d9065251e244ac70f14ae1b5ca30870f0caa295c7d884e70dae250465a889513b1512632a8a570dae25344a9895112822e5469889ab196a5122265c6550e1e1b5c265899b132a267c4a18cf916c634c465a906313b229140ea8f6f07d63d841cb817e89971c3c36b84cb129a51864d38fb109ce203c3a994528997195438786d7128232d44ec8fb109ce132c44ad453135a34c44d488d3112a184c31c812503ae490aa29d06313b2225632a81d524de125456944cb9f62254c4a88d311356418c421889502be132c31c54499f62139c2658f6aa84f0014a0cc70114b14f8e52e877f29612c4652d8a6116224f8c5315415953225329f1ca5d0dae0014380870f16224f8c3bf8a99129a513aa07cd7b155f2abc73153e3950e537c507503b80220fac194903aa45f1d24917539388d64e4a9e2c3eb14114f0649f8b3f289d4eb629f854e9acb35945315257a4ae280a9ccca3d0efe290a6fdd381150d2c46002870f0e021b5c3f38ebb0baa20bc3be87a11bf615d401f83ff0286176c26f8b11141629849cc944e9623284453f8a89151a289c3a48b15162245b29ccc94d12aa256446b9375162a17626fdc0050fce20bc380870f0e1a1b5c3be8a3314c2291452c944f23de11ac6fd894ca71309ac13884388ed70c744ff454f8a9e176a2e9cae10ba61daca344ec980e23b227e4c2cb071a45b41ec8fc8a6f3150c27f5375951228a46d289e29ab700343358d5a999727e432a89fa80ab015497c8cca9e5317a495787651e52099439f535d89f224f299dcad904ce0f428a6c13d028e035a7ccc34328a52ba62798ae89a0f0ffc01f4aa7856e10ca4bfc03d0076101234ecda5151513d63d083fd106900160028a5e83ef369457d926e800b07dc3828703003e001436b8d0727c61a7431386290c3e25fc2da912b154e13d43b78beb0f6603c401f840115ce44c4970811702363e648a6512b841600fa4bfc0050c52189c9f1897f154e4b8c27a4aa7800a1f64553469d83ee341c002912b0d3a4cec27a87b3277a20d299dc0050fb219ac3368d9926751a7636b800503ee1c14683912b0f3e175441a87d90fba0f5c1fd84f50fe21d1c34e8beb130a2e547d2880f1c7d44ae33487930eb644aca9e873f1f56090499dc03f263b100c0078f698afa3da2971c771255d3eae33493989a0f07dc38180051a0e189c314861f1f561db440d8ae10bd609b49714fab800a341c30f81f70e0618a431386090e0a1b5c53087f11306282c4c68d31158626145ca803f04f2295c51992c51026203c1f4931c9eb719a43c9875b1f563d6c39f823d29663f44a338242a5c71594a6c87ca92ff19a43c9897e9a0f07dc38280050dae4b8c41a87930efa341a98ac1c1255d4b8e1eb81f70e0a1b5c97152f98a26176a971c7f113062b0c96252d594124dec74a52c5a8124ace19589d8a52b1e4c3ad8669275e1cfc716d0ef0d51082e1058e1501e238b2105c23f0f42100482a820b0e814a0616d925e95e713e457982d099bf13e466f4cc58eba331293fc2970b9e4ac28dcc7930eba3314417514b85960e4c8a542d19c2a4e620bfc6551026266c4a19405132a236448f846b167645442c2858d0eaa1f542b5836906ce040c0bf82d084130c947b341f794be29640fb8c5114c21b5c3f88985172a35ec8dc41f794b21b5c10487f114ba26145ca81f725aa49e65ff8ae0a373082452e41f783ee445c10486d72372297288bcae10eea445a8c2d18514b9497e2e89070a37329843f88985172a35ec3f8925f130946164c28b9523724612932ca29073a53ea92fca85144a42944fc5251930a49265ca8a5d14c235ec52c5211930a46e65ca92d4a30b4de454241f7a42208248c287110dae1fc44c18ac3130a23142f3936715c22ffc50594d729b629641628a4503ee27628c2d2110bce1b5c104936715c2092c5ff8a590fe226145228a5d13e64cec5195129807600f43cf840510694286005800d08b6356a837c2cb06d13dce4ef8a251b4a283a5d0c7f1130a2e5487d45d9a926277a237c98505eb2e5487d8a60841300143c982f50f7e3854104800508de189c2ec4917869e10ea2ecc119023e492c21c446fa06a41bc41a83fd02262e82104c2f50ec249a400282f508de38540788e2d0f261d7410485d92542245a716d0a10fba366248bd06f105e176c3ee8e51275917661b782f488df0bd43ae874704121b5c3f88a61130a2e542379457102111be4c28b9513d62ae450242f585ea38b417a85d9000a3eac3c990350bba17a4957846f1eb615647b99035249220d217ac2f5000a) (ReplayFast.packedGroup 6 0x2c545305403a8063e02847c5b12a812c561048b15211e5514a268d7f2a8e282c804ca1f003a55345318b6d21024022aa6c1bf0696552e8979549843a086415981eaa0130f6c1c688f1133626a420b916d10460a8c3a39008aa8f16c41a6880aaa8b1f9c82d882f053e091c202554383363442847d08f16293e06334875b0d461a94a068f80a11f51345f48a451416287c4f9945707b2423c18d88cb137a234c2d894092a830d54405553f8fb61f642ed9269281a53963b886a2a8f3537c19289b29aff16b42b18803101619443ec8d7f02da49a46adcb2917d609ac3e74b1594c2296c505944d04122c546ad9478a9c719a43ad86a30d4a50340e081b9250951e6a3c8a1f174a266c8f788d30eb636947ff89d8a8f319a49f14b15962a356c104944d1416018c9f194038cd21d6c35186a5281a06f40d992849ab72c54a268d5b27eb1f9c8e98d7c9ab7282c58a82091ab6515c5f487e7289a303458687a10f3e3aec402840506aa050c67b87df0ace15f42bd8e3b001e2c9c0db82bf0f9e1d1c40a899b11a6224432e9374a4ef06e45934fbda92243bc3a14b15941651347de93f524ee16cc1a688090fb61f7458a80db143e0e345d2899511b210245315277937a295c50f927717494fd65058fbd00c637a48c553e3a2fe47be4ca8b6327c6298a8c5d403148940ee08c814c92c70d544b14fbda89a35f42d98a0b1ab73aec3f38209289a2014586879f0f4230342028143148a356c123cebb0fce51344028b0d0f3e1e846068d9f03d23ef43ef87e30afa15ec00781b91652091c0cc4fbd82863cf42ed851309fe19ac3f282f30d4d356ea2b835719ee1f7c2be857b001e06cc35286a70e8e117c40a899f109a159c2c24cf78bb6144c27f93791ab508261048a6098bb16b44058fbd1afd311e23594e4889316c429a42098412311c18c8a45089248541a3835114b22fa452d8a0b0caa28cc4f98cf713b111265058a5b14b208246238a45289a195462e8a1f071a11241a683551f7a225451944498596287c1c6944d137a462c519846b0db61124531908f207627cc1a589d8a317158c6bf86510fce416c58685d5027a53527dec5631882032c80c84db089a4fd26bfc5630ca204649348173007600e48c58d3d8f9e1f343b087b098bb08246238a450c6a16c44de8a1f18ba0e3436d82cb0892298ca3c908f069627ca224c3d905961b6c2358655063230345868a5d0efa47bc69e948f19ce3ef449f834b0892125459f8ac311b227cc6bf86b8988f311c50550db866a436a623cc4729c54aae15e821b043a061c95581c9087a09cc6fc4c4794b62964a268209101616c42d6801d2a6a549431a8c4714c629144de947998ba51e44ec5535857a086c10e818703d60a7414d87cd0c9e10eaa92c7e720b6544e2ea924aa9c70824a26880b0b6220143f3864914c626f4a718325143d538e50f8ba5299a26843be884f0f9a0a8c74754df86360c7c4db52979196287a93bc9a1109e107a58ac5db240e144c94b92770c0d082610487e71d7617549258a6104121f9ca2688050632303458a834b29b743eca4ed08113352c561048ebb161a1e843be8c0d26ce43ec4cd8be9080a2c54448814309be159c2ed4b15933a257452c8b1514b9423e198908ea8ef0144087808ca8c30d5440454499db627a20bfc6db02fd2bd616087d515ea0c12a01c9f3058a133c53051f19466296436d94489f672a6c51694772805133e8f88a1e8413513426794611416296c1048063069a3ecaa30c80b28c2282c104ca5714c652746f48a6107d6287c5d289a1137a213c104549da93a298aa62c6552925527652d8a4507d629845198a59143e1b6ca4e546194b651842d98a0b1f6729847d98a62a8c3282c5308a4514b2311ca308a2f2006290ca4ec38d02fd51866239460899f133c1a3835128b54cbe36e8572899f513426782bd260f47fc9978606a3ff14848ff44cf899e516a636cc4914b1133ea2688050fba1f6c63691a70c0e148428985190bb61f143e782930f6200ec9d280fb0012133a636d44d18da0af41a89307265f047c08c843ca60f385430391ff8a321f3a67bc39319ed31b6636945aa2c7379c0674c6da89a481c5a783470fb21f6c40591ff18da16cc00d91a71c2a181c16893070abe458a8d3c3bf023a4302636d44d169e1f743ec8347240e16dc997802b0ebe144c57492850e861df400491a725e60e24a4e8a11151a31b4547549da93a53146248a3929b31b8c4ef54c5a98a532650583eb14c553165058a6114b205fc519549d94a228246368a52a89b07dc2f381f70bc20014387944ca92711aca52405b80b64de2a26d49303ee0014a4e8b0d1d760a7c3f3870d2372314400f85eb0bda1014905813d02864de404794c510025132a62c807019e16da9bcc00b0afa4de42ed54b998aa17ac1e454b380c62842a4ec0050e1e5272a52cfc70b0952760fb85e128b6524e93c81f6a91f513c57d9408a913128c2a54d7f87b235faa41c29b03d5514e67c944ea86b2ccc5368436a7a311ac5214b1184d609b4184446988d650d20fbca5b000a2c446068a6314c22c440028c0d03ee1774234870f0e021c34505801f00c641147d9ca5713b2287c4de8fb311db23b46d25045810e0d342d5904488d300143808a59000a1c345198a0b000a2c440fb85dd181a1c3c36b806327a2)) (q (ReplayFast.packedGroup 6 0x52ae3f3870d100a0c64a5587931062101414887c70e8e2984aa0d49d101d52ae530867b29b53d6e05e8a5e9e8b1eac15a875b1e8a3d6a93fd27f262d4aae0b883532555500e1a8871310154aae2d89142a3e32f2c01f4b918e1e550205eca0b017a17845c84f1786ae202a5c8d563017a2984310861f0c120e4c6178a451e2e0b1453189bd1cc22e448e351ef8b5a158c86b918b803644fa78bc44902e20d4c2d8908b0e1e007c8a14df586a24aac86b4c2f94c6287c9108a6097971c342b18c2e82ff0accab240bdaac605fc52d82df0caa19745e580bd1bea283c50987012aa537d632a8bcb017a0b7c52c870100c637761a882bd1c8618c40a58df4817b282c5e5865d0caa0b7c6ee8c5526ce3c5c38780bc9bbb0b7c031870f231637748f8940323de349c54951f1950a47c4543518b85be462a5e5d4571795517e52e91fb007d2f2ea5586290c4e517c3f3865d0caa1f4c3298bcb007e1e8498b829114b21c0413d95078f9a369e6d387c6a8bf1f9c3298c5526ce1e4c3ae945f10612f2e01f8a6114ba2f2c5129093138552ae31486270caa194c9cd8a49007e2f2e3f38bcb262d05fe52d9563295605fa8fdc3fd23f552ae5058c510c12515c5318a61295651766078e60a8af189c31493e3807e3ece3f383fd262d3b16a2e89729bbb16cc00c87131d2218c40a4813f1bb937061aa8dc09a1f0c6c68882eb03423b120bfc17f141533de3348bcb8eb64eba0bfd563148a05fc16f8bcb00c61c3c67b8a611bd2541a67bc2c505be343c62a806328ca1c3c05e8cf69a1f3ecc53d4bcbaac605fc5e58c5514c12f2eab187e7148a0b7c5e5889f2352287c52c889594660e2c44a4bcb8c52189c50f87e7058a0e2c52b803f137a2f2c3d08d0ea11b09b43e54c558e0231548468f6c913f1c342d98d7c8d1b3d4c34644cf8016003416e417f941618240bf8a632442287a0bfc89f0c5229143f387931062133c9f184cf07ae0b7ca2b94ab143e29644cd817f118e28cc4b98de913b1559638787c6899f0b1426753e384f63d6a44fc80d27c61f9c44f8701100a0c641628a452956266c26788d306aa527a44fc2c521f6266c4638a4514ba287c52c8749099e25cc8a889d91bd228ca177c9a71a8506b642c885d1072227c03482eb05de0cbc0d6556380b6297a5f0c55f17c155860b2843aaabf01c42c34cfb8dba33ea86fc6dd21bd219e3c38866a657006499552ff8dd64bfaaaec6351cd1206640c8deaa5230efc948546d8cea51b2aadc5690b9955665ff8db29e871e8c3f3882f0c3e19bc311883102962f447a7803f052e1d149d7851524d90cc61988f4287cf0b2c1f34f5b8ba63d6a923c0f9248d4cae2d4932aa6d31f649b44bcb86622f2a454c3351151541e2f095588f871f0c2245373865e541a978c2d326e53f562ef8fd49033206497852a5805a4a92948c0292521551636c9192896b1b8c25a500185a64002794c6691e512bce3138af2aa530fdca9441d58dba07529c7c02d271d1ca60168728a8db1f7ca3653bf85b24efa99fc65d267d4a36006928ca3930b148e44cb3858632ca0c0c0290301019e15b8066a94f1dd47e850ab8fd642aa92ec66724b951e636c87f6a3cf15e48f352638fd6498a909c563242539ee33b8e7aa8cb0d84a5353d7881e51e297dc2df27ad49ae2a284a0a3ef0b5497d51af807a49aa89bc59d226d44363f5910c9fb3199c7ec50f3889e43ca88fc275223d3eae1a791f69e3f1d8c78f4efd82aa18e26b4d067197d23763c181db2739106e154841a8ba71d6c7d5420980de320a101d36711e9016e02d8209289a3bf405e86691ed902f63ae881b15c2099c56785e12ab209b472084a70f8e1e5c1389465040637a42d981e91006202c26c87d90fb61f7405e80c70e8606642eb943c84071d7440d8ae104ce2b3ca32927917d21784aac826d1c82129c3e387970f9e09c41c485ed18a2024450594a70ba61f643a185d700c61f743ed87d90f9e2b3c8d783190ffe13641018199001e017c0498a631ad223728d7c80b09a608722e9c80510060d5c269821703d6174c33b91ae9dfb08242f08efc98ab31543b68f6d0cd62b84138826d1b1e4d543e74efd841249e402d944d1dfa5564aa28a0aaab317ac2f68ae11782206caabc26d286d55166f48062a86f1f3c72085649dfb082493c8be900b63144a268a0b294e49e40318cf7948a17b45708bc10572206c3e38e41071209c43be87b1053a085418c89f314c6208c4d488c705d601bc4de405b841217841048c5124f246e4a2687e7100a2c3475d829f07ae10140a1805b0fbe159c7b68cf706320d5477e4f6d8bd61db480a4efda6ce2fa43eb88d7281133de5058a1f148a27cc4de8efd14ad016e2ea91b90bb633dc2f585ed00b613fc5e0800d08b650da5f9cba5217a3db258ad12f037e087410c82b103d523666d289dc84130824a268b1511b20d1c5f98b4f0fba5514aaac5df166555161819525838249a2897c1b9225d2fcea268209162a23641a38b4f0fb2469c5f586070a3a1a8a46ccb1504125514530944d08922fa4a928a45141627cc53189bd07d60e4c037831f05d6230c56188d928122fcc86b8b9b01b616b4a9f52458b664912aa9c6690eb61a8ca01945b2aa3435c15e84c90f9d5516505944d162a5514031954f857a4c1e1a89306aa8b1f9ca898eba962b) (ReplayFast.packedGroup 6 0x3b6c24551838e125532882ca1d193a27c284dd20f0bb5413e51389ed13a615cc5144e3d86360c8c4e74c9d86363272661ca2713a64dc45144c5784e6072a456c7131005174e13a83d48883147c247422d8fde132ca5c8a5b148a08b43f784cb088229646288a61115a27cc1698dc907560d1ca9483050ba6297471e8749070a4544a3b908b1465174e6e489270ba655e4007947f038a1d8456748ad94ae298c1168c5114c2296c2208a590caa291420782c30ba627640d386dd19860c740eb80d9114a25344d381f12306075470387891569174e62882bd0e1e4c1a220c22d0fde132c62b84411b920eac1a381b903821c048e695290fb2174c978957501f21dbc007847b0d45174e0e081b90ba655b43ad803f280e4fcc007444194ae298c1168c5714c2291452d840f0fde132c4f98701058611046b288ad13b20c740eb904f0dc628cc84589bd00de41841c48ca107ae426c3f082d905b650b4773509b86fe0e0449680f101f22c0c59450619f26204a7e3cfc7190d413e52d89d903ae0c7452e865d1aca0b0c531944f1aae25344aa86130c222e5447a88ab11ae203c705830f0e9e1d4478683f1156a07c2220c7010cd2174cab6875b088241543528f81007e24b46dd83f901ee39aa72ad47f06fd38f672a947e97cb195436d8be498ab41844d448f386a616da456c22d0e02315caa744418e020af4aa88e3c845b1fbc26594b9143e296c531822d14ba35944568a610882296435fd04f1af5110652288ad14c2298c1168a5d14b6197450f87ef0996315416983e1219a26a44d3891f11a633e45ca90b9101e204c8bd874f0ea20e2442e885911e627640eb92c90d7e210478384410b0923ce0df936e915b49e462a422d94c6287c52b8a5b148a31543f784cb24f22984abe8a590caa249c11689d90dba07444a7832303ae09643c4878b115a26a44d388d3172a414c8bd87d510d62172456c3e11c0e301c559953915a226840ad83a111e508b61f08a5b14b21954522871714ae0b4c1b081ed069632ec116880f2476266c4ca86130c22234c5b188230f1621a443e886b07c21f542b692b9062e414c192809890d7247c448841b8b0a0b3c166909a845b19543a98755083626a44d3891f172a42e4409917b0712217442c90e5060622b4030819b045a162c4488465220908b643e88d307c21f542b5884103b20c5c829886b064a08b4018809888370f844118bb51c0e301c3c59539156600dc4d08ad11182213c0ad83a1083555f63f784cb18aa49e416986690e02174cab6875b124e55ecabb86a5007e03dca03800f0afa4fccabe82ff2afd501e23d940711f156063f38d9ea69f0b3c420492785a619dc120957b269e1e5401f80f7070a249c89853f381f215f4169803b2afa55fc1809161096e4fcaabfc0f90afa017c7389246aafb01e404d805eaaf71e5c11f934eaac7558c01f5579a8fe07141389160a7e703e42be82d31ed2176c1b884f327e536ee3b78dba950319a416981b9150155de01481c1165155d6898802f01e24bc2ab9c55f09ad55c6384834b25355596169913122660c140e08083005d431e35481fd0d4931563f784cb297227cc50f8a5b218e298c62a8a6118fe0e744cd88c72ae2359433487012ac955c65308c7f209f413c4ca556f8452091262acc55218d55b63808f86aad718a4ab4c4031065559e4eb832f26f60b0c8294f9f9f3e2ae2ab2c75b2a861a92ab1c4032ac544ae9de912b2ac703dc98780390c52555498e54618b661c4ca30555589f61222aa9c4fb0e89538e7648d10a18f1fbc265911713e62984a718a63218e2912aa5c2db096e08a48fe805ea18f296c52b8a1f14b231fc32a899b132a247c4698b63218e0b0c1f0831b2a26381c1888823176a01347575541904a20841eb877d1d15376e3868ddaaa2731fc830899aa9c71fbc26594b98fce54642ea929f29714ed627c93b505a12c2e01c80f70bb6144c72892070c0e0e1408e9247161613fc0068244a97354649dd8ebaa86b16b4383880a8c8b016c310861d068e187c38093f51016538c3228643286a0ad421d829f0f9950d63d8840d286904a652d805b0c3a49e430f83470c4218245318a6114b200fc09482b5049e555421e54ab966610f2804d00914154fd63869456a01327cc9fa94b900b6187c30e87012a8e515c8048a60a8af16b42b1880b224644fa9faca5b13e649e402d861f0c3a18843048a63143e298452c803f24463e243a3874913522974469879702fe36944ec44cb8996297a75cc2cb1d714fa69f485d52542492c98b53e9aa2620ca9bac1bf2a953e1e3348f869eb705740ad8072960b1c0435144cb9eb62c1452d93751416016c9f493f50c62152429d8e5f24f2103c304840d286a298c5308a591cc2132c4d387c5172a35e2a1ac701068e2d3c3e287dd0ede50d45f553f5a7d249e41a3805b0c12052c09f84370712298c530945d10254fa6a2b805aa6eb016c4f5945700c61c3c6ee4b0594b6282c7ad8b05148930be5b88b9511ea339457a4b0580b62c149ba8609185d2c165829375a4f227ca582c05b0c52189c3f389f31b3e2c149ba941927e94dd602d87e70e1a201418c8a610c4e18a43f38d9f27d22c3c20282912a821d1c3e34b058fce52ac5308b050f2620c42028291052e261c3a3915114652c1633d90fb1336234c9ba929d1609)))) (q (q (ReplayFast.packedGroup 6 0x23e404882d302c638642058f690bbe178c8988e55275138663d981fd007612943d889270bbe23fc898800f1d2649a20b1c22d185a05fc048953111f2058c2b0855b007e44c416980f7070a178c934947f047234bc979416385a644640b18e1908163da498c87cb0bbe178c934929d84e64ea270cc2d30076386409e86510bbe178c93485b1100234bc9d481b52a65386607b82d3045249a20b1c9270bbe3cbc89887cb2a7a0afc749800e812308b488c953111f2058c70c87b90f66102c01d813d0f62194472b85e324d216c43fd809128fa3dfc923800e9c33058c1169119185a05fca9888f90dae0d849b6840b1ea203dc9838e1924d209bc1368263070a1f8439f8e03148a4ee452e929d14b54c1e1b0817f185a08b488c953111f24db47a881630816051c07b83d70dae1ef493493731c0629149dc846b272e296c4cd89a9260d4dce1b0936d04721cfc3f0946d070a01841c49239943e56144f94e199ea21b5c11687cb0e8e3cbc7018a452772454452d4163845a4464616817f2a6223e436b836102c61df4ac4936d1ea200fc3ca8e03148a4ee4584d3c12725058e1169119185a05fca9888f90dae0d849b68f5102c6386415f826f04da098c5f883831c062c245224f51951e294c5218a2f150e280c4f4839d1c7a0b0c7a84e19845a38641b0936d045a1f2c7978e03148a40742e9828307062c269b385d713e600fc4be8491161248e49c09393127e2cfc4ec926f14b548e68c6839d143d2c26a7c950313b24dcc50f42839c1e2c24006803f094625f20b1c36102fe30b411691192a624db47b488f901ee55549e38e03148a48e41ab809d029a058c141864b100d48e611691192aaa03dc1b0936d0dae16c40b3814d0bbe49a4892809327b608a440385db05820c6426f92392b2e4f24aa68310ab2f48e48c68311270255364688941272548e6a7c95030efe2c4a701d54d143523e60bf822d1c0623e4205803b01ee48e43d88e57124e003c2ef926922623a4a91cc2d3261a15848988385247209a493448f9845a380caa382d302fe30b488c8f69263223e4ac4803f1c821e5480e9269011a1ca247cc2d30a361f1c89888f90ef6407413992f29c0705fc11691192b2e3c5c1ab88050fb61f74701840b007603dc2ed92690c924c3469e87b10e7209b41c2559782fe007c1169119185a0d842d8880326da380c1eb840b0076059c0a380d10bbe178c934808f1a5e3a4c70a838904da1f1c3be918d23d1380e3ee8e0326330afc131826d06fd380e3ee93192b1200fc7209269223e380aac4c03b2aaa1ec298cd30d0a36156c98c912482ff08b4387908f003a05fc30e8621007e0accac4834b1016086c321829d0f994d3613981c882ff08b4387908f003a565c159817f0696566410e417fab2e0acc01c822d0e1e423c00e959b21464d34ad0817eab37565c1598039007a08b4387908f003a4464acd88032b3a567c8f995a1842e09cc934559f8c921f32acec2b32b3a08b2589ca5d143e27cc52c8b1314c156763879474ab370acc38787dd2b3605fc28d912501e200bc2e9820eab3700e401e829923e60e1c1bf821701e23762acbc22d0e1e423c88c958905a60d2c405959708163da46d59599837649a2acbc03b24d2192415c8d3cab2b1f143e6826f24d1564613485d307095626116870f211e446453091cf148951d632487cea39f287c4f99093a12626f2616c22d0e0251d430e86212b12564401f91cf185a428c148829717be1f1c3b8925a985b5654078947717d61ca40178561185a2f7aacac2d317660e1c898828d17bd473e310870106ae3c5c4028643239e428cac9c2910f995646ac4822d28ea188430e87010b62551c401803f239e428c14886410f99563e0068ee6a39f1f743ec91192b1e03c45948dd9239d563e2f18282ab1308b4a3a86210c3a564aa9fc2c313e551d6380822d2232563ca9f803d08163da4ac895970bbe178c9348beb2b1239041ab826304da51d440255918e02178c9348beb05723902a9fc22d2b1e5644aca953f0bbe178c9348d2f2b1154feacb870122320d5c01f8f17100a1f643ee953f01e22fac5948dd9125a0dfc32493a6ab2f007c38091190b62551c40187d90fba54fc078934b1bce2ca40688dd9125a0dfc851840b052219343e65595845a564e380908f003a00fc1598bdf0bc60acc3808beb005e05fc0de91f3042d5646ab6875b2a7a317aac7c701045a00ec01c80f72a7e200cac787b10bc619245f587c4ab1f55b472b8c5e88a7114c24342ad855a05f2ac6c115087946961a991a4ab1719a411c87650e852b5ea728ad70d45471e16191c6ab1307049d45587a17e1062ac2c2c306364182aaace5701ee3da4987800e9caf00e401d9554995f0d5472b455193d22a1c657831d034e0b0c2a84d3386a234caac1c1eb043555fe01d803901ee003c24482450a2639aaabeccfd1cc9236650688d914450bf617e8462a9bb537452455518cda475a231c4630709553e3e787c505260afaaa6ca3914764e644a789d4aa531b8c6b64881858622029b6ca51150a2904235936ca7e70acc10d5377a6ee35ec9f98a249eff0b647bf54079386424c4fc4c03980632e29f9c80f18fe4ddc3a489f8a7a726e44e3929d138533369e98ccc965b0e745965371839a066c10b50938586424a983c823219a4ddc9f3520f8622) (q (ReplayFast.packedGroup 6 0x2964522858508d628ca1ead1171ed2016c37a87e907aa2c2416c8c67007e03dc1c0880506a610bc9414b09a22e3da402d86f50fd22c2400792072afe23e401f849b056a1e74a8343d5a22e3da402d86f50fd22e0c00682d918ce00fc07b822907020e1c0c4818f0da2128408f83d5188e0d34624c09d02f20532623cddb1b552e0e88b8f6900b61bd43f48b09001e15ec62384550912176c3ce80f10d9a181c147851a96133da45848e15001e03c49728b82988f445c903805b0dea1fa436886cb001e1e748f9857b048a03dc6168e5107052ade24f8ab6985b0b4c58b4c0385b24daa349c69314792fb616189f8966f294c5218a0313d2273486d8a8696135554869803e92fb126c946495b8d9a078c0c79501007d23e636891f30d951ef625088eb001d15ce33384a10ae62c9a322c5430a7e1b2a2b9d4270da1016e116808f0c3e016c3f3905b0baa4ef22a8c34d166d08f69cc8a3a817b1c3c84740918a7e1352047c22d0fde023c04880bd00b627cc30e93f4812308b404785ad047a4224845870d0ac60d1c8f7861d242a10a404842878b5a500c224918a812316b438388030fba1f64a0185df25c24494048837f01e211dc496802f1d3e3e5211ec22d011e16b43868563047a0a0c310825d827a194211ec22d011e16b4386880304ba1c346bf861d0c4208f48f84283a146564c205425d98ba177c2e89124839709a48b04163aa42118a094c2db17d902463538ee7125a4652047c22d0fde023c05e900913e61914094408f845a023c0b182d31b920eac1a383050396097400e9477070a51fc387809084bb11248d2870f003d072ea928dc882c7023c116911906c2072c1fc83f702c6114c9b6803f148a09743ca8f2f185909766368a63297e0a1a0b1c22d0e0200fc0b1823d1c81072e1169119011e09740e5845314c22914141877d0f2e31b453182878aa22c2452c4283811e09740e5822d08a600f488c8a4514c2129415a82830dae23e45318a5d1bae0a1c2b981cd0f67087c15042878aa2297452c8a5b18064e4a141c2b50a361f34326817c83970ad4116870103962f7c14c92e102fa0dfc0b787dd17d637e4401425d845a4464047836104ba1df4141845326da54c4ac4803f0f2a0a1c3d987bb0bbe4b8421c816f005e29743de821f148a298c2b9d3670ae6256c31d87268f7b3ebc9c7463b8e922962143c22d22320974047828308a654c4ac4803f0f2a4d9c1b0936d0efa058c7208747050e297431d895b0e4e087c1bf87dd1faa200a31dca4514c615ce52c8c49260e15462b989ee850708b43808449003a02447c087b102c62f7c72092e11be62faa12ec22d2232023c0e58453003e18ec36b825d26ce1ef4a988f69013a371401f8c2d0e8e407414185df25c20dfc16c800f287e25f44f98491148a15442b98a5914b629743bf8ce68ae728ec51e8a390ae62752616c55b1fa249a23dec7c30c424aaa12ec5df04ba1f843f19531276a555401f463b845a446422495311ed202746e2803f02ff156c0bf44538e1e37d4847801c839708b43808449003a02440bf856125c208f43e381cb057624b48ca81c2847b1dc493441cb8e02363c22986a482ff1f340b1c2bb24d102461a8953521ad023e616817f0122023c3cb816314c5023e1168c2d02fe023c048911903960a4414b823d0dae4104abd89270bbe19d4898863a847b146c3e3913124b64584014929c839700f4252822d047a0e240e586d711f22984a788a5314862a1c6238a94839708b411e91310ac2072a11ec2d317660dfc07880f928fe4bca0e5ca63007a12943e687c5051a1ef40b1ce0329e23124a6c8a7e811f02440bf822d223230b41b0808f0f2e4db47a88c6d29e1023e048817f045a4464616836102c6182470c83d705220a6c14b936d1ea2023c36b88251352269c4a188d3172a072c91c823d260e380a11ec039007a08f4567800f22c20e24780523994962874ab389f09e03347441241cb8dae3d4401e84a50e8e20441c493c922c2072c70193931489072e2ef848f0395023e1b0822d22324db4304801f0f9a1f1c32386430e8e3c5c40187dd011e45841c48e93904a303c4084e1982c608b43208e18811f396c0688de7011e046c2314e558fba1f6411f8d6e9c33058c3048091007a12940bf822d223230b41b08e190dae23e49b68f511c0629146669307135123e611f85df0f7a4c4478080f911f138663e687c5051a0abc3de901d0ef6174c28a851f06fe45843f087e305b2505a3dec75f1c2a123c078934711f1058e048817f045a4464616836102c61b5c70c83d7052e4db47a88e55279a1ef491c8e03148a4ee49838e93209e1d2446589fca47300f42528039047a23fc39f92e5001e1f8407c9161071248e4030805f0126287c6b889f29cab3d441eb93a70e8e3cbc7018a451caa4ee270cc1630dae024401e84a502fe08b488c8c2d06c23da470c93cd11f24db4a788f50a60f250c9c98a589c3349a411882af0f960a8488f8e1882c702440bf801f045a4464616836126da3d440b183d705221f1c3a38f2f1c062914749ca59189239562359397209e26a44cd8ab924ae208a0e5c039007a23fc3b0800f039619dc9df4163845a058c01c91191ed202842f1864d0c92023c0688f169c3337840f348f99d1623fc00741638f9a0abc934409182fe30b411691192a62) (ReplayFast.packedGroup 6 0x261e043834d19ae16ac1a68aa503fa20221b7c5a716dd091e5f4899b1342231c4278e5f16c907dea5c81f7181a187c96687e70f2620c42ea8e4f1e5e0a5c148836f130d07de3f385d503ed08462d5903683ef52e410885ab1afa179c73e929f03ed0846a5c8e7d1c9e1f9c2ba8f2f048e56041088f51880a20b40a185db2142426a123ce4f1cfa3cbc3f38f510e0220141ab8211080a20b41234f519c9e39f4797877d259a1f9c636803f0c523aeca2683d7100a0c64a474f2f8fce2c344188629080939f62ee8e4f0fce179c9668d990f424c5c14895070e1e298473e85ab182e201c18c8f01a93a534a73ece4f0bba4b343f38d990f424c5c14895070e1e1c0450f8b6d0bce536c5304e6da9ae284272fc39d05d122b62d388ac9ca3189c5ea4b538e0e2d4a727ce4f0fce17549f14e4f8c520ffc75d4e1985ae2c5a3d3c7a7222137e625088f89beb191422a88f89bbb1e9c3a24dc580b61fa4141956b0506016c3f495191ea936e6006803f09421ebc73e4dab869a25e26bfc4011d0534b63d7800f0936396268ec40124c5256e3d6849f0d950a0e02d81b312b619c4339866f050603dc0a58d1c9627447c3e4428380b61bd44ad867303661fa41418b131a66201440183530c62397c2db81e525692c4e141805b12b619bc33987e103663fac07c8d2c8507016c37a81b305062c4ca98428380b61fa40d986f50c8618741418d7f007e04a41468c589aff016c7f5895a9a5b397c62e4ce791a6327262ec40b1161256e0d9860900b61fa437a9117161231740a58ce70fc6256c9724ce783663174310805b0dea1a4c6ee814b01ee00e43f48ce70f224c3c8414ce780b61a4c62e80390366188407b814b0dea377467387e923ae347601c800f05b622c2673c6f50fd200340f286d109362f34657c8f31009317602d87e903661bd458486930c622c24a978b138f3a0ad462c851b0c8e05f2585cd1d1041123e28e848e92db51fc1c246938366182402d87e90dea445c584869305b2319c01f814b12b712dc4ad83890efa298c58988208d27016c3f481b30dea2c2488b860925ca30b4585879107aa1b349a881cd01e21a4c4b6800f09f61cf43a38a63128e26a44d388d3172a203c62e4693964a1a4c01f4b0b80b64b94616911703662c2c01c8621240e3944122904898bb28048da8a2c96171fa437a8b09007e18c43ce82930c861f32584c5450a921b2a4b6c1490296552a458d56f070d1ef62d88cae8d271e9c11f8745025225b2149c293051e1b32321c6431005122614a82990d9906ce02d81b309121f7c33886730cde1bd434987bd049a003a3dec79b02fd1a4e33786730ce21f7c349824d1fd51a4e2f0803b007a003c2058f68891306cc02d84890dea1e6c2ad95948ae711ac0d389d4891306cc02d87e90dea1224004800d05b2319c01f80f7100a200c2d685b10f7a1284368818f070a0e1c21083570bbe44c2244c1b300b615cc972824d001e49a4349848908aa22c2349c6f50fd20abc3498c589163016c3f486f525ca06cc2b9824d0d9623e4368877d0f3a03dc0e687e5058246c44028803017a0c64325809d029a0f5c6508a628d27192440145738f2213ae93483d584721d8439f427ba2be1a4a0d9c05b222e06cc3ef86730cde3fac07c824d0bb6481c01e84eb18b9093607c85728367016c37a83d50fd22c24004800d05b2319c0d9803b0f36412c61e86cb03be061c0c792fd003e102c0508dc90f9a10ac213842310160e148b185b6836709ec02d87e90dea2c2463382d9001a445c1ea83d7164a0fe407b8b0b0ace06cc12684a11162339c89883b3223e157c15f8d2d1a5f1b1c3e44d2d87121fa4366877d18ae298a673c2d900120e140c48c479f4a4bca458c009069606c4623424d85b205ec37a83610fd21b2c47586d10efa061c0c7838507120ed45948c5714a628bc54a89e915362a1c73683231022195c696899b134221ac42788b1049a105a62bc8231627269c5ca91d883672c241ea911705b2016c3f486f5164a0fe407b827b18ce00341eb8e51070a087c11a8189031e1b4436684a10efa2c4c15f81b314c6208c4d38b9526ee29820d9c6f503652c4e37a87e90d9a1df45898a6314b2208c52e8a61134e1d2432b94f696271bd43f486cd0da236ec6298f9509821edc10b49278056393a13dcb0905b2445c02d86f507aa1fa44938791048239ec62b86cd0e7e03c459281df0e8e1d6c1c283f904f60e242b38a4514c2203c4cd8a59123e231c2c3858513e6538c50f4b0980b61bd43f492e516121e6c32286cb0bb6127ca094b09a22e0f5402d87e90dea2c941fc80f7161230b45858f3d0bb60b6c26f800f08aa1b2c94686d10efa2c4c37a87e918a607ec4024b09a22e016c37a8b0925ca4ed2584c05b0fd22c941fc8b0898bb181c122811f22c1315e27c87a5163d2e0e11a83848ae74be4697427b85b2016c6168b0b007e53f462b90d283671fa44028803001a00242b9827b06ae23ac0ef81b3098e085a585c05b185a2c2a584c0f71cae003c2be8b08964b23e45e88b250d992c2602d8c2d0bb6394428984fb0c0e003c08e82db08c6491a1ead1171ed2016c37a87e91fd60f5401d803d0f36412c61e86cb093e14e400782d903be063c6f0838701e22c243e6842d10092c261c486f5263236e45f58b170ace2984409899b123e))) (q (q (ReplayFast.packedGroup 6 0x420c8eb4de58b52396c066c0d321ea00641ac40c3a542175406187031606539495740c38f4217540fb85750bd24abc2e782af25f200146f283fd0f8e447c21a84391d020334061859e9bcb15d42ea85cf25f207dc00292af0bd2179c3139023254e297c97c82af0f4237948f8c46f23494186995835901a5379654e8be90b52167c030906126fe006426c84911cde11648f8800d039a0b7410b87e51bca20ac1505061950a4f2483051f1a72636b48f852f99fd64e3a953d2af055e173c2e887a10bce17540fb8575080208c492f92f91cb60e0c15087e105824a9c22e8389223e073400284910f92130c262808b0b3e035c030831920c24e4c4ff8a972106421a830c9f920c22a129c9cdad15122a343a49392a6ff3e4c961898526fd458e961937f130a2314a7d905b1532458a82dcbed20b54e4e71c8a8ca71f423c61d81e3001d4de600c913ea547447c9514cd799ae558a9bbc5a915494dce01d84f924114db697d8a9d13fd3b5e3858ed6a6af0c8419689b2a2bb2fa454e89f31416457453053518de2199ca7253478a7e115484d4e4d869e3932890c1b92241083e200820ea6531f644194f2f8baa16a40048f2ea63b100c07b8228a62b2f3c51651f1a3e22842988d13104754c1e169925ea5f31744957953722214a9e7f5908ea53f065c3f2529d8a1218da946ca930cae2a1288ec63714f5423e24d845c96471bfc10a45d58bba1752497c6a50f920a3487745d5925e44743c9928d164651342ea803b0bd2179470a85650f892bce1ea92ae8bab24bc2ba908f15e61f642ea508f964607dc002892f0bd24abc70a803f125e1e4c88e908f106e1f64994508f852217a42f28e15211d4a36497911d25071e4c9578cd707aa1f649de8836a4c719a4a724cd78f5213e458f8cd6a23b24bc313861f0f262c8c0fb80050bd24abc2f285cf1c2a159482ec74104c61f22497c5dd125d365e20094ba925f07dc4978a5e9a9b4fa43ee84f507f620d43cf905c925f35342f28d971666179c88e8b23125e5134957857509ea0aeca1b874704e65044931879f007e0ffc21a83190fea4a064c28b9524d7203c53052638f9a541c81a85372411365e6a68b23125e4474a2685e70bca4abc6cb918513362eec9315265857206ec10e52638fea0c643f891a5255a1f84abb90091546289a8c2d2af21f6204cabb81c10cda19ac1c48d0d001d365e2f38a6099c315346704d4d8bce4474591892f289a179495785e91a9a0aec53094370e8e2fac6cb880e9a9b2984a69899b17761fc43fa8d4d0dbe286c19989eea23b07dc2f292af125e2c8c88e83fb000a0aec41a88330f3e1f742b28e9f0f9d44762f292af0bd207dc88e85970b3a461416991310e523ebca15830508064d2c0dd8177003e53028c2d11d03ee179c2f292af125e2c8c2ba8005230a4b8c23e9239232b003c8b0c0f9049a4de42ed85370f92098c1369160a23b07dc2f385e5255e17a45918005232a44c488e92e3262a1aaa88ed2510fea469418c911ca4b7007410b5195964607dc002918525c65394355866b1bb209948b092a6a30b2a748c287f49e7f25c43c74c35945a280450b83d9145a465479f8c34a47319b40db86a4a0131b6436f8a38925f07dc52f8b2303ee001430f86270c5248e459181f7000a187c31385e50aca4abc2f485e725421e8415790090f92447c5f5827308de1fc43fa8319125e4694923c0870615402630f86270f4210048045239807e1e8415a95068ff31fe454452158572087413987c884770b6401f823b277a0dfa902c349253547c64fd8393151947be5428a0119a6279a8ecc0f521352c8e59187a30fd620bc59186270c524a848ec84fb0942439c5e88fc0a3b319bc6ee82971f81475e7e48a2aa34b4b3c3fa4f958fd600ec7ca4d9793362eec3f8892f925e1fd2554cfeb1552003a497c92f0dca50e234dc69b03f92c8e5a38d970dda2c8a6cbc5e703ee18a43138d9723ae00fc727910d234a11bc8ec8a3f15061ba44f251d9a0821fd419589dea3af179c0fb8d970dae4a848d2d10d08de4d5a7c9c8c5172a43ec9e78a849c9f1fac3d781e10d9a36e67c9860096471fac31386291b72199c591847d1c9d465650b93fd1459365e3f58d96a3174f24850d0a11af627f28b6c813150a458e500946f21d12ade3388ab7007d44462009281001d4316333847d2aa22b6c3f250a19af649920e5c00f01f2176c29b853f0c02079415c87c904ea072a4adc7eb0ce2256a6afc1651abd423e2b287c8a1072a445418749152d416e54293c92909410637286e713a9402695785e50ba208c4157856516260e0a591c6290c4e1fac33394e50d4e23e498a81c325422c8c0f0931e83ef4b340fb42479342231c123884f218a28127eac49b09a93d9e2a784ff213600ac9024e4f8c4e18a46fc41f783ee393c3f38fd50dea1e64728882f106218a4202829b1ece2c927eac1f70fce365e2ea87992ad6365c01f4faf85a650ac1d9826507093e5641b81432136176c22a8e589f2719c42504f818fce329a7b3c6010ce249aa7aac79916193cbe2ba800b05b603e498e809f0b32017a624c40301ee312266fc2c3073a337a73ec5750bce022c92f8f689cbf0e74ac24cdf9f262ae266bc5750c4e1ea427c8cdf0bb619d4a094b6fa2da26844278f6713792d96005800d05ba3972552c07b0b3d) (ReplayFast.packedGroup 6 0x1564048942b254609ac3e440918b32137400d82b90f921d1c94081dc80ab02e40fb85d5223a179c2ba80550906024427a8d4d255e0aec621803f1e7a4c2444e40c3897e361c2ac8c430f8a0aec3bd40918baa015424180b90bce07dc2ba80910b3a03ec3cc84bf0f421e7c2ed854f025e030c0db81af803243d207dc0910baa015424181b700aa17a4048859d0baa11d405c81f70aea03ec41b8f3d0aea25fc7b3823081f701542cb85e9012216742ea8475090602e40fb911d0bce15d43f580c3003203ec01d855904624eb426d40fb8aea426c7b38231027243d2048c055017215d404884bf0f421e7c1e740918baa015423f84750906117c0fb85e7017244742f492af0b3a07f407d8231035e100404885d50aea1fac61e803f0ce6072a0d7c1f706b6175423f81fd255e11d4241911d0bce15d47b493b7106e175c3ee87eb035e00fc2ac800f0a9608d42609215098d06be1ad800f035e08bc26340fb8bce15d49a580a105b656448b0409194be46944c28941172a296453087f90db251ea02ac0b903ee175488e85e700aa03ec04885d30f321e7c95782bb007e0ffc41987d929ca447444eca5f14c222743fa87f128720c8492c489d930a26345ca8d31101e204ca57874707121f3c70684388ba7175481a92af0576310c01f409180aa02e40fb85d5223a15d42f492af01222fac91c94e50d5619ac135800f05421e7c2ac87c88543476401f4091812203ec0db424d94f227fc50a8a9714562724a2c90bd1ca506de2f381f723dd024695785e903ee175488e857501222fac91c94e526ee4a3a048c5d50b5203ec0fb911d0bce02443cc879f036d02462ea85a901f6015405c81f7223a179c2ba809100763e540dbc0c3054200640db4247a68e176a0dbd2af03ee179c07d80c30572015405c85d5223a15d4253800d08aa167c0f585db00c2086c06d8b93063230d464090fa812317542d48575007e02449bb920881f7015405c81b701f60fec41a88330f3e1f74957931d007d06de0fb85d5223a15d497186ab17c64abc2f281b70cd6465207dc055017207dc2ea911d01f617a4123824d0f3e312401f424d83ee175488e80b9048e03ec2f280550bce07f412642478bce17542ba8f2f048d09361ad92af0bd244742ba803f0ab2174c126808a8ba7006c26b849d0932003c16c8235098f131ca2a89ff15062a5c8418923151652f44f244c7a34a26145ca92c319be0e248c5837f07ae38fa126c559057248543e484c70ba609a42a585d7287e227207dc0b903ee175488e85750b52179412380fb01ee100c8928832848f093407c80910bb503ee2ea81f7223a01542f485e701f507f607b8403224a20da07dc5a902ee00fc2ac84dd09aa0064248849d01f60d6403080a101a503ee9b38b93153a1fd44c28b95118a416c96190a114022a34a378b4113cd02462ac809080ab07dc2f380b90baa44742ba803d007213d42f492af03fa03ec00580552136036c9d2823116de2fac9a886ab033606f4a2a92c729a6091c4cd4b6fa3e2475a118c1770b52418207dc1fd0bca17a401c803d017207dc2ea911d0aea482427f845b15ae07dc2ea911d0f4200f42f28039017215d40fe920909fe17a407d9347046213d42f380c3054247c453c89ff142a2a5c8418a2b25f60f645b742a18b523f82061d37f018508c63f58e5883fb4abc15785e9017213d43d081f70baa44742f385751a3a1004118883705421f643ee81cd29ca083c1c4911f1bb21f242a681fd06b639f4269821d19be29e44ff8a97210628ac4e4815d1f3d337e8d292c3130a2e548b641fd8b52167c03081fd172727fc54b908314564bec66f41fd953a1fd48b189850032231426c905b09224e4a061d08321a102e60fb85d5223a189c31480c3007e1e8405c82d701024abc15792a30f8d02e60fe86270c52030c01f87a103ee175488e85750bd24abc2e8859d055e2e4c1fe87c71062447c3ee8439086a017c05c8e80972707dc2ea80c30c4e18a401f81fd0012002c88884830c12179c95385e92046179c06180090c4e18a401f800b22224abc15781fd0b3a165c2ea87a10c1207dc88e906101261f342a684cd22860c645c989ff142a2a5c51583d91ad52e4e5c987f4a5f3078400c8216a23b1bdc00250d193fe28545418a2b151643444f241fd8baa07f438186270c5200fc3d085e9255e396e5f582af0f8d2e4e4c2898d172a34c4a69911c83fb189c31480c3007e1e842ea81f70aea17a495782af03fa44341fe80050f8e447c21c93771d0107f63138629018600fc004800b222218242f385d503ee15d49bb92a681874a842ea8b9308fe11d424180c30c52189c30485e703ee1e8400782d5262216742f492af055e06d49518b3503fa1f248118e5b099a43d49534b938c52189c5c9803e9f2707043554b93972617547c98b0317d6351a7c9c0c3172618a42ea8b4d02ea07dc30485e7255e0abc7c992a707fa0ef421c52a794be46944c28b9507de43ec98a8a7aa3df47c452f4f9388024c1a6f2c6d914b5030e95085d5018611d424181f70bce1e8400785e9255e17442ce82af045e4a9c6f2910d07fa545c00293670f8e1d1c7c989ff142a2a0c54b89e522962a2a7c9d2c327222ac48f74de5a04637941ad81af1f2626140eed1a514bd06be157871103ba06bc10a52a7880254da8ebca15152e)) (q (ReplayFast.packedGroup 6 0x20cc7a8882e846b19cc0ef904a846311ac9cf41dd80aa077402d87af00f62c320eec1dd14bd083e5258a1d14921b6465e41fd972a2e920eec1dd03fa01ec107422f8cce46ca107c4f5039504a65a38128841728341ec8a2283fb00e401e807b0416347420081fd0f42001427a8837143e1f6452e8a61154626146458b95153227cc409880f14b255dc1c487470d4608ec28e957483fb01ec68e812883ef38c459441dd80f603d4094c7a1000a52ec1488c4f0f8d03d603d8b4681d71bbc33388f880f718a4313803f00f603ac3f3931700aa016c33787e70f5618a4313829b052e2c9487387450df6485a075c07b0416015409484cb01d631341fe87ab0c52182452d8a5714c20ad40028f450f8e1f3452c87470a9a03d465f4129a21a03ae02a812901d601ec10584cb0397072c50f40eb80f63314075412994be01ec3f580eb0cde444c105919929da1fd2075c7ab24fd01ee02a807b01d6443402d40eb80f60ff4313805501d604a426587a1056a00149f4851b0f8e1f749708e9f2a0a160a094c0eb00f60ff43048a5718a21e8415a800514c2146c3e387cd0e8e045c2a6831901ea1fd208bc43508764b845998275022e0f4a07ac985131a2e5469888110c7a0e2477440eba21a01ee31380550f4201ec02d87e7262e1bd414d8291179a1804a8384c318b101ee02a80eb000a03d403d84cb143e04a40e5d09522fd04a602a8a451416287c52d927913e62a745f4838b0fea0f647e68985130651044de88c51586276400c8c9122020acc9b8407b94be01ec07a80eb000a296c52e8a1f14c2322c4f9812914b24d8c65f4129825218a43138b031b7655dc988957481eb297c07a927901d609e43048a5b14ae287c5198a610dbe1fc44c2898d172a34c44098639073e055488741c7a01228ec3728a7e81eb03ac02a81cb0996071c0e580eb000a1e84313950705660a4498b87d91eda03d20e5ca5f00f6071e4f98a1f228e06be4f98a1f214a298203dc40100f503ae07586ed0fd6199c3138629164a4c5a075c7eb035e49e4075911d18ce34b40948a5914be297450f8a0b14c20c9c0e541298f42100407c812917660a34898855f162503ae0d7927900aa189c0758d7f038e2a0c4ef8a39150a1bac5d041c783ba07dc51f89e50dd2071a0fbd04108de1fc20eeca4f149a28745048a4913ae294419e81cb871a38da0e3ca3f152e420c235940f152106be3f581af223a36640e38a0b14b2287c52f89f31d8e27620e3c7eb18ce0acc0f081c725f20d6c59141c78f42072413987c6835f189c0758d7f01eb015407a81af17d20d640e38a5d03962a0c4fc8a2527f2270a0e5c657143e22544f941c7803e01542da8629228604640bb41af942a284c5078a07241a195c66e40f5949e28745048a4913e23b1c4eb40eb8df2393a061c2a30f6501ee57085d109a101562ee80550f2617540fb911d0bd24abc70a812f255e01543c985e91c2a3ccc87180c301ea17942f3857500f606bc0e3800f01d60b5c040805f028e20dc3ec933b0e7e43bc68641af80aa030c2f38cd680f74abc02a87930bd2385479990e3018603d40fb85d5223a17942f39283038e003c07581af03ba072c41b83d7027a482c03d824c839728ac50a87dd03960f6412641dd83ba20dc1eb813d24162a7403d91a5130a263c066cb95109e48d41f7407b8b5201ec06641dd8fb21f7439f81eb153a43bc13187f5130a2e540e5835b042a39d20e5c09b23cd06be3c987eb188a19bc6ba813d241630ec39f81e521de098c3e484c5043a0d6c03d81ae838f01540fb85d5223a030c3c992af0bd2385401f855909f241720dbc7eb0cde30f2061c0f503ee175488e80550bca1e4c2f385750072082c27a81b70bd24abc70a81770186438c0c08233055e4d8432987d90fc219a42eb800f106e0f5c0e3808100be027c5a691a1255a117c963831914be1fd4961898512822e54a1886910336339468641c7879a09dc0cd81c7039616a403d91e71c66024c18c81dd0fea27fc50a8bdd152d07765f48caa8397093404f91a500be261403088c522b906de01c803d0fd631143378b24825f0aec3e340f5a542015495785cf0301030e70a94a881730a3439f409180160a8202ac5e70baa07dc2ba911d0172015404884f501ea120c23a847f1a9a2ccc06185db255e0aec62182a1025e50bc21c40f58172024427a805503ee175488e85e70aea2d3495782bb077a310c2e9803f0efa1e641ff8833087210d43ec814f02720c641a194e50bb6006c9a384d70a9a03d45488a7915062a5c31f8a99126d03d696194808123015495785e50baa024423a859d26b207dc2f3848323de02e402a92af0bca175404884750b3a4d640fb85e70b2e44742ba80f50f3212fc3d0879f0bb6153c097899123420c64963949d230903ee96187f281eb02e402a92af0bca175404884750b3a4d640fb911d01ea15644bf88370fba4a8c58887c881eb02e402a92af0bca175404884750b3a4d640fb911d0aea426c07d80391e7a3e5407a8139001e20dc8d082d5036a4da4835830881f715d423a8f672136167495785e902ee358c01f90f525460abc26687c881234abc2f4805503ee175488e809117d63e4a048c1f70bce02442ea8055169a47ba048c5d500aa2d342f292af03ee44742f382d322624c74107803f0f3e0b4c898820f007e) (ReplayFast.packedGroup 6 0x642af84d708e6003a05dc34f003202ec36488510a2e1b2404d8e4d02ca00641a786ff084a00fa28bc711227e136428b9265005d2146388809b1c9a00641a780d500f202ec36481650c62003c24d913f2a9206ec2af802e8d93026c00c834f01aa01e4388834f00320af42ac821b1f56136c0c38499001d18c60d88cc7007d18b631680550c611b160dd82b70e223eaa0fcc5210bfd02ee1a7808302d638ca033c067005d026e388809a816f4ccc2c3409b813602dc1a78019017600ec0b28b15234207e400691f883f302dc1a780bb02ca38cc04d8019028e5524180886e8177026c1a78019017607e4050800903d62dfa0fcc0b711f2026c1a7801905623eac10d81b10d89026e05b834f00321bfc212809b007e127447c80bb80f2028204dc6ff069e006491680b70136051c0b2800f1c66126c04184db09b2145c5998aa7005d02de1a780190d921bfc91680b7007602ec599885103f102de00c834f0d921bfc21280b70b5200fc49986ff084a00fc24e89c90142002c246855909ad24ce36486ff003221442aa442583c20ac410d41f98136003c24d9572817702dc36486ff084a0d3c00c922d01760c2c499803f0136051c0078feb0866126c0fc86d08aab12742aa84d690a302dc36486ff069e006491684730a3e003c42882bd16363a224e4d43309022dca4c9c4d71323147c3e4495b8e162c52364c0bb069e006415e871123ea3eac0c3895b16660d3c00c87110abe1b240d884d70a3e0af43e4821b053a07aa4add583126700f401c82b104362f4421948f9869e006471984db09b205ac28b889d96664c8401746c9869e006415e821b1f56061c362c1eb007a00e447c4425869e00645bf834f0fba0c1c0d88f990fb21f6c00c81f9084a38cc44e81e10d8a1b24998800f10a200fc2aa84d70a3e3a2244ec34f0fba0c1c0d8889d007207aa212c34f0fba0c1c0d890c102e205942128de9126607ac01e829d0fda0154316883492670d3c3ee8f99060e07e4362851a922f0a7428d48f9894e236600580a0913b0d3c9228e330b5e1fb40f58055007a18b427a4895828e1032428c09b02ca378a29ec53d0a9219423fcc5770af2003a3d9c3471d0d1ebe38385a7253118f6044834d0b563d92314c2bf051a0a441bf46278782206a30fc1a71b022de403480712061186e3f48ca68bab0b4c1829133011249ca2e9cc2d18064aa22e8ce65181e534a2a7c39d07c231fc465909d134113be46988ca89d719a43b286a9038206e494284c58a2600ba093c3e116ce32f2092c127024a0c42094ca5327a22a1a03dc327199d015602a812900b601ec30f8f54825304a403d861f07de1314a268793105e1f6493484c78ec2264c3e344c580f6187c3c9882f0fb213aa260c1c10d490fbe3f58d7282ff1bcc7ff412994be131403d861f02523944a2683ef0f3e05fa1f7c4c500f6187c894812994ba1314094807b0c3e0fbc260944d007e296c50f865d07fe05a481a877d09de131c4ec86e110a1131e01f807b02d20ffc02a8a45057a2fe41e9843913e626f41c491c7118a26145e184c7146513be110832b17f22762263c563098d0fbe1f784c5141607f461444d18e9e1d4442e44cb93a60d044db44c7a23e1f3a1f7c3ef14c1131609484c100f60014262803f0ab61e7caca44c580f6100c07b956b0bbe4492260c07b0c3e2d1a237c8f518320c3a094ca5f00f6187c094846f097e513427a87a1106a0a443e38747143e282c193838d1c7104a60948a60897f1fac3d7882e825301ec30f812888df01ec30f8d9687df178403d43d382ca245a07ac7030ac901ee02a80f500b601ec7aa43cf88aa12821adcedd00e50cf607b909a862b1dc43e441dd8cce1bb4365415591b229d207cc20b062103d652f815501ea01ec0ee80f90f5220bc27c87d90fb64d743a293730012090a0e5c3ff28e505560aa80f903ba072c683807b28e603d211dc18f03c903e607a807b00aa055489587a909f22c7c97285db240e03c407c802f001e19d4574415581ea01ec8dc40f580aa01ec07a8315168e132a07ac0f502aa08ec0ee807b062a51345308a5d14b6282c165907313e60d6c19e89d906561b84a2087f507ae262c41a89512a190d6e52d8a5924220d6a1e6d1f51f560e3e0c381ea86b71fd43f8831925860af436c900918860cb401f89c307fe558219ec2bd06862da489781ea862b05540ee807b07f620cc41a87db0f3e00fc07b9125213613bc2ed4221864227ca072c839108221644468221071e03941b5415594be08ec0aa81ca854306fc35541558542015411d800503ba20742df8a4514ae298450f8a5d14b62a8c193865d130a260c4c6898f19162e5485c8ac31a62213c4f9881322f6203c1698389073e1d1c3a7885d004e216443e8933067a00fc291879f02aa219430d83dd03b62f3c04c831482ab055464a90cb0c7d0cf607b840307010a8611d81cb0fd608ec0ee807b0f3220dc2018a61143e297401f8aa3130a322c5ca89f31af6296437692df12b6199c3f580552a5a45ac593423b98a208ea13bc265048908ee07a80550476445c265424d837e0d24181423b94ba03d40ee807b00aa291450f8a5b24f20014193865d13e61fd416189851306263c4a088c51586213c7509117141608ec1ec8da106c6296485781d90db232a4656423ba25249e47b687d90fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd43f48b4f101e43ec3a38d750cde1e4489e848895d3268442789bd103a122c4069234819b186c37a87e9169e0d3418c805f103a122c4068e971cca269c06689ae955f371474b496d9a2a285249dca63143e24ec50a46bf8fbe15ec2be800f03be2b52325c34b0c35109652e87490849190e338844d207d12263f4866f0c5e3864007446fa0be203c6bd874714ee19bc3c890d30d9a08ec39f42f388de0bcc6e280e700be1bd43f48b4f16923a5c50f8a59148a26f45318dab180e28cc78589a888df0bcc6e2805f0dea1fa45a78e970912287c0ae8639126a2d8c6038a6285f70b4c1db881b17823e94089896c85e7017c07386f50fd22d3c17d82f324f2186c18c84698916282c50f8e9714c60b2c75c8c071bda26a44d3879111a611ba179c6f50fd22d3c1798dab091211a44de448980be295a234ca6114c6287c5058b6d17e50bee24581b313b22d24505927914c2295c17d832917e6287a17dca4514c2282c0d987d50ada287c8bf94cd24420c8c4cd86110c26234c75742f385e60d3430d42f380be1bd42db899280bf556402f408d94b227645198ded0dd211a202fc7e90dea336402f800d0ce240fc22a808d0f221b340f284890e8902363f486f519b2017c006867105e6023453142f38dea1fa43cc86cd03ca0a6c5528643106906ce53180551691023637a87e91006168c5a78cd900be0034338903f05e63714aa380e714c22074203849f00160274402831905f61df43ce803f0c96036c04681b285f7207436681cd03ca0bec505829313364c143e386938e8e2042179c0e71bda039c37a87e919b2200c2d685a300be00343388b49103a0bcc005880506322d3c349877d0d9a07340f282930a361f1c3bd901d04ea4ea4979848b0582402c591469394c2291452c869314361afc51e46938d26269c548cc1b143d1a4e2358b7126690bce02f87e90dea33640068671207e115c5748804811b4c14505405f8dea1fa440185ad19b22d3c046805f05e619cc8e842f38fd21bd40738cd9169e200c2d6808d00be201417f82f3038a2c4413994748aff0e141bf814321450f461eb837f0915023625092fd007a2a4202fc6f50fd2200c2d18cd92a8e2d3c6ba808d207e1f7c3f083d11b8a15fc349877d0f3a2abc4588c5d07ae051c007805f00c2291452a8ea512362d8c4118a62955f51dc184911f16251a4e30081e5051e0a6c14a851b278515fe37a87992a3210160f2860087a31fa437a9559169e0f443cc8b0d10621804312829b08090f463f486f5011a2d3c1e88eeb14150f4607386f50fd2200c2d18d750b5a33641e88a0f140e28244e88a1714262d043a486e908d62aba1e8c0e70fd21bd466c88030b4635d45a78a63100a0c641e880db207e1f7c329857f0d2618040f2803d051e3164321909b16934ccc52246938efa1e6c3ce8693143a2944526922f14911a4e999803f0c42426a2bfc48b05961f5c44888d713522c8c0e686010efa52c21e8c48b16920734300877d14c606ce0d989a7296106ce5ca88db08122d02046c6f50fd235d440283191006168c66c954701ce2d3c00482d50ce6027436586d10f321e6c8f981cd07a21a4c2bf86210366101c04683090712192c06d8b490917400ca32848a96932c8c4688b9511b641bc5a0ca0f142e32c4509464b8c42192c0a64b239d2a282a046d477011a04540a6457f8dea1fa440185a300120b542bf4b1794ce29bc3a48a6a962b29042358a8496270c24a1583b316051a4e3498309078e0f24581c5612a9d1a4e08e808c87a31e6437a87e91006168c0738b4f2ab219cc16a8009203a4bcc13a83d10d2615fe2bf936a81cf1bd4073866703722ca416a8fa495231e6c98640e781ce199c37a87e919b22014548844d08ae314c574c2f3162d2a9e6988a15937a295c6808a1e85f7234c50594651d29039e33386f50fd2003c16b957110062a4417d85a70b5a12f476980e685f74bf42508aa503ca412a073c7e90dea199c00782d72ae22a444028803182a55dc5a785b71b7600bc25e849d098655b462982fb154a00fc0f280e7187638642b3857d25e23a5c50a4aa585263162548c667207a077250aca4514c629848a28e64939300f415f4887910e02ca4c9c7e9100526468e494a1210d256e11491fd0701252660383e119ce26a216cc2d9170524ce5a4802e91f316ac2bc8aa490a3070401746c9830e2b52362c493092a2bda053c2c3127e252456188ab119a466c0f980a705d918c619082c30dca44521dcc81b077236ca2aad0390cc61d5a28bcff7058e1d5c248c66511e911ce3f486fd100910965058fc9143d055e20b8419054a055a05dc1490c59026e24d847709ad00ae00c834f084a0af47d5803f02ca00ac138843c8057006403c82bd069e4cf47d581df0056059401783d3087a051c08d80ce805700ac016855f039212045f58d2f09ad01e61a7801901361b2405d86ff084a48b4362802f057a4cf47d58491007e0594067807908e6126ca1344918abe15543cd899085631f843f1845c817702ec2d9834f00320ac4248895b057a47d40e68a5f14b6296436c8cbf16c22f62158c6c90c620ac401e85168d93026c1a7808302d6378a318c0390a2f1c4415e83cd869e0f32158c34f0032145c03c803f113a0ac4388821b23e6157c4c945178e2200641a7863108e70d3c00c9265005e) (q (ReplayFast.packedGroup 6 0x343398ad49edb19a47bf8bfd1dce0b6c23e800e816343147734077816202cc02180769ed3412c3688ad527d6563a657c6ef195e2d5a7b3ca87151e27a4467c31d119d3d463ae8f5114c1233e1618c09119e2baa7abc2d307093d467a8879314c53d463be874707ae531a652c2cb19493d1e3ef8f458e7e150c3a145158e7e1d1428a84fc98ab31546034c338a3a167a06ac5ab069a021c06a45358b5614d25c3c943123e2244557cc33167526be46f8b6311c524361c2837f0286102a282c5251219040652b8a45170e2abc0808dc50bfa311c50f8b4913e624744de4101948a37142fe8c47170e2abc5a4836123521f9c50f8a6314aa45f44d489a7135a26bc46388df1a62213c7e985c721fe18dc31c850513e60f84161831b129242bc7ab810097a72f4c8be468d92822dc43464aaf8c122abc3f3882f10660a7c2018b01007d2e1e6e285fd06a20ec46f585210bfe04645c34f3598f62962799c2c31f8d3cbe3068d1a9e1717a402d4e9f87023a7c089802e9de70b0c8e24eeb9cca2a3c51789e91b4a286205bc91f016e2912774cbdb101d29b653681749dbb15a4752858522f201b403290b690e7090443943ed8f160fb44114ed99f96203a76bc65f1de515e63ed90468aef15e42bb800f0fbe3b4e2418ed69d43126c23a84d4974f1a9435181c1174d3a46276803e9d1315a475c4e8784e60712396c6f30e593a063f190f89cfb2a1c539860d14cd39d63ee83029beb0fe41bf46cfa4f60a5c3674c2b87d6282a499d41b0fe91cb6333929a810302042908116856f077c0d886f9057a085208bc3431d0e2ccc499408186860b5416b86f9001e020463a811708fa147c80e889d010e0be461541178a4231d437c808116e60af480e87dd05ae0b543f0800f0fc60d0c599889d005e021c932801d211e37d421e813d022d020673a82f905aa1f743f18089010e02043378343001e30ac73e802f056e087400e849b211e1cb43654c2b8a3e11d4017801d185539f63ee866f0f4e1f8c28a910908ba423c363801d043139d633786f91cfa1f743d385211ce939f61a1911f060939d67cc87912211394e4078a9a9ca31e44337875f0f92143c39e4e4fa5c20fe421c438f8e1e16ac00e838f043539362d88bcc9c6f19bc3cd87eb07de467c2a094ff25ce2c62719c49d1ce538c63378fda88d32d2440e8e9714b20b0c16f8e651352224450f865514b64f5c37a87e908d138664de89d91466291486d8a589c1b0b2c5054de1944e1b844e9471993062d8c4c288df0e3137666b9910e9b570b34167884109ca171a61ec5af003230f26d3c56920492bee6b68afb196136861a480190e1606fc902912f26ea314c16b942c9b2f1b943f8471d8fa22e5446f880f0e3a171a6b9c821051620926b5c7091bed358e1fd881887730ee43bbc5f70eed1ff6aa380870ffa4a2a6a6c6a31a5f147480a4d2d8bee3c5268ac093241d34363a08ad90f96116c2ad84fc99cf234c44886551ee5337e4bf88310a9220ca66bc46b1371311e66b8c4700aa179c1414cd7876e206c2908d4105a600246688f15005e400402892a499a300a408e90e4988f0edc40d85211a820b4c87582691b6a00bc623811d03124392667d47f0605331e3a7880e87530bb4174810b04be0ea2662d29d0b0932c619581d71dc914be5f787890a5e1af2656c6e11ad932ae3b186691f05329e5b88f3511e9325632a8cd0989f1734283880e989b41f47a34c4990ce208c41083f10c222192622ceef1ef618e2621c7f70cba419a60fcbc300de307a61ec5630e22136a61ac2bd0e2236fa5d1c2c5174530b615c943697031c3c5c04c298b4e2efa60cc5ad0e1a403a5fcc34710152e8637886009727192c1794b838e1e20221c7c38f04392dfe08f860494df2c547cd8a6e9277541c49d930c96df2a94149879d1b4d2da69498e8e86731f5419c82ea96c30f045b54b4d9352209a5a0c7dd29cd2c5e89f803b1d2205ce328811902e52c4e3f485ad0e0e158ca2b9435007a0d1c891930d12d3151c26d44e389c61e0439248fb8b5a500a2aad11f023e19d4354851d089e430c017451788fa447c3544003972a2dc42b48813101e161412f810b0a1a2164421802710ee23ec4b48b13000601cc17085170aaa23d2001c003008e45d2589cb710ad2161428688df08d611843ab851700e6011c02288f50e3a556a28bcb710b0a14347a9851710712ba600180452ab63f4c295c52b09d1288676c89ac9333052406b45d38a3a180a066c5d30c123d54066493b8aca00b415f40cd819a298a2e9c0cd14c61bd43f48b4f01ce017c30d834d0ba61e6440787470f8e507c606866f1f822c2414994208ba72a9c4cf44898052180a237ce5d1332003a066c61b0696207417980cd0b4e2f32066c61b06962074179805f01ce1bd43f48b4f019a12242e98a2314e611bc4ca8b6325b5174e37a87e9169e039c30d834b103a0bcc0668489069a017c49d85d318ce19cc00682d3103a1fa46168f9115aa063c510803b09421b2c3be857f07122c2a510c18f05a6102c6f08387076a03f249dc579127619bc616493b903a203449d8a21162e3a5c91d493b903a183449d45d38c360d2c40e82f3001e15dc2e980cc891315d461682d326d619c47f480812af2476a066c61b06962074179834d0632017c37a87e9169e03342ba8ae901ce) (ReplayFast.packedGroup 6 0x4d9c9158a59294a11ac11e42dd8b6e200a0bec75d18d24d9c40188050eea36d45e0811915c2318488f87730b662d2474b8a6300360d5c16e843902fa393c1eb803f0ab21f343be85472456135c160915308a2316a22bcb3718da4d9c47a89a708ae37ec73e882688af21b4577868f08ae548a247ca19058a280a1e8c14b10610b6e0488191100a200c0478bc10232044c3ba8db515c231a43ae8c61223e0b6c1ab83d10871115e24789fd139e27d422b89ee891f123c4f189b10cae3f1a247c1a716ee26fc4e389b908af195c3748b2e87a316dc1e887cd098639cc6c9860087a32d241eb877d0f322c6c74b83f917d2123a16dc803100a3cec05f8b4908ae1f843f182c107a2300c16d903f001e127ca83877d0f322c6c74b862b029a0f5c247ca631bda48aa22bc48f001a19c43f28457207d123e5eb848f0fbe19cc064800e891f1f9469f903e87a31f842678bd715aa1b2c14e91b08323200c4028319011e1dd46da8ae118d21d74630911f17821dcc5a78c471b3e30541e8881d19be06cc2db81910a021f843f182d505ae003c2478643211d123e9b382c111d50f4617993671d2e2d240c882c111221f5c4d488d71dd506467d28cd1031a472a048c08f178204743ba8db515c231a488f87730e8e1f743f48b49012206446688f95060a05dc253800d00361ffc2469018832302443e6877d011e1dd46da8ae1169231a43ae8c610fce3a5c3f487dd17820464089911f0ee61d1c0c883d1091e0b7401e854707020e149ca8245087a00343ff848d09a90f465a487e926ce1f9c3ee84c90f620a7c14c846308720f44216cbe9085a298a0c8cb491d2e31a49b3810117d2224453189a91856209a048c08f0eea36d45708b4918d21d743f48bc10ee61d1c0488191094d13265a487e926ce1f9c266843d272a44945f484c914c513363f489f316921f9c9b391e91c320d4c9ca912517d21326245842d9d6e10b2253ca4514b2296c63d8a328323023c3ba8db515c22d24634875d18c21f9c74b87e926ce1f745e0811d0226447c3a385590322123c6688f95060a003400d87ff094e1362247cb490fce3a5c3f487dd05ba0e041c2846307ae087c01f83f9091e3d9c501448f8fd24d9c3f3842d1352269c4488959058627f492b8726885b1f9c74b87e9104e10b43bf8a2714ea45f4534442d945229dc8be8a6a85bb4d9c5f488911352282c52d8a5d14c60fac9f841918202298c0bb8be9112226a45058a5b07d64fc452e417786960c12048cb4918c21f9c74b87e926ce1f7408e81190226447c22f844118b613242ac84cd001600344058cd123d205dc0488101172211a44f9417788721b3c1c28be9294a2912048d36706ae03440508147224a2fa424586d119d226a4461882714ba1dfc736408f98d2206c08f8d4d01221f9c3f48191167a14740178b7b25a2099c138826d17d2122c3e787c71c821df404785e70b2e17c42ce8e9721e60b7440594370e860c648f484cd0f62209c10b803913520d5c0bb88d31a2a43d2047c51d091e023c2b185fe832302443f3881b032200b428191ff0bea17ac2fc85190f8a10b453187e70fd2296c62385eb0bea3a5c313848b0efa209c4d485f9169231a47068f8b14b110b63e2877d16921f9c74b838918d210b46f582bd14c61fa452d8b2313f2277c507831d03ae0fac9f68e9496472fa432a889719d223d442688c3134e209c9e294a508ca27cc4ec8a0b063a3cc47a98d82885b047caa781010795064604887e90fce353440d811f071231a401783c916f64b44133827104da2fa43e787c71c8206442f885e10c92158c5a4880b06320b742168a5914b61954475c7d711ae527a368cbe9118e339c736442d817a496a16ec28f03d61ec40068d4883231f1c3be8be90fce122c3ed9437032217fc74b85a71016167c18c91e900c2209c4d488c705d627ca0c8c7e90bce08b2048cd4d1036047c4028803085a0c6401783c916f64b4413687cf0f8e3904324877d286e16cc2d384c31dc208b46ba879d0da202440c887e525ca23ac1ab419183220b72048c1cd00aa15f4048848b0c12298c41389a911a62c8a6a6c81b023e1f643ef8803085a00bc1e4826d0f9e1f1c7208649286e169c8ab84c31dc208b46ba8b1b0f3a3fac7be8090885b201408f802d23fe17d42fc8519085a553c0808d9f079531a6380876d18d235343ec88051036047c136842d005e147428c8d8f040a553a6a6c76d0e023532634c76d0e021f3c634876d0e021f3c3ec8803103619248ff811f286e00bc26482711b1d31a66349014851f0a7414787c6a01f1f9c8ce500b9a0e20ca6ddc7031b7509ce29082731c2a2fac3bd5003856a0ff421d4ff396c24a445e04fe188fa1aa274fc521223e3a7a7ccc77d2319335e66b89ba9f130b547cc4b4586922d120fcc1f9103528865108f889ecb020c7b24fdb801a19b493b4cd98e1233627e5c3c117821dd43df958d1b093b86770881a9f9319b40e14d398cce34e23bbc2bf0f910f1e3bb83c71b6513ae6a0876316aa2cf408f84ea8eef1ddc40d407d80fa003a3bcc77909813ed6634954e9f5712ec7f94adb8c462b6a7cfc5490c593e6616982d727de4a127cac34d25d532de334875b196d32ae289851d19552b6e312803e82c7058c231819515b52f5e25092fd17ad3e4e1aa8fb49f0715140a4803e9ee7))) (q (q (ReplayFast.packedGroup 6 0x122c5318a61148a2fa450f93d7137a0e740378c7d1322231c52e871b1415189e36681ff0f9915f62be800b0076476230fc64b00b5101601e84048bb310f421a813d21d911ce1aa8472897f3aec5ea84bf2775170e1c2846304890a6e14d81e88b671c046be454f85860cbe197854e8a031c241cc44e197b631fa26bcd3300c5133e7a68ae3110513264019091100d129e3d487ab007d111e074838684af095c52643998cda4c8a16ed3d729be27b212bc9c714d6404c4fe4193938a321c4fd40918296337c316408f84ae064c048808e84af0b7463a8a4481230244386870f003e31a4822825681230244878819385ba2912048c2dd0326023c38686f50e1e1b5c1cc809125b228c44eb8a4b137627c4a91937b0caa0cd400882c312e902460c9808f0dea111c04889fa888f2fa41cc82dd0326023c386870f0dae19542538a3113ae26ec4f8952326f60cd422344a7811e1c3c4ec808f0e1a28cc4f9808f073219545f481930dae069c18e84a7136a2e8c63a8a1e894f075c223c01112e90bee79b89b085bb111c04786f505f6064c386839905ba0d4c2538deb17d202444fd94c513dd0b761cc844705f6064c047870d0dea1c3c634846905ba2fa41618deb246227ba16ecc69011e1c3c37a870d0326111c23483990caa023c3868193088e0b7444b94a5109a13241cc4447811e0bec3878c69088d11a653f8469147513262c0846b19ae28d480989ee894f1dcc3df8b7b1c8d0bee2c0819318d2129c26482fb04ae556427084ce85f7135c25387e70b02023c386870f18d2446417d85b706ae201a26bc08f0e1e31a426b82fb04ad135e26b825689c30b7404786f518d2194c9b3875d0f26138439e44d78992129c3f38193011e1bd4634855119be11440ca879326ce133e52c846b1c1a5292266c3d919491326047870d1465129e047870d14660b7452a8257094e311c50f955914c6295c576891b16c6332450544a7988e0b7404786f50e1e31a45438a7f141e299c51285d911a626a48be955914e511a64fd89e121b627120c9c2dd03262d22223c34707823f2c40d420394b6355c52e4193811e1c3437a8c690dae1c3c96c8c75143e296451989d914b6282c6d2828521e227ca048c25718ea023c37a82c30122095c10194c903261c3c2234457a78a294a223c9d9063a5022101c2dd011e1c3437a870f18d244646f588190e8e1d743df83d71c920c641a9845683270e6412b808f0e1a1bd438788d112822dc40c98deb148a1d1c4ec8585181211ac51d41938732023c46888c516e21bd4161870f18d2080c7258a450712282c4ec8f532abe2e342c28ebf063a111c6c140918586095c16e808f0dea31a43f38c751ac62d2404888d104063eec3ae8793181a392c41881950c5a15041e1927c81230b7412b8c751692023c37a870f1ac63ecc3f382c307321c3404883d707fe00fc3cf8b010a761504a53846928120c740c98a4488d31d7493e409185ba31d45a4808f0e1e1f9c3868c69106620c404885490c5a1eec09f843b06a638621cccc6914b10bce133826d1a190a1646a8951109623444a0865503ae49bc0d3934909560a1212bcc6914b2095c96c808f0dea1c3c50589f3143e27647628a5a84af2914047870d146631a452c82f3011e44641b082dd16921c3c406846b266a24844928aef119a0e644f9825713b10e66047846b05ba1bd438786d713f6289c4f082c31e360e6471e87470c3e140c770442d94062a1c50c8a2f13d22e8c54742f398d2023c38786f505ba2d2452c8a0b13e6287c4ec8ba314b50b7604786f50bce016a0c9c9e313aa195ca4941919c3227ca0bbc03b00721ec2080c9d1058a273a064cded19d1024698b8adb1065023e04787750eba31a46308db501221edc06487e7106220bc0ca8805084e0a4431682bf0202337a064c091011e2f0408e87751b6a2b84634875d18c2447c0648101057a05dc0c891a908d105de080848b169231a43ee87e902ee4d9c21640c998d2023c3ae877515c236d45a480910f822f0408e911f0e8e03240c98d8522460d1c0c887ff057e00f489f84a68327298c4f98a4513b2296452d932f14b90326634808f0eba1dd45708db5169202445e081130fd2186c5e682f305ba0afc148828d052643dc3ef87e10ce23fa4064819285bb2d2421383531032064e5f489f3148a26f46f68fc682fb1804365819303c9024604787751b6a2b84634875d18c202440c8817d2352040469982dd08d327cc2348a6285bb023c3ae877515c236d46348c6102fa0404048819117d234cc3a3881d099206cc22881950efa1e649b387d710da224444d895d12560b7430489f31d760f5c50f8a5d14aa282c39285c327f90b765058a5d0e4e31dc52a41959062052c417417d812206444028c69011e1d743ba8c6102fa13240ca889f05ba114601f862d0f422c3216ecbc10232447c1ab82db87fe10e20cac09102fa132416d81911006201404787751b6a31a43ae8c61223e2f043a385b706a6541c3d0803f18d236d44f982dd032a292c52488cf13ad065640e81b3032a3aec2018450832b052c0ca84508993390c5804451811a282a16ec3d7262e287c1ec8a0b032b044c87b8381032a09120bec08f0eba31a416d8091032220143ba8db515c231840be8c6d05ba0d4c5a48e9714c627cca6e82c314b211441f0904e88a3) (ReplayFast.packedGroup 6 0x49c2652cca5011e3d0c6bf8a6099b3199c377879921563b540fd93eb18a532967418a0b0b4616c402a8a55148a26f465289f3063e41a468a4ca59d0616c44de85a3148a015452a85ad146639b41eb881d03661f9c7068a0b14b6531452c8cd913b20044371832903ae502465288d111aa19845b8884b1dba07cc12a81f498fb27cc5f4806f07163fbc63e4e839cda100c200803f0fce2b6c5804e7d949641a44e249db863a0ca44d941e3939e276c4eb9069136103ae7b48e63007a00e40f18df901d611347734e639d9e3da2535ca6b149a271c4fe89e3066a41a24a2c46b0e924cd44a28e629cdb1eac40e85a3036616b42d887e700aa28cc52a8a45137a29747418a5b0cba34547368701100a0c6473e8a0b20d227cc66c91cd13b2287c266c1d7099939f6a8c8e7c9d073a0c73ecadb1d7535fe6bf8a0b0b46291402a85ad14663adca888a5908d64cd448f899b102a0e4c73e4eb79afe282c2d889bd0b46291402a8a550e360c648348e7d80be27ca736d5111e6935fe25f8d7f15b5391e2d1880a9c7b1c342b185ad0f9e202c106c20d162d38161a486428d6f0f9470242898d760a2435b4e2b87ca561a701d1551025375e87081f2896b52942c282cd059e248441c89050969370e29a870f01a936e616181a70a5e23d42b38882861b0c3447a4d93857a362e2b192529b07504c1234d638b562f326abc3570c3535363f484bf0a763e126a4cd9915b620ba696c0f71579187e7a584e8846b08d430f821a9a571f1c72087b09a430d4c6fb4d15811e2982686c05500b62e4c6e2823528b5124616684909a0f000c4c24c9b8a321592111c223193533c659984232a11339e2d8813a99a32ccc21b843502de31de15d802e98d32b6c41a4c6185960cac44d4c2b8dee15643e24c1d8f320fec7154c178fd61e643768f25045e0a3c8d64c158c1a3b3216dc16905b5302e92a946715b5302615c9252907718dc31c850b193d12e65f787892151004e23586e50fa2459441d81a703520684783885310b2142c2c684b900de004a5f3c6f300092e5e3f88b971c152f6e19082c320f92f5e3c48b5e97471be489d4b9f8c2e0f9441244e180de13825bbc62f1fbd2db62d18bcc96a7061c0e14b3d8b62305a59bc70110052cbe3d78b52964b19ac7ef40a7814e3022574c5a321ae422c00f813a901316ac40446b58fa61ad418945f5834219c47fb42f380aa1d743c985f71b6617d41798d2c85cb042c20a82e5257d00ce2b485c90b8e2ba4071803309d12c8e15e85630e221f3c57fc75d0eda1dd46304afb8dca365c57f8e6295c701b46414ae1a2f6331c42c8dc320fe208a56ac8fd2a8a2b4a55bc3e310452aa6309914e94d3184c8b44a6782161632001cb7100063a92338c7d10faa03620cac7eb168e1be43cc8b9919be065456d867317a2365433886010ac64bf23b2c765174d28d60408ffe910f1fe43f2433b910e161a0abc33b02ad133e03684ce814f0ca405349f5903a380a142c6e9050914060068500873300341cc49bf8dc22bea271c65d09c506de3d181b68af715ec55b40fd9a562b72076c7a319e1003e076800e80bb0174007405380a6003a028c051001d0106020800e8017002c07e409d80160272004c00901f9028600480a088670d0c219499994aa26f4774806f13e5264e56e8bfc9323018475241938326292a4c3d515153525e63f391fb105e20cc3d48d0680af015c04e4085810a16ac068497587b2211a4aecb6d136e0ca44e9495780c202dc60547ab8fce3aec41887ab15b524965288a09137628744238a4691f30f5c21b48eba25e01f418248cf88ee3f5244dc6e72499225e98993248f8702040bf42d78586531209dc35302e24aac4cc87c281ab021c1a685ab003e18f468f80d50276225c050904505ae121480f8c1d060d225e06a834d0b56347c09d88f90141220e1618655063a1b7477d452f8dba075c45288d1129a269c0f8907d03aa14bc55a484d83ae0c7436e8b9e903322f413f44ef89de44023e0c03912191b3e19186ce8ee717242e3810308862b2a2fdd2d70bf63c52393c3fb086d1c962d588068e371fa48bb46cf873a0b0c69046bf97ce0ba2219c3bf086519ce0a58b248c87021c816463b80aa3592212c42514e9187e2ee8234884b3d2453e4205840a375a10dc70f06a2435c15e85a7071e00f4a8342198696261c04387dd27ba255c18342058c961fa469982351f2610942d3801d0b461bf43f4821b1ee60864102801d042e0ae4957457d9636180226dd2fd0f89081610281c9a69a0724016943684331bf43f48218843708d47c981cd13e6023c53082dd143e023c02a821b11a2234c5ca839d102218ec99c421b8586414c5314219843608647b982b90391022e2ba857d0bb64fbc04544258dfa264a17ac55909b50a0e4c889f2846b016c30f835512f2016c33982350dfa00f40f08db924cd08d632180550506023c11a860905ea298a11ac0550506016c37e86430d7e00fc32587e9046a4b94339808f084a036c1238601039a1b3a35fc05500b61fa432186fd0506023c3258a630d7e182417ac2f51cc91b3e2458a6121f6266c50f88d325d1109652c842514c11afe35f803b0afa3fac6c58aa88ce7190c02a8283011e1df453194b105eb0bd44d3461f80b61fa4699861e8c872e7402d461f8c3e0154141808f13e6)) (q (ReplayFast.packedGroup 6 0x5dc24d86c30d8e06647b847bb8a920d147a59559210e15740b885af0ca218242898521005a417c36b86f71dda4bbc70d87bb029610ea2a4c3451e965564843855d02e216bc32885210bde00b430e80790fde0eac21b83f9007e152461587c50fda1c0c8474eed94c6296c7768a5ca11f0eac1a28fed038a34fc6ce50878b5e2ccc837861d068a158c8308f4305a6518a30ec61d1de1420e706907ca0e70d9c1b681051e5918761a2861d0c4200fc7a5c5631e9541be80c938aa0bf0cac82f4fd582e23f5477850679a0e1fc25a6c3c1169941862d7817124aa3d2c21b8adb19c6052c3195019a5ea1f8c0439018a0bf01e44ec505d8eb21942475d2f511d5309e6138b8a9947328c409505b8d4e1aac3f0866d0cd62fac03e8308818306fc1a182bd0e0a44bc10e8215209e4d0c3859483003a0304437504f86861c140df82bd043a44bc59983bf0ede2ca4355866b264e12047b8801c841b202c10687cca08f19a43ad956d0f8a156c879873ca07f203c40985c70b92097c2838105220540f6336866b1a7940e6166934e98b31bdc62c8291173140d6120823901e603a4278802ea0631c4489d4eeb9692298452282c3209a29620e4c45303913b86353844d164d365637e866f0f461fa43658ee11dd535fe3f58d48990b26144c18b9516c62044642882285b71c442b18d95186a364c15e879f007e447c16d4d499a9236643cf8d7e986f0af4818470b8e1606fc18187e1186e4bd2818c34f23e92ebe0498baea05b0ec43ee8e9f10354096007802ea0471b943fb4c39878230e45fb4d358a4234d48c64ff38e0a2f7a0ddd1bf03764a2a5a6cff310351de63ad88b28ec73c7ca7a87790ec61a8c7de8b4d1b6a503280cc4750b3d405630a8a54898319a426045278a4e18e2806c3452959400e11c83849fff0d0c5fa4fef9026203c1d0875310c13fae35186a5090a06f49444fe9927e2654347881103360e249b745d38b3e047c2e941c986a20af43878b811b3e08740c381c89fc71dc49454fd7a95a447c7204fd5a0062b6a7e5ca5b16ff195452c47a18f422b6c5bf4fb38f8a1f1c36686cb0ab6158c14991969f2b20d49258bab1f170aec9454c71906231c44174f7d8cd250a25bfc79f007e3df45bf93290d492dfe0b4851d00aa1eec3dc82db0ca2165c5bf4f7da6521aa27b3c70522753d362a090f30d512c2624294368ce72c243394f198b461c0459b87d90be62ca2782c2df13b63c624c0c3eb04a50e4e4dd8393066a275a1c9c393058a0bac5a182df13023c14a914eb7833632da459c66f1d6d111622288b29e970ad40b894ad0876447c9d34f4994a6000c54d4f43805a00a430242198e1e086400e92649e6f39747ef4f3588be477a798c6e113d13c9e56e83849e370cac4f44efd85c236a2578c0f715e13b060e783129c87183c77e40b38212042c0594d3d802a167a602c00d0cee10b208dc271023600ba5e5d0ef007a43ca5a6c6691e3e1d8c7de86a321e6120423b803d21de10b2589cadd0fc925f64be92f48a2f0d3402d92af010e301480f41ad810e145a038c3231cbe31fc1ce82c30d7e01c44cd819d0346247c463889122f2197c0d6490392063c9a56ccb9300b51b46441894c8a87050c004448d85a611bc1208ad910e510b639f87430a8613f2065c5ad1d8244fa063c70d0ac6032c063802d0a3e553a063c0cb018e16b43868b132a8e158c047825d179a40bc02d87d90fba2dfc302802902da553c328842d0eb63c54986853d0f6110b6014954f091a4074216800d1cee00f47219395263110b63048b490c6600e425b930d085a1df43684b17805a1484aa740cba426158c2d6870d10162c4c80c80cb0ca2151430480c72a8e09745e6902f00b639bc22c87dd23d22d24319800d0072052c0a28ee7261a1df43d886d117961d7c89246d189161b445a640c7962616b4386880b0ac640bc3ed8b170b3e031c80c4b17a05e1f643868b6d162616b4405856304ba11d423f8b171832032c2ee928b0ca234f478ac03d007218ca69ed30d0a7a13f469e87b10f6e098c3a14b17a01a00f42a3930c9627158c38685ad0036306426e844d0a3a2c4c2468b6d162d2c4e38685ad166e2c4c78b4bcb8ac62f2c98c87ce9df700f49f54d1d807a00e43168d1c9dd71fa458686731c493b862a28b0c9d9f3f7c1824df7868e37da765c1a713a5190e2d18bc48c7b0d342d5863d0c853b163678a269d7f1bbc7654eb78f221cfa736c07d2879310e3708c429baf2e7c432907f1fad145e18581c11fc6167c182847d25e90c2e183830b0fc2145c97a4b258cda2c926bfcadb2ad200fa652c0631b8a282a3d5c6a70d5619b43358beb0ee20ebc00785c2850b09a41c1425d84ba32942d9425d850a32946be87ab1d760a7c3cf87b904ba00fa3d5c2850f422b6a2a8c29f28450a1673682850fce3294403834b063235f42a88bc51a92296402a87ab00be296a3d5ca0b0dae287c0478a6113b210a61c683d90caa1ab416581d721fa133446888d51282236c4258a55146626f465a83690ade15c400880dd1bad0a166bf8a5b0fce32944038d49141629641428351011e10a43d589f31d072764530951122950a164f98ca51afa1c3c52c8e6d1afe1f9c6a48ca5100e0c64519949f143e0a144ec4e6d994a4af26bfcca5179910a61fe83ff007e2b6c652855b0852) (ReplayFast.packedGroup 6 0xc644de89d90022075c37181f303363c621c7c273018e1c040ba90470eb632dc496842c85bb1fa452d4273818e1f642f988b4818f1fa452d82dd071e168c0638bf90e1a28cc16e838f0fba031c1a38447060651fc0cd842903ae168c5fc86d70ffa17cc04787d914b229844de865500220ca40f988a51146250459f915f0d7209cc6b08a5c888f17bc599442985ba27641c7c70f0696391a063c9d914b21fa40638c6d05ba1ff44ae808f02ea1f9c5318a61143e253c90e877d14ca10a450542dd8fce023c53182dd017a2ba42a742dd8fd2296c945824b0b460b42065c70d0ac630646df854701950b4604787e714c6296453089f3137a0c7c1688a1f07c208d46b8839d014a380a168c31f0caa1f9c531840f21ae36e44ec423594c2397c4f94219a24e24320dac1d7104226a44698cf90d72375435e87d3146626f41948ca120ee1ad41f880950d8905d63f488f70fd206d410c8235143e1f9c531805b0f5e1f7428b81750bce0b444ae8a6114ae296c52c89bd13b22fcc4a7877d071e282a168c7e900b606d42d382350e260d2c40542ad943e0c944de4235811e06d410c823513e637a453082dd143e295c1ce87e714c60f844de815d1c0508d63f4805b255e05d43f385e700c6282c11c821914c61f743ec83d5088e1df470d857f0b9e0e24aaa83d718ad08660ba87e900b6179410c87e7046a018c50592e10fba2bc442b83f7007e1f6478582d0846b1fa402d821b02e908663f4805b036a169c10c41758fd2016c0da85a702ea086411a4175836a023c3f38a6302ea37a4845854e82eb06d438687e900b6169c9578029005a1f9c3ee82350576435c00d806314164b845788175055a00fc2ac89690f9908d63f4805b036a1ebc68a95110fce298c407899516c6296c50f83e10c76208a10cc347211106d60da8af30ee206d43ec8b0515e606d43ec90c704d600b434d9436836b1fa402d87e70fba1f6411a893d0f2a1294579802d0ec215940da93cb0e8651a45058fbd04ce098c10c801f00c64114184913711fe3f7a10cc70f0f9d06d611a893d1c361df404787e714c61f7439c81b501ee0e1c1c283d70712315a0dac235127a1ce47d084fb0f2a2bcc01685650ec21e5c3be808f0fd2016c3f38a630fb6282c55d89a7172a1ffc2cf81b500c6086ca698a60836b1fa402d87dd0fb23f7c0da819903d20d2c10c47ff8fce1f743fd87ff0f9e0ae4135826d0606018a579c7e9255e016a49ec2350fd2016c95787d90ec224f439f8e2928490e3e3f4805b0fb22bca11ac08f0fd2016c3f38a6314b6297452c8a611466359436d8a99129a269ca27882329e61c3c86b823506a20af429a838f003a30c2223c7dd0fb21d0c3a28e151ea2111c70d421b8436435c1a882bd0f2e169c1c7442d8fb21a8c242847d085a1a949458a718fce1fa43ee827104d615fc1bf83f71a5510b63f487d911ee10b209dc13b1c3529963ec88f987aa4a2a45ac70117d62e9a3dac0bd2116031a326c70d068e1f9c53187dd0fb236ecabb9145166600bc41293d5022a23e2177ca6317d2122c505864d139e274ca9382ee8c9b19344fd8a27213e350a326c1d7194118ce3808f1702760974326853d0c661ed2326c7d90c9a046458b8d5b005d1ed63808f170276202c04787d90a7a194401f87b505321a8c35288b51e86478c62f48b5833609743ee928b04e215fc3dcca0b14c20c645ee89f2827716c400f813b0f7222d247bc5dd00b522d6047825d14c6153e4f989d9143e153c53047ef93de29044ea854f14350cbe4fc8bed144a277c1978a848f7727ec4f08ec515191ee60b385b1069a551c06b87b902921942393c3ab1be91c8e8208ef913bd1b1ea888b068d87457c5428a51251a2c54348461d961e15222c8d1350a2630122a4c7cb274e0afa23fce25070e11c60a28f9e8813523454742518e8a150428a403791b60b2c55d8e6107d63b6c82b907d0a663abc01b804d009622d447a840906da094439142f7831a3dc433581c483f301e45a6905f03f20bdc03c834508e21fd41de847f07ae0ff41ff803f14161fd44c18ac31d2a073495a940888ff028c02a8ffd071226346988985086e10d40a78165056a00fc3cf88350c12298431c86c2877b01541a283ab05a62e3c1fd83bd0222059400580091ee20c12238c3451fa90ef61d5872685ef021c1a285a9203230fc8378b3308fe167c3fc91f7223e1f7c18394ef0a263ef42b383890fea26145ca82f70596187217bcb9511ea204c94641f983f20bdc2d492af077a41ba17bc2f720be01e41a280a30952298c2a487f5130a2e5452284710596164430ec3890756204c50b45918fea26145b88af508e3295c3fa898316c62b0c82b907d131a34c44c28eef10ca21a455988f710fa27645308b0708e215b479080991d8111c65b88585209a111428684708a9331440fcc2f720be028c2a485910c3a29c40fc8f4916f907e603c81f88c3b01e4051840f0c3a07e65b0929103f1187674b87f5130a260c4c68bbb16c634c441283f314c21874361ca470006299230ecd7316a231122c8c389078215767fe87f48a9316a4043906f166611fc2c8859e89ab16a483742f7868a1874aac90870aba15248308f4b0a2614842d781710a3a194401687bb0f8a135429e8f830c66034c17b879108b239bc180c00d25090bde17b830120d6)))) (q (q (ReplayFast.packedGroup 6 0x220c52c411182360d4c3f38a63015e05d43f48a5b1d2e1f644d38e61104a374c4108a0b07ae29743be811125c20ebc0a0c5131cf104463ee87d91ade08e472a8381086e04440b28e791d2200ba08dc7e714c602bc0ba8e97023627cc1a38141134e39844128a0b07ae0eac9f28bb282832e5408d89f3068e023c53087e7015e05d474b87e9028206142d38b49148a19347e58c2e830b050408d89f3068e023c53087e714c602bc0ba87e914b63a5c3ee87d9146616dc3d988b514b2203c40986db0e8e54441c4821b06062764a3f8d610369050608d89f3068e023c53087e714c602bc0ba87e914b63a5c3ee87d921ae422440589d90dae1c040eb81b504061df440788130e8e0e24667873e823726f40478a6102ea1fa452d8a5505be0c7c08d814116e22e548098ff5148a1ebc2d382d082831f9c531817514aa02bc52b808f14c2056450587e914b63a5c4d388251ba620841eb8a5d0efa550472a81eb0e1a050486b8b81057a134c3e641418fd2296c3f38a6302ea023c53080af14ae3a5c4d3882114aa0564505877d104a0f5c3ee87d91ba629746b782c305be103c4ec892d196e29640d386bf074614ba08dc7e714c605d452a80af14ae023c5308159141626f418f82c305be1fa452d8e970fb61f64519811b1ba6208452e877d2a820f540a090d70386276465b80110dc63f2c52c8881034e21345228d09114905063f38a6302ea29540578a57011e29840ac8a0b1d2e1fa452d89bd1466046c410877d104a0f5c3ee87d91ba629746b7821f07aa55047038d7317de21a418f82c305be1fec2db821b1a26070c4ec82a3196e075c00886e303ea3f2c52c88a511ea069c0c28f0282370c7c16189a9134e26b44698b951a6241dc7fa8813221e0fc470481db1941032e003888e818f37c452540af811e050416e820d019627cc1618a330dc60b7410680cb03da007c10e80c703a226f40eb81ed02ea2d243f38a6300de28cc70c88a90b0e066c48d8cb7167e10b204ac1d71692405452a8a3313e626f430b82c300de00440578587012a3c4c48d40cb8236422c10681ed02361fa400d85ad0e1a158c86c8c1901960a1c2a284310ca108360638a4502ea295408d820d11f62762106c14113e6050408d80c70fd227641a884530a021c24224801d137a5524037819b1d4a2dd4779414185061f9c063811b0282083400f821d03a205d45a487e914aa296c51989bd13b20ca400886e303ae09cc6b2833b033607cc452894116e21614754845f05dd09ce371811b02ea031c5a487e714c609cc49589a90b92209c06d83d707d62af450542838236050410681d10fd2296c5308a3313b21b8c3f38a6302ea40543f48a5b003e087452a89d90c2e0a0a19dc11b02ea031c5a48cb71b92296470694c48507075c51989bd00220ca40ba8a5502360d1c20780c70fce298c141877d0f16359419d899b114e07cc0fa838f84aa2ad219dc17514662d243ee87d9101e204c3a383890e7a2f94a0682efaada2962141c11b018e1f9c53187dd04e6266c4d4881310462aec1c483d714164f54a3b8abc84e7075c0088329123e229c67c81f303ea375412a8edc84b30424036833a843b339c08d420d8236435c08d81410fd21fec2d8801d068e0af45c0821d030e520c0f58917240107460638a4482830d1c86c411b8fce298ca79808f14c2046c2d687e70fd205043be870d0ac61ed4106414194c6531c3a387b51c79046e3f48a5b0282276451980c702ea2d2408d8141148a257437189bd143e0044267808f14c209cc52c865508d6074425a825910b109ce0ba808f14c21f9c5318a1f07c2031c5a487d90e024514411877d208e35920a0c1ed023605d40638b490fba1f6452289bd143e28cc0a08a592ae227cc0378235077231f45054141943e29145a4846b0caa1b6c0478a612a2645442c28259298a36043aa891f059a266c8bd930a823702f42d880c70fd2046c1a6880b14b6023c5308a1f0fce298c0ba89d903ae1c0436b8b4902821e2c3c48a55148a28cc52c865503a209641398bd909260a0c5cf89a9134e250ca43428390d22acc81c8ad11122266c8bd4273929a25445ca89ab22f62e7c569414193b2253c52c411b82ea031c5a487e714c61fa4047811b18da298409d832f0caa050450d951313dd05064f982c316921954674893f148a544c7658b3a82771eec53f411b811e007c2d880c70fd21f64380880b0632046c5938b29196e1a9409d8f0114c104ee0b685b102760474068413b801a1f7446c80391c1e050208dc5b10e02202c18c808f018e1f74496813b0e8e1dbc139811b00c2379c1c28be90506298209dc701018e1f64351813b04d6553c0e18561001a121a139c92d033616c4380880b011e007c3ee8beb0ee205b40e180d1014205043dc413b8e022f7c49685b110160c6404780c70fce1fa43ec86a30f8e121c3be813b001a070c53882ef14c1031e0ba87d90b46031c3d7870104e60e3c21480bd1fc64a2c352826b0c661f1a214c38f04e6031c38085a30fb23c5c7f18fea871f09cc4f987e7018e1ebc16e85a321ae023c530842913b21c04723831914c60b0c57588d111aa549c4a88a0b071e111a214c7e714c6031c3d782dd0b46435c1f58a0b071e10a44aa8447946610b64ec952914b910a645580c70f5e28cc2d190d715d20b7406387011c8e) (q (ReplayFast.packedGroup 6 0x3d5452d865d1b4a234446d83690b8213323d9c0af0f65189e1eb8eba842308144ec87b9143e02bc02a8a6307c208444f98803019a296c86689a919f2016c6b685a70dc628ca108ca1f00aa298c1f0820513b21ee405782df213e08448668a5b100a358c1ab457b8cd6504c83844c390ca0742108c0551949081650f87bb00aa298c2bd8a0b07b602bc6cf87170f7208141168d0d0cce2d5c38d8dc10ff616dc411877d03ba130c31342058f76015450f8a630af6282c1ed80af1b3e1c5c3dc88ad042220143fd8823219a1df41028a5b1fb207743338ea30c4d15ee3dd805514c602bc6cf87170f72287c3048dc50aea0014456821107c21f9c01e87e90ff6208c866820514b6431444b95510af6360a3fdca1f07c227cc59689bc8fd31c5c3cd9443132a4abc2f28d7918591f9e50f83e1003a1c5c01f82b32a0e2c6c8f99443042e230c0cd91e113e51eee05786091d2e1eec3d98a0a8f7702bc3dc8a1f07b2201418c835514ae211c4de47b98f72298c74b80af0c121bd4386870f0e02513402d8a5901fa48723dcca1f0c121ee450586f50e1e1c046068a5b13b25344a0f47b9815e18243d9c833105e100c3cf845081fb00142ba92af1efe386c3b0823921c603f43a0946b1c52423225fc4bf1d2d1ebe419882f0f3e492a1e9c3ff07a51e261a292468ed7120c6a387df20791d96388855f09b907ae0f58e270f2e1cfa39ac01906923d9470242f5893a0bd2384c6f70f32316498646c99caa31a2238c25d015e2e3c8148471201d1b06476841e8d7f069c161831d05d2246446287550a5d1ad601682bb047230149ec463b8e1e18ea34dc5a30c9b02bc86a463b815e0d54404463387422b422fcd2871045174e49692268b5b19ac3368beb001e447c1c0459d8b5a0fba2c7c6ef1bee2d5c33380af173644342ce8e6303ca46c4771858f26d516b63398fc08b3b02bc33386ef1ed1164e4228f3e8aff0ac456e453585a6419228bc03d007218b20b3cd3f0c5d03460b3924101a1140633386c90d4913661948aea89a70d446b544cf829648a222cc48309b2137429c8459202e49d225acd6514b5124e586893b0a764c32244c2d3163e44c48724447815e0b4c1208886835b16ac1a681ac886317e4aab8db4885b00b424444298cd21d920d6c087035a47dc3fc43a9807a00e46fc438fa48250f219ec03d0fca46c4825430b810e0d240df830a8677553ca1b89c90ac909a63ed82690ff105962428164862b02bc177c5a3166d0b7651986e314b50b468be8cfd20a50a1633380af1f021e6466c81dd0a72189a134c1df1ee5091e014831504d62ca210ecdef071d086e3ef85930ff1068e3818eb282eb19ac3368f7082cb1dbc35540bf83460e8c87440b583623ffa045ccbf126500162ba803901ee086c002800d043a022c16988b102964abc2ed85e70766116c7ab87e504ca02bc73a8319017d022e2f3821d01160014006821b01ee00e40b280b50c12052c45887e102ea49244d3417580aa298c0ba94e9199a208410281e50dea2e1205ac0f7043a059402a8a6302ea022c2ee821b000a00ec2ba85db048e17a46c380b514c25444a0f899504d216ac0bc814d07ae531ca21877d0dea3962134c575050a167a05aca63013a16ac05a8b830a9d05960b2821d800a395c27d8675255e08e49e582752091059610d808b14be4db43638a6081170014006821b0bba03dc1fc8d2d043a0b7495785e70bca0eb4735826904c60b440b2808b086a0c6405f85a7100250da05fca61283e266c5dd87f514bd02d605f80b50b3d0b7609f82d187f203dc95785e51cd6098c72742878e960ea210fd2c31aa908761fc80f70bca4abc11c8e6a800b087c07b92af0472015456e822907f21f0488f8005050e015445987ec800b03dc10e8add255e08a41fc8055050e087c11c87c104da447c2ba85db0fca19bc39a80050f8d0a1e07b85e7255e015456e822907f2087c11c87c10766051c2ba81751efe50f4142c061046b08d450f421d95ba087210fc57515ba00ec19e821d8296497a10dc0f7043a086ca9d821f0eb60a0e567827384724aba10fc47d0cd6003410e821b01ee00e445882d3255e53945f3821e843b4abc0ba80f70aea087423e8add13263cf4114421d8aea05d4aa880f7043a08a43f082d329ca1c2410fc6950d5209d4142421d8aea052c380821c8437052c9578575043e0a0c10e80050aea052c07b92af043e0a0c10e8be70b3e0fe410d8147027a17749a8944504e50a0e07b92af028e15d434d8f3d08fa1d6c56e9239287909ce2cb93510b79087e07b83f902964abc10d85750b32167410e80050de2087c5f3801f06b2453210fc57501ee4abc2ce821d0b3217a467f918f0116264c3608f28843b00eca7292630cd60cf210dc5e51f5e07048998d0b0b3a2c945f386a6841b203c7d881d18ea21d3c42c41859d321dac4f2411b83723fb2088c3fb205902be05787e7022205d474b8a63143e301c4d68d31142a023c53087e702ea044450f80af1d2e298c60389a7172a31fc4f987dd0fb6028c08d8f5d2042021c2e9411b811e29843f381750222287c0578e9714c6301c4d38b9518fe27cc1a689a910260e248608061016d0446088811b0146023c530817514aa422c0da8dc3030a27ca0dac00314890616088811b01461fa452d87db1eba14d486b870113b2) (ReplayFast.packedGroup 6 0x26f2096c64b00823654091822d00aa29542b48a57173a287ca03941f1336267c48f88c71a62161c2c28d0113663b248f0412388e63cec02086f50c360d4c26b41058ad2266c4ca899f123e22dc69885870b92340487f804500e501062c0804114aa3714505805b14c602bc5c980631a66038e0fe85d0808304b44d68d311352247c4d385690246295c2c2870114c62e54407860d0ad2237c2e385071026097c2e481050e8e19ec22f8859207e363c35188890e3a0634335889100820d940719169000504b652b8a630c1a15a42df81230b0202bc0bc812d0b0a117cab68ccd239a1fa41a981931ba6095a096ca57024605e42b4812d0e8e351475f412d94c618346b98821104a15a44078ed9132a14b445b85c9025a2acc4458e610b0e0816022810301c505e6531860d0ad2246c48f88b71336203c409825f0b9204142e38507104a20846b9812d0a5a2b4a091c34b0246084452a817914ae298c3068569081e08144d489a7123e2e5446f880f283e204c2e385c90a0e1c5c082825f22062bb451d88610caa23944488eb905860e9a102ca5714c618342b48825104239841eb877d1416081448d891f116e266c2e385c9101e0a3ca0f420594c6295c3068e61141620843be882507ae15a4102823d1256266c2e385c9101e0a3e40984df01b61d1c1c48d24847b295c531860d1042081438b8e071ae615a411e8a3914fe45e48e0858515661184485891109d2171c76c88990eae267c12f8812847b381c3068d730ad22bb451d8655238217f2102c23d15da4e020bcca5714c6084452a860d0ad2048c1a586ad02f20a3c4cd899516c622dc2e384df040a54447038f2f1ae6486c296872110d236ac44842058dea02bc33782050f2235d4718873d0ebe3a8c55281e5163e516a147c6f5015e203ca0f8747040a1e4471887c5051e38a40f2818f0e8108462c08dc51416048c56c82108247295c53185810696048c52a8dc509161b340fe882482471b3453185690c1a38bc37d8aed12362dc448f88b7126e266c2e48639101e204c091825f1bb11bee8be8a1a8d9b269c5ca86fb0d9a295237dc5811026016c6e28b93299d1b3653189a7172a507c38b8813101e097c46f85690c1a171c2e48507020a440c4d4891f0c4f2bb451945fd90d621a21a5c34b0b02016c40685fc8a5f01bc00144cd96c622dc471449d8caa0e741d189d305860c740d388f50a5d0d2e266870b0df60d2c2c080af1726422c0318a0b1b8a12746ba95111331127624e849b13321d1ca8890d31c621e440f2866f031e1452266c70b0df60d2c5318581015e199c3138b93045a13345058dc516924514410877d097b1b2c36684bd1dc51c2e1a58a63101a16045c9854e86971fec52b8a630b021ffc6e28a550c1a0d2c3858713101a0af4689877d10423bac4d347fb869602bca3087fa8fff282c1a58a632a4e269c1168e60869716041a5805b172627ca1a5c0af1a662954057946114ae298c1a5860d13662f4c4f6434b94ae298c52a870b0b022e4c1a58a1f0ad2296c8be89a716fe30ba385ca5714c6160405789631a661fec3fe87ff0e1629523ffc05b01ce27ca385c0af12c618348be89a7135a2e5469888131a020e244d9834b0e151ff60578d33143d1fee8498a1e89031c2c5b98481166515ee0578d950af51fa60578f3882f316045c94115822a05e217dc2fb13a91f9e0578b9b0dde2d7407547bb934e237c4d4891f0b0e040c2e447b9973e35cc55947af97922afa368c6550da23302313c0af177d15ee02a866f0f461b34365849d0936145411dc2950475135e12e87991eaa145c249433d801a127c3f59324863700e420188b085ab0b548b8422d863603f40fe833d103a3a5c1168dc5019a282c68684cd815e2e6c031433d94c602bc0fe86090f5d0c6e07e8a5d03fa02bc304831b068e30a46cf861b239a27646368a5b067a1ebc531433d94b250546b6431b867a0c6c52c89f303fa02bc3048e972052282c07e880d1eaa34cc7418a5a867b27cc0fe80af0c120c6c74b90291416549c4a688d1058a46ac07e8a5d09a62cbc4ec8f5514b63c1432e81d715d60f5c41a877d05ba1ae218dc1fd015e34cc02a857513e603f452e80af13b2018c505831b016229646148a330dd23264577899d283d02c660180af0cce1bbc058431b80aa298c07e8a5d0aea27640318a0b14b61dfc0eb831b14b227cc161831d19420f5c0579551067a221c56e847d0e023b9a19ec7e10af50c6e32e8a990dba401a07ec1fd0c1225e453180fd0c1207f44bc8e97045a37145058b930423018c102c0af1a6503f607e881d1d2e07f42ba82050cde02bc0668d3318521bd46ba8b65067a1282102ca0b103a3a5c0fe80af0c1251345a784d681fb207474b80af0c12371461480fc80d301a456641fd815e18243dc820514ba303474b81fd1416371440185a701f907f61028a5d0c1230345318a1f06c208443be94b103fa269a108ca1f0c12081452e8c0d14c60f6c3dc80af059608444ec8d9f13e60c6ca9384cd11a223bc4d38a5b1db6368c83e8bb503b621a452b8e5f10fa107c7cb42118c12081452e8c0d143e0e3453187b9015e0c8c2668a5b1252369415188d104221f1a266c3610cde38c426381cd03a63b9445988d104231d1c90f42058c12084474b87b314160b2c50f838d0c4e295410289d90646))) (q (q (ReplayFast.packedGroup 6 0x295459e8d9f016e298c3be8a9102ce05e44d440b9816e025402080af1b3e017c636803901721df470d941f28a6266a05cc581012a010402f805b14aa02bc59e8d9f016e02e41a38bc5056a065c3e5874702cd065e3278561295502e605c8173816e02bc0208095167a160402f805b04ba3c5413c803914aa367c0b38193031a15340b941938082097404a805f016e02bc6cf8c6d0b02016c52a8b3d14c605e44cd89a910262a4412f8a590ea628cc23593351242241450f84b322f62e7c2988ad2831b010404a805f016e02bc6cf8c6d0b02016c52a8b3d100205e44cd8813071229642b48a331f9616220bcca550ad202dc2c0891f0b0e161452c8cd70d021d54032806d11220b3481340b98b020254020805f00b629542b480af167a367c05b825d14c604ec0b3874701721f1a0b3c5690b02203c774899b1286247c2c28a5919ae1194236846b00ca01b44ea90df147504ee636951113ea4ee463d8945151103ae39f92370f95025602080af01d6059c0758095016e0104229813b13b63c144e7413b827629542b480b7012a0104075845302f2266c4a1891f118e064c0c68197190e270a0cbc56905f6069c77989bc831b27e44f789b3139e196c0c68ea8832715a448f894311222fb416182cd13de26cc4e786e9167606360d28edc82f30254075840f016e0104229813b02f20d8452a856904ba298ca0f880f10261d1c12f8193031a065c4fc89ef1366273c3a9801104b241b20cbd41f0e2e382c0cb82c3112233a443687d7135224fc48d895111ae41f40f182fa831b19bc0c641e398da11a467d8cc0832f2fb4881850d2949064e020813b14aa203c409825f0e8e0254a0f87170ad203ac05b84530ca606346658c6d08d2382c32a86611472270c4ef91031dba14342858902831b02bc37a87911f6505e652a8569016e282c5f481791a4e204c40789f913de26cc4e78397072a1d4c23580110dd22184a52904d11821a0c452827c82f32fa450580b70082097453180af133631ac46988910efa3b9432981cd0d664894234413b816e02542c0804104ba298c31a80af0b7e016c6e286f50c36282c5f48319027629740bc899b132a31ac4698b630f0a1e1c6268e6082f354448dd89f2827719bc3c88e311aea131c0e99219163103ae8e7804113e6025405b880d0b02097453185b11c9a2e4402d8c6d02760cbc52a86550ad2127440987ef133611ac5c340e7815e132204ac701015e01044028319166e16c42c080b701ce05e4075825d14c627cc51989d914b626f416181d705ba02544548eb7040505e602080af17361ef48e741678b62304a073c0b70b02016c07380eb8cce1bbc05780ea8247199c3f340e7808216046e28a0b00b602dc12e8a630c36048c3be80e71575048e33386ef015e4c7c76a81fb1dc1039e4d3952713e502de02080af205d02360f381e905360a7474540718036448c5e3404180e2039c02080af2b02023444f870d003637dc09182d30f66366405b84b7029644c41d9883108fe157caa78793048a147c0069158824701c4020808d0e1a37dc44f958101ce048c505412d981a1e4c0578cdf07a21142091c12313365382091c95d210102de0578d990f661c342288f9f0ab24c32046c04100e21604057808d0b661c048e9408d808201c4ac0805514aa04b404680b714150236a888569011902de096804100e201542c080af05a61ecc6cc80b708fe20c47cf8145116234fc94f40b780821ecc03882d308e2560402a812d2a22039c9b381230b0208b452a8569015e20344168f850a76059c0bd8d3f0fca065c0bc861d0ef640742818543070a0e2440a899b132a250c48f80b7112222dc2c28a5913b20b3c7b7877282f300a41d9854305b1059e02087b3015e20b47c2853b00e20b4c096958100aa059c016817900c250ac5888e870f9505e62c080b71336507a0b3c0410f6602bc4168f850a76052c03882d308e204b4a8881232b02039c02a8581101a152480e817900c2059c05b87e5133619e440a800b0712170a0bcc1c500e20b4c02084712a2208b452b90e5060e0e241a68815143e267c6988d0127a5059e02a858100c2014c05b800b133635dc2e1412d808201c4ac080550b0202bc60687931062052c2288541025a1d1c3b08e150ebe05e40b38e7712ae12220bcc7e10cee19d4743807d20ea12244bf412d981a14ec2a080af0f2620c4ac0873d0e82547c33b826324f611c42a4412381ce296a038c0710246039c020805514aa15a40968a5913e63f2c50f82c319d2422c48d8626825b01c4073804100aa29542b489f31f96544a038c12301ce010402a8a550ad202bc33d8a5b13e6227c3808dc1146634844ec8071143d048e4f989bd01ce010402a8a550ad2404c48f899b14b631fc50f81231e0a41a4505900f05863f1c32e91ec8247010402a8a55137a404c48f899b18fe287c2698a590082015452a89bd0ad2039c52d86551e65039e020805514aa048c09680e7019a05e44f98a1f280e138436789b082f31bd406680e7025a048c2c0804100aa29542b481790af63e0460e831914162fa453581e3031a270c4d986571eb1063683489f282f31bd409180410b0216dc6be40e781ce199c377812d00821604057817916ae32bc3cc84bc82f304b4091804106ae3e02096c1230082015452a812d09a6039c50f89f309c2) (ReplayFast.packedGroup 6 0xdc4872470b9eae1d042909130894f129c85147098e763d5c383c5132261058e0b18575134613e42f292af0bb64b8411c8b0f070a1f849ae4163800a01541eb840b2146015453185fb14c2177495790e302c60e24409899516c608b441245d5a262175237dce11005d1b567ee87b88d9b010468a46c586664162353c75b0cd21cfc6a3873d1c524cda34cc67723451a168c4880e8087011c0214037990636a42b68eae80032ed4165803700023aba341cb250d3253aa340c7d10d0a4e7a33cc22b20e5193e04393dc851f199c3f58b47051e2e62322c66b1fc10eee418851315c909e63c9875d103609e441892d107761f640a04627930a260c5ca8b6310ce208230ed10d0fd62f5480545fd839a1b5c563411187620fec088883310623e7c3ac87b71bd5125e35c86bd0cbe125a2dbc73d17e212f457343a784be23844898961074e008c08581090b6e1d5a2e8c3ab05a60c241828343038916de2c6846b0a4d16c63a78d548b3b1d441ca8e388b1341fc55d457b8782392a2bbc4e715a913be309898316c62b0c18dd057259505160a2831a815b054404b80ac89c31b1435d43d98ac61c221b3c7f50187263c42789831586261446d83d905960e346d18e8f06ce073406144d7864e3b3226ac2bd1fe5134e16190568997158c38187c4897b08fc11c9035007e13b48d7902487fb156c2b0803f166613d41fe82b5296912de15e8343086912d63a98ad089671fac8868f1d18e21eb401f44818686120224ec1710b4a17bc68f8b3317ee135400f44898caa12e456a447f80f211ce2d4873488d30af4a564461837e07ec6d04459aaee553a229c10b20d911463308840888b2ac455143dd94a2293c6458a1c85f7322c4f9418ba80226520c3c6f10cce2f8c0c383dd24ea169c2418b730eda16a43a38a5f25024d5c3fa41878de2199c1ee931b0906314c5f18beb05f606e40c48187031630eca2d911f2009108e9578e9685f71bc43338be31fb21db41ee92750b52169c3a384831dce25f452f82fb133649aa1eec7db0aee120c9a886f118a60f745a9925d0efa24b43338be30eda2fac61d87e30e8e4a2c88f81131f22018c1c28a191a36285a1eec4830ff206e46294211868608421e8c66d1da50f3e3c887c886cb005406843578cce28d418592ce86970af421a8bf7227604f458d422f8fd608ba197c66f0fd61672188c01b0e0e169c22c4307815e1bd4718823b1aea19bc614805f16310bf649c899b13522d4431b880f10263dac9a942fb97761fd48d281171d090a6e2d4876a851f1bb4339427daa3e44a213cc403080200fc3cf875d04fa2c042a082790e8109f63ae87d90e7e09e61b8881a84b31b5426542579256266c627423d83b60f7418740678ab615849008b3317ee04f40b78bd100cd08460df929b0d4e4bd423b801d208507ee0ba932683d30ff41ff803f0846447ca8e41e78fba31c20f1c2bb1c9d06962b185a128ce2b6c9458651057605a4a8541978e06120c2d08563251613740de801a83270d3c722418d931a34c44c18b63155105e6a538db282e72dc43e8939b0b0a161c222846700d219943308a8882cf0af4a61413b82b6345a05ec0b9144e298c7348a0b13a6010450e82df0276059c51286bf074602f20b3c0af0e023db209dca63017208b466140bd863a19546dc40b985be02e412e8a63101a153a05cc0ab0b460b7c05e80e6816f0f8427740ab8082291204ac9fd00de271a02fc645079d010e0218310808302542c0804104ba298c057805f00b629542b480ab239a1c0405b914515221df482384b4816f025402080ab0e0202bc4028581016e3f6c8e68b37167a367c02f825d0ca61f7c3f086690cd602e409d816702e605e417e943c82f351dc0078beb03ce2144a154173807e102c62e9319001e2fac7204167807205dc986856126aa44c448680f320b60994978413b8082025402f80af015647342c0805b14aa15a45058a1f174a266c7068890817302ac33487e10082097404a805f015e1c042c080b71fb6473459e8a632696027c01c81471162282c50f84b5299902ae05b80af0082025459e80b90b02017c02d8a551b3e20340b387470156200c0c981730a9a06943e58f43057d02ae020825d14c602dc04a805f015e367c59e858100b629540b38747015615a405c813b0cea078c0c6803d0f2e079c3e384fd12cd02e60558581012a010402f805b14aa02bc59e8d9f016e02e433b951102cd02e60558653012a02bc5e285810082017c02d8a55068e09742b48c2f134e1f8459e8d9f14c625ec0308ee90e8e05e40cb899b038a328a055c581012a010402f805b14aa15a40578b3d1b3e02dc12e8a6301720d1c5e281670e8e05e44cd89a910260e240cb8d8500c202ac75281c512360c0c1608fcb19d1065e01682bb19a2065c1eb8d510f9502ae08e80aa83c7010412e809500be160402d8a550ad202bc59e8d9f016e298c4ae813b02ce1d1c0c681e703c6282c50f949d1749079e0168b0283c70b4c0578d9f14c644c4486947f047250ac15f80610f8e3a943be891b16c62a4205cc0b90a9a064e04a804100be09742c0805b14aa02bc59e8d9f016e298c0b38179032626a4548878b14b502e605c81a5012a010402f825d015e160402d8a550ad22cf46cf80b714c604ec0b3874701d5069604a804100be0974057858100b6)) (q (ReplayFast.packedGroup 6 0x3a6066808f0176153a073cb6d0029033662380bd819a298205dc64b015e34cc00a8f93011e298437e80af1006168c0fe805314c6029e4f98a1f238626f203ac609097d014e05786f50f323d54a8c8f851a9a4c347c087cd0a8a07fc300401581563452006c08f14c20104522800d002a1fe42ba80751ba1005600a80af1efe014c05380f31c35029e029800d015e39741be90f700a602bc72e837d0cea029c3a184f1050602ec2fd86028177014c0578e5d06fa19d40538743089e0b4c2d180bd0b3d029e70a801500a603a470d4053802a0034029872f223e0e0a029c0af001a00540428e5d014e039c029859f0bf6168c2d580ba80a711e4029802e8177169c057828314c203f433a80571cba00543be800d0b2e180c278857f0a8e12943d18a630176053c41089ad1a6218e452b40e7815e003400a8085014e397416980bd80c2463c0578e5d05a6023c7618234814f003400a80a70e7243da053c0150f2602bc0068015010a19d405385ab00ae168c3a182731cba52443158597023215fc0a68b20814f02bc0068015010a19d43a18273005236d49458119014e1e4c05dc62b029a386a053c0af1cba0b4c00a809d0f2602bc4038a6306a60d542a7408595ba341458940538fc22b7422793ca802b0054029837d06ea2b743f080af001a3a2c139823f04721fe4042873d155613c427b802f007e26942d185ab00ae2b9c315903a810b023c0298add010a113400a823f01ce00fc1be87e1015e0034745827304721fe49458521017600bc2d385ab0232129402b814d173218aa042c015047e039c01f87330e8e029c0298add05a61f84057800d1d1608e476882b108ea11e4017808f14c24a2c2cb811901fa13243fc80af0c76079400f8f4f010a31b40a4883714c648ec05e89f281cf1d1c05380150472003405780e70a8a20dc6da928b14c6298407e8143a476287a073c0150e66014c1be8375001a09cc11c8d1525162b9c5318a550e8e18ac2a5880f0a9a267c69891d514ad029e05780530fc2003474587f9002a08e41398add06ea4a2c07385ab00ae403c315837d047e029c39e84f109ee00bc81d803e814f003474587f9028602bc02987e1002a08e41398add06ea0b4c94580e70b56015c2d3900f0c560df411f87470e6614842bf802f0232053401f849f0eb634cc63689f314b629644de89d903ae069c0534143801a3a2c3fc8015047209cc02987e115ba0dd4945859701cf3a9c05780bb08f22aac017811910061efc21c40bb963a1484289873c80a700340298381071202bc74588870cde1fe45fe8e5d002a08fc11c8db525162984073803f028650f492080bb01fa20dc4b68a6314c20034057840f157a34cc4f98a5b14b21afc4ec4143802a08fc073803f015e00347458273047236d4029838125161fe472e8b77009e16644ad900f028618ac0a64143815e10bc40340e7815e0034745801504e608e46da80530702047c017928b110e1cec33787f91cba00ec0738b7712b6403c315844681cf1fe42ab943c80a70054057800d1d16221c337873b0ff23974139823f0472003c02880f3005e00fc945851d0a32167c2d384a30a9638943154015801a3a2c057801500a61f84aa98adc80a73974a098386802b005400680af21ee014c01780e704ea1da41bf838314c2180c1698f771d860dc2073ce8b17e21cfc89892d125c21f8433a805112b5005600a80538a42144c3a04015801a43dc00a92e11c2a2fc200ac02f07aa003401787291d161f8433a866925ba039c301400d80a600341bd80af06f2397400a9413001e050c2538e150e82318c9ca85411619014e057800d06f2005472e94130ff22ff4007805106f60dcc4d193d50f2a34cc70a86b5098a1d0200ac0af1efe15d400681130a850036057816300a600547bf824110e600346028f471346023c493400d802a21cc00683af1c29003600a887315be1d1c1c482410cee00340b183d706ee10049de87a904a23032200ca6101fa3a4c5314377802a058c1208677001a09749ca8f510a2901d6120911f0b21005604780af002a39741bb867500ea1d147a8874280eb298400a84210ff2014c0b183d709e2113c27b93bd00ea2c741b8c0b913e501d65318a610b4616ac07e8825154e26b200ac4210ff2014c0b180af15ba2c4c00a873b070a023c349892709fa1504606401580ea100c200803f091a02bc3fc8b1315ba1084029882f0a760dc41c282390e620054a1e809f0b5640dc2a44015815e00542cc84c886e312341b8911f0e8101d634980751b691a4e21080af0ff2264c02983d714c2039c07e818b13e613b663f8a1e81cf1fe42d180e70f6a3f0c69e448d815e1fe45898add08420f5c3be8737094e0e14201838914c6023c62b44218ff2058c1eb80af1d4e268c1fd8a6114c61a4c589848d0cde0e24970842109da201c2d1862b1f32111a349c9a3015e397433a84f706ee1e543a2448d87f6058c1fc89a30ff202bc56e8b13070a19bc11c873b0e6e1234a1e809f015e3b0a2abc7f9013e16ac619448d80fe00bc223928b0c55111e0578c290aae5222029c0af05a6397422383ab27aa21cc0298b76888f058c62380af07ae1c243ef87f9088e21cc1c483b5091a1df4253840314c6208c4d38b950b221a4c5304709815e0b4c72e8f7f2a5a353c5bb943d028e1c24253870b0472) (ReplayFast.packedGroup 6 0x2bc377871b063200145cd86671ed207345058ee50b1e298a02dc00514162344a938d14801b014c006805500b602bc699800514161774031400d8d9a291452d80ab14c6029c254800c815702ac52a80051416023c530815913e502ae52b89f30d9a00145058d152a4e234412e8a6300a602bc5228ec30b4626f440383eb063e0d44a0440a7811e29840558a33015e30a204bc0e10b95014e05380971f020c640478a610082014c0028a0b016227c450e952717ba234447780cd1b463a3c1aa81ef13ad02c60478a61014e1bd404b8d63259a0cbc0588053000a533c50580f3050a544440a89a1109e26f420f8a1e812f298c047809714c1029e0478a61014e298c04bc053012e001407140a7802a4b34038c00d14b5014e0578053069a023c6ed8a610156014c04b863d0c76007a029cd15017201c4053801d2306014c04b800514160104116951114b6291450f800d2446298a05dc05514a901c605c8a5b0172029c0478a6100e2003405e4071811e02e40388a60814f1b3405780a706de2912053c95d0172023c05380ba819b298405ec097008200145058a1d174a267c69880b1137605741168638814f29849668071812e08b40534053811e01c45318a61017a025c02940a794c600144ae957d014d031617c8f36817b02bc1a68725002902ee5308041012e00145059497124902e604780bc8163295c04bc015000a282c68a825d14c602bc2d18b6d062a1a6c4018807205e1b5c18c8097069a122c05388d111a625045ca88f1135247ac5da8609289a295452c8a5b0c2e139c32a89d9143e28cc4de8cb5071a055a053c005293d025e1b88d1480a7287c4de8325000a282c50f838d14ae03f47b18edf23d50036006825d000a282c0578a5713b2023c69995810c76298450f89f329be25d44de400d801a09741168d14801b0034029807184ba00140964053801a1c5c0eb81ed000a282c02a8a5504ba02bc2078ea7235629844de8a3314ae0b741948011012e1e4c976883128be0f5c291940911a22354a93884b12a227cc0fa81f3239a09547e58ab51f5a1ae2006cd1504ba295c02a8a5503ae07b40028a0b015e297451982dd0cba00344f980d5137a0ca43608011143e4734a888071012e014c112878326824cfa04bc2cb02a6025c1f480df0626234c09b405390ca21a445c805280e3138c208890712bd014e50f81d7000a282c16580af1f5247344528a59128225dc8af819f1e05003632e81d703da001450582cb2a4e0c7445288d1129a466c5758da3293e49bc46e81312356125443289bd117200447d44005815e0034002805300e20b0c05880b9014e023c5308041045a02ec5228a5b14ba27646148ec303ae0b7418e8a33137a00441018a632052403c3be8f9f273a04844a98955120e22ac46b841103ea08740f940bb8162295a05cc0530ff902c603880af1a2a02e402080b1148a0d447df40b1800a296c0578071002a2d7436b85a304ba0034058856713b235943689418816302bc0028071002a2d7436b825d14c60b0c00680b126ce21b44a88a5d1ada2762058c0af05de0052038c053143e01c44f98d15008202bc3218a4480e3029c4f980af1a66023c5308005001a0b4c2388dc907560d1c5e291cd169e298c0cd93d526ce5444a3f86d714b21a3c49f944307ae10dc1c1813900e1029e0298a1e80eb062413b4071818a29b2029c01500a619ec2078005001a01d40478a612a2202c41168071243a276453186dd20224b344f9930101aa24dc50a407180e228cc05d92cd14c501c631d870f0162023c530822d001a014c33d951100ea00146c4840f09521b6c0388a6307c2029ca2182d31fd102ee0478a61016208b400680530cf6544405783e114663a4c1b7839d13e502c6029840f000a003412e85a30c9a48745314075800a296a029c00514b629640298a63002a4b3438085b30b5601c60478a61081e09740fe9519000a003452e8a150cba24e449b8cf9172a31fc4f99581092627643be82dd1981014e68a83e1081e01d44d38b9526b601c4055800d2a22001405781ad00a60dbc1884053801a01c4a888005015606b400e91831466103c1f080751352001403880ab001a544452d8cf9001a20740588d6500a502c637189d880e3103c1f08c1100e9014e002800d05a606b402980712306513a03ac041103a0014006882327be33346fd83150459014e0448b251169001605d80cd000a1d1c02980150dde02bc0c38ebf08fa199c2808f6907520792029c005001a544468a4005800a014c06680bb002a15d40584053802a02ec06680f314aa023c5308005002a3f6402986ef030e199c07380cd017602bc30d92e100ea0c647b4823b1dc611f41d481e502f627cc53182c314ae203c9808f2f132a062c4688937134e382445b83d707e63bbc1c1886901b63c0c2e4400581d2295400a80bb019a039c00280f39ac6355a002c015000a2c6c2ba8c030dea02ec0578c2901e61f34a838539080903ce00a82bb255d03a600680cd011e2984407899b1286014c53180e70176005407480f280a7307402940f3811e29840578a7713ee27745398c9918521ba451b40e9801a03340478a61101e267c698899516c6266c4a186f501761ab43068f2f1c0e35cc3be80e914b227648ea8eef1a26153442282bb0f8a25c43bd878d0a061ebc3748c9913e5))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4781815b103101c60028a97142e2a1476389e680bf030c3c980cd0d3219bc86980ed0fd601c402f8fc50df207948734071800a030c06690d30f261a64076866f0fd600c420780a700a601547198c3b0dee39cc0db849b277a43cc9368add1bfa20dc72889270a1e01c47c1813f040207fc23787650b72033e7b88de280bf017c36540cd818603b43c9866f0e7e1fac02a80cd03a60a540c7802d24da441c6ba40cd818603b43378c3b1f8a439a061c00d0e8e029c018844514c102e6002856f0ae215a43ea840f124627fc9b686cf23c2343c0d081a902ba3c0c40c4031800a029c0188a5e814f1e4c13c875d103602e41e180a716f502e605c875d04f21e4c02a811f079609b4133827d1c3a19d463192b081731d7413c879317fe206c1e480a78776144c93e40938dca11ac6a54031943e00c4047879301260fec8cf80a70fb23a2c5308a5b14b2088436c91e51aaa0e243a385b6814f1e4c8cf87d907aa0fec745808f171e174402d810f1c2900c650f8a0b0126023c02a8a55103a1c5c05387d50ae215bc5308a5b14b232fc36c89851316260c5ca89511586203c7d888130ea6097c01840a78126023c52c82cb1f9635a452d409380a61e4c3f58b471c6e4bb4316403190b22b4443c896b107207646ea8bd90a621e3c9a280311c120c5c196809880a7029c50f82f314c200343c9808f014e0bcc0498053173202e46348327019a030c50540cd864e03ec65e82b30dae36fc80440b9800a31a45458a8d144e284419383668127024c05c8d7f14b502e60498793014e25fc52d80b180aa19bc1f7814b15b62f4414b90e71bba115428a4093800a297c3c9808f014e0f5c04993bd05e602e42b180b10dae1b643e287cd150a283c512874705460c9c5b440b187ae024c9de8a0b014e0bcc05840bd8e224de205cc00d14164024058d3e114c102be00680ab864e287a049c793014e188c894882f0fb20f543ee91190ab615e401d808f103a4a2c0d980ab023a0464089811f0ca221cc049854b015e310424c937c815f001408f811d0b7602bc9ee8fe6815f0014006900926da27cc3fb80a1930a1ab416180a0812700142ad8623014e44a488c8793105e1f641ea928b0156044c3ee811f070a21cc08e881d036615e401e803b011e015452a84f70e6650f43e587c501d6024c04f86d70e22081c8de80a3015e28fc5278a8305ae27fa057c00526da1fdc4c2898316e22b0c882800314dd02ae3c9805502821812053c0a701562ef40d240ab81561e4c638882b0966296c92580a71de202bc2ad83fb011e3eec0f38055103a06cc00692c31d0a1fdc05880bd1e8602e205eccf1077e385205cc3d725863a143fb8985130625045b88ac325aa161c03080b1017241d46c2819b191e4e3205cca0f1386277c16584d8816326145f48ead14b1029e00280af015612cc925855b0f2631c41fd808f0fb2207463687150f8a1f342638e15084e469c9458be9030a06cc053800c815f0014055924b0ab61e4c638882b05b60af45d58e150ec205bc32881e92516059c2dd40ab8f2631a4a39824f056a10e488f864128cd029e3fb898501433f2c47a408f8f260154334875b011e1cf405080a71ece02aca398c690a821894a3390f307fa2622055c7930142029c63880ab0cd21d6c39e84cb252a20ac7ca940c814f028433487930eb61cf40478055266e156c87980a719ee00fc2019294814f001405087930eb6023c334873d00aa132c0538053015e1b5c3828a5f29da528a050c0a10156023c11f87930eb619a439e80b1080600fc29b93368163028404787930eb61a64334873d097a02c47c386a90e0a1a543838bb2816302840558279011e1e4c3ad86990cd21cf425e800d00aa4e0c879851115ba15049818b4107020e2454e855c8157023c3c9875b0d3219a439e84bd00aa0fec7b38b8f28e61a547a640a1814202ac00686690f261d6c39e808f00aa02bc36b86ed0e0a51cc1eb8e8528a102be3ad8669015d028633487930eb61cf4047805501421c0c057c6a517963e1a050c6690f261d6c39e808f1c5224bc33487930eb61cf471480ab011e1c1400f80af28e6519c0e58fd1271a1f2c877824308561aa405080d7281a166c06740af8f2619a43ad873d1c524cdc04740ab8cd21e4c3ad873d011e01542a0851721e638b2053c7eb03ba1bb402f408f8eb63df2038cc1d26321f2202dc73f097a1cf2029c6c91a9101062c2858700da409a00ac0050c9e4b4a006ca5f000b014c057800d178a2d3c36b80150c86023c530822d068e186c6cf91cd05be029c20780051416016c53180710fa2296c52c8a571eba01044ec407180a6005400683470c36016c53180af0c86023c530822d239a00145058fcb1d71016e0298015014e12a400683470c3601c2020cd6705fa250c67c8cb51ede0754a2e800514163ec49308ad1104a2acc4d68d3114d10036020800d00b6029c25480530c3623cc5e64041801a029c25480530246016c0478a610082014c00686f5089226ec05380ab13ae00444f88335000a282ca9388a5095202bc524952307261ba40f988c9039a2bbc71886c3149902ae05384a900a6003437a8449003a02bc5cd81c880b7014c0578d3313e6023c530805b001a0c1ca88861b0632001450591bb1336231c5a18a59034e276202dc9f300b6029c254800d00a6) (q (ReplayFast.packedGroup 6 0x207c4a344018fea260c5b18a1f1416296c6b28d4286d3287c5058ded07160f6c1b185c106d10fbe5ad83e99042183452b43dd8faa17321e2c98316c60f121e6c40300150f2e3068a62878b298c1dfcb8b14ad0eee72e8b7706110ea60618a251b2e286a162c2c529da030a1cecceb0fe50e6641d83938c1e2aca1b4cbe906d2282a150c70505410df60b7842b24650856127834d16660aec3b094cb0879084e10982150e2200721bdc7e10cee19d47674379844a1d0a1bbc05b15790dd607883711cf60a221b9caf910d2490c43e809886e308b433a873c83b70fc43c581db0bf10dbe671840d19364e9a1b5c7e10cea0a241c2436784724f2c4d182791cd50d7e869866f0d321cf4117822d044a268c01f92e11bf90a7633787a505390d661ac873c86bb1cf41ea8359844a00ba015c02b20610d5e4108ce10c6d064e15e819317810d561cc822083270f140c94353857a44ec72094d4853b08bc39e402b986e1c4415e829d079a1e6c015433785be0cdc0a043519802158c3818458869b093c1a5c255005d0d1e0b48b1a85330ad414c87ca8683093c12a8c771c821f3c4d18e22866b503456b408f811e10da157c6630669098e13182af12190cf638282bd02d22f7c72743358cca01a2199c45f1a71085e0b38705057a3d9c00e8d2b053a085a197d1ad0c010ca62b48fc6864b351c38282bd16121a8a16ec5c71f1a18e2149c305061206fc07341dd829e199c3f586ed1e4a05643cc86a3037236440f281dd05ba0a4c3e484bb1c750ace37986670f3a078415986010f92052435143238e0a0c72190cadd0dda199c0f3831d1b790c7e0c38fd90dda0c5c9708f25063e0fe41fb8b1b235a136c2be431f8dda0c5c56e8f251bfe0c5c56e86670ba60e040078ba6863b19b46cd43178cd611f435143158e0a06fc60086830d550c1e13e830686270c14181947705f50c4630682fc85f3208c3c382f8860f09cc01742fb9eae118c03a42f98d6e0bd65da8ab285e7206c1398b7a844f195c11381a103b2218a04bc8df12b20bcc2e2809685e7237c46d836b0e3e172a177c0c31a02035a04bc72b0b8e089c2b7809685bb1eb40ee8545261102c63d187eb216602c47e0429b8cba1e045af4197832e17cc5f5829a832f065c945877103450b5e1cf8ad0858b0c9c19180e284631b9411842038df2080a158c6f306ad016e34c805a839b1eb40e640298052562a14bc5bf0bfd00262df8008801716fc00542958b7e13f2144d41314a903be0778a54850b173c52a42838bca295213fc5e914a909f62f68a5484f3175c52a40f181e2295207bc0f714a909de2f38a5484e717ac52a425d8c42295212ac5e314a909462f08a54849f177c52a42438bba2952117c4f914a908b627d8a54844b13cc52a4221a5ca295210ec57514a9083e28c8d3481cb0b1407242078642134a101c3430695080663287a083ff3e1c3d541fd807a2dba0fbc5690f7507ce3f085ac83df083c02a41e9a58a00320f3c70503ed07561a08c4a815b0c9405641cd807a0cf20e5cdf50f81072628c8b1680571bfc01541b7805a3eba088d119022106b61a2849c834b1bdc17a419f8cce1f0a0c7c6690ec5062e169872683131bc446741858fc23e220bfc3431139026e378809a82f719bc3d34163869211820acc799045d055e3b384c082a70054531414f8cce05fa0a5c221001901de9608076829311347d541419d32038a09fc5db14a904ee5008077066628b2045c08b0fea04de19689c4800b00141ee412d800a4db2091c00529290476002869c821f001471f4105800a399a07ec005258d03ce00292d281db001463740e9800a16d2073c00506bd038e00289e481af001453c40c3800a28aa05cc0050b71029e0028358811f00141ae4077800a2a5a02fc0050b7901560028a4e80a700144ff4031800a1fb2012c005150500560028717011e014c053803100be005452f881d0366015452a8a61148a295c0128a590c16024c52d86d9197e511c6a58985131a0e841cf846d000634c47db8d36804b322c5e78003126e261431c86370fea1054409899b132a041448f88b710e24cd42e38909253a110c784401580be029c018808f002a10fc0068a6114b2296c02a8a55103a1c5c36c8655197e511c4c283a1073e2e544078fef0ea625bc42e83272072035a00ac00500be029c018808f14b600540128077152e2a0c4f286cf13fd01de03b938514c1009600281ed002a015452a808f00a6029c018805f081e009453c8a971506248c40989a1109e02e203bc7f5197e0ccc4fc4025802a029c01882fb14c100560478053014e00c402f8a5b01861e4c97a8015001a009423f864f20120e249af402580aa295402980a7011e00c402f8a5b001a0b7c2c08a6114ae29647e589bd0db232fc19f815d179e511c4c5898d004a183c30583a1073e25444428d3110ba216431f887510ca3edc03b84ad05110056002801514bd03861d0813a802b298400292c325ea103c02a94470712005407086991fbe5252070c40f2586507206fc7f91fbe037a00ad2f5002a51fc39f8677085a071206fd2030b3d035e36c87f313062b0c4c5895111ea08f478181d91baa36b4298878e81ab15c42b482c321d203360d08f03117a09fc0ad815d1a1d02e6002840f1246204c4cd88c713fe2a2c32a936d0586344444881a10352) (ReplayFast.packedGroup 6 0x18345118a4714e627dc2b482c30fea036e1f08985130623d432a8250809f0004050804905be013c06180d714c601540828a0b0c1a15a48be83b705a626a44d389ad123e237c69885c905de036c5d68463081604842c3804300c20c6418240439352234c48f89a70ad207dc2c3807b00860d6a027c0010142013c2458a19140a28344248b8a809f00dc3ae8b88800300dc000804f09d6028450580630e0a3c7c0de830681ab1de415990ee809f09cc01b875d06ea4b44439822101aa013c5db823f06d64eba027d2d1070608e402740d58eba0dd49688307027e08e41168f268003000400640cd8a66164a027c27d005d000653180370e2e02840248001025a1fd44c18b631586013c066848b17d2045406a8a23144a27b45028a270caa0c3c1b1906323824ae206ac12d03de2fa43fa898315862d8c4c294b10d6e2ed41198279034623d495c830e819b013c02480a1000204b43fa898316c600dc06a8a1d144628944f68a27058603341f883f3050b195436c87f513062d8c4c291c10bea4214a4c424b8c263e5c64140d5806e000409687f513062d8c1f080cd8eba208c3be869904fa09cc017835d25a208e41b5404f800204b43fa80370e2e1ab4027848b01a9013e01b875d0f2219bc13e835c800300dc0508049009e033408a848b0002288c5128a05144e1b6465f86550596076c9b2949913061844309856b0ada2b0c95c8373065a3b92000c037019a2a8c4c2898316c639940508049009e00dc0668115091607bc38b823304f252c4165827304fa00bc12586130c2245bc43288b9064e2a8ca208983131e0aa4561884f083a057400041a38d661abc0d18ac50fe109e6507832715461b6432a89851306076c9b28b7115861844309886904ca526495c905284cb1f5420d423394222a8c19382cb09de3b320f7ca73141a29d419382cb0db232fc0ed898316c62b0c83e9098822b291c50e8a4b03de0f8419389851306263c5b18ac3109e282477b8e611b4a0fb483185330002219417c40cd8eba0dd41db8f5704fa09cc70b404f806e1d7405087910cde0a7481583710e7e089497a83c904fa0a1413c80cd06ba08dc1328233080e0c2401f8f71009e04540a64037806e003221bc60d17161b545cf888b00f624dc4c2863908261fd203dc56916e201ea218c56919ea2e2a217ca47143a282430684d68857291c8be8a1c87171db43fa91a5063204b416295650a3a0a8217cc15d1172089a01bca5d14c60be432e8653006e1db421586ed071510ae2158a2685f3298c17c8a1f0857296c1938b5b192d0be6198803719da066c21782f9025a1fd44c2898316c62b0c50f812d180e1adc462861113e60f8485c82c31de63abc41142f9885e1db469c845f029e0b143fa898315862d8c4c28a1f16e227641f092c905f23c842c243318092291201bc03700190c3632b8ebc806f00dc531407b91be161c1028fd2806f287c01b807a82b70b0c95d4073a5720c3201bc42f14ba37b40248a4514b2287c01b812d0fea260c5b18c1b143e04b43fa898f109e2634698888513062b0c4c288c516e225044f986130c221e1c40f907f10be21fc21586e50dce0cc47a98099193900de52c8a1f015e1fd482886110c261e1c83f88b910e2207c16f8049148a287c3fa8985130626344c7894116e22b0c698884f08561b9c113815b02ba2dc485c8073006d10ae4898ca9086221642158c9f0aa610642358a6688631d34856868e885f028452b442d9672557a215cc9f0c7d10860d385690cae1fdc44d8985058e0b244a08b710da61a441339026880b1b7c6c58a3084ef379452c42678ad2557a050c0a1001909465b18ac3173e0c6a050c2770eba556405091190cd22d546d78db304a2099c1388f450e86155414a40a1aab2052c20287f52ab2012412889f3148a296c2b480a0880b09dcaac814b0e2e1ab4202848b0fea054c06ac98316c62b0ca588bb5143e2fa40a580d520ae31e2202c66f0f220f546d943598df203aa13bc35904ee298a1acd559029509de1ac827708031db41f3c6ed0cce0e2e6978d3886d3293432b8a4886b34464200427794c655640a587f513062d8c4c288db22323994128836913e509862b48c60844f10748c38418841725045b88aaf11e9068e1938da281f318d484c40dd8ad22e3206ac327210503363b48358814b09046fe4097930a2964a3c8a5a80930034024809716d61db46da82710345025e87885f1025a4b643fa8983158610140248b6b0eda10c4382949e8093003452c8277002a10140248a2721e217c4096827713e64b645f486d90fe626144a088c5256e262c4a88a050caa23d405d8ed712b2236c4c78a231452089c46e8c7307120294305878109c61d2c04b40a58ae209841f3404984ee005496c90f117d210142f8812d04ee27cc05d858126ce012405287f5130a231436280bb0ade15c42c0898f109e03541c58c9112e6033206ac98f109e23143628a110db202ec2b78c73071243a40d380d4814b4d9c95d4049941a29dc53a820b07161b6457e90e90fe606844c28983131e236c47a8ef51586213c9fe8571107203e464980dd10e20294024441f8a7e0a52202c2770be24b64048c7eb173202445a3427794c600342028276882b29cc3728a368823301c511437586ea03dc70d44058be243c409684038fea260c5b183bf07d2))) (q (q (ReplayFast.packedGroup 6 0x345f48a5914ba282c6f689f3146626f437287f7130a260c46288f5158601ac76d9077009a31d4003404d809a236c4a0800118ea291465485f50ad60392076c0ed0001030e04c800d103a0004061814b019631d400387f51bda33ac4f940d79d9a284a061c001057a0f041a18bf7096e0464724813d178204141b740998186026452d40c380023eec0008c7501321d742bd8717001a0af40658007022a291406b871117c2390414b8119018504560a58be9192a0332082c001057a1c445f0802b16f61762076cfb902cd038e63a800081bb1db428c943681b715a4a6240d7838e052c3fb803714e627dc53a8a370caa18c2066ca73182a283a065c00105e61dd418340c380020ec4050c9a30871026600087910eba2e8a014c66906ce08bc01440978ad2133202ec22d027d015679581408093082c4c240078ad22912000c00d00ba000400389f3017601240968097002a2dac3b6838900aa28745138a29058615a432e8c43294a1f5c4e9845f119a1c146e640558002005404b800713e604b405d881d009202643fa8985130626345618d31036629147a08055058625dc52e409981320284061805d00022dac1c4876d002a001c4f9812d0176032c4c287f70dae1b7c37080cd14ee28f44f18db30ac63022066c5690cba52943eb845f119a550c35540cb8132028400080bb0ad201745b583890eda001c4f988c51a22066c65340c3800202ec2b4805d16d6047c3b68097000e27cc096804914ea0b0c1dc8db31b1a09c465389850fee1b5c59487cf0d5619ac2b18c5e814301740008b6b023e1db400a8097000e27cc0968049148e292c52683b914163634a4b80a111a2261496a84050fed02c636f8a3081430b0c40e81b312ed015602a8a888133001ca9f409780ba0a3c000407b8c1e049431c40558586390c5b890130ad23bd4248883d108221ec446809919663f9402a807a80bb0034000801500b9024e76b845111e9024603482ed0cfe1a0202ec0010092207400389f300ba06cc09687f5130a4d9c758405d80ba00040488001000e04b43f580930ca61f4c5cc8b4707ae4ef433985fd29fd024e0248001103a06cc003812d02b627ca02ec00d0002005402e9367000e0004096881d009206cc88c8be911ea025a02ec001017601742b480b11afe001c5f4812d032a0f6439187f7130a37b447a405d800235fc0038be9103a01240d98049149200040588a4d1afe001c096889b032a275a02ac60b0725014e16980e70625001e0068001002a287c02a8053000202ec1988569000e2a8c4c2898316e22b0c2c2845f0eda0a84162949e80ab3504003405380020cc400383c70122000405d83b705a6014c54f8061212d014e33383c7076e0b4c68e91b721620b5417d807500ba373c0e693bc800f000400a9559000202ec0248043000e283c51280531491001e00080432ab202ec0248007145229345098053954615a4165898511ea02449b34007aab2000405d865705be0cc42b48007140a0b2ca4c809100971b645134007800202ec0038aa3130a02ec2b4830c800f15a40498657141a2a8c1938985131a001c6414043876e0b4c5c48bc11f4a044c17d400796e2124485c88f51a6203742c2826508ca2454003852710ee3d6a01bc60d0ad226144c1898d031a2dc446f8b63243634c466285850b8e35cc7ee84430c3d00962b4860d004a0f6c6648a2126ca10c44d38509095e237c2e384430a4a13a45608552804b18342b480251352269c4d6891f11be34c466285870b0a171c7e98e430c6e110c2828204804b18342b48b9f171635cc4108437082631e429682dc8003000405080490086052c01280c301ae298c02a80530c1a45f42b482c3123a252462a89a705a2060c46f85c71fa6112c025812b000e21fc04c40258086052c01b8025000201240658a2f14a6280c2b487f5130a2dc4462858508be0e440cd8d1107122d52065c0430296000401b8717014201240668a1d144627b42b4860d1e821fd41618ecd130a260c0c688f500f6486c330865f01950336021803700021c5c050804902961fd44c2898316c610ac5cf8569019a183490d8cc9086d03365618b63029627dc1f082c3236a208c47a86b304a1010e01b80250cd20004050804905be2fec16280cd0186035c5318055020a038c306917d0ad226a44d389ad11a6237c69885c705de137c81587911c3604740908042819b00dc0128bfb058a00043ae87170142012406d8a2f14a629f44f485690fea26144c5898d16e2212c4a88d310b0a390c22f83911a723e1c0cd8a8f0dae1c0c0eb8a43169607c425584b1054a1af4066863681b7009400080a1009203b406d8a1d144628142b4838b076e0b4c4c289af130503b60008037004a2fec16280a106c251940c786d70dda1fcc4c19365158618340aa40db800200dc0128bfb058a0284027c7f513062d8c1f083be804b000401b875d0142012408a804f01b6030c06b8a6300aa00943068cc90ad23ae407689a681b7519406d8a2f078a2a8a06dc0db06c210bc2b4832714462894306843126ca19f475c40db8e2e0d843fa81a3085e18342b48a2314e60b2c06d4115822a030c06b8a6300aa0094029917d0c1a15a44d38c5501db237c32980ed1ef2171a08aca6302961c5c08a81a38fea260c5b1842b1c5e10442b4911b031a486a08ac14b0e2e) (ReplayFast.packedGroup 6 0x2c5451686e5085a17d40098231171a082c3e986590d8a01a2071cad120ae2aca05ec14b017903761e98352817b291452c8001017a1fd40d78984817b005c4f984a9012200ae01580bb002a4d9c05e95111b4e030e05d801501c602f60008569151a2a4c36c9479130a25045b88ff70da6099c06185848057103c3fa8985130626345b88b95118a2d8c69880dd1ff2382c071802b017a1b6453a8a8f160e41ec0c68eef0d163edc0378eb50c7d038e3fa8985172a382c7fc8b710faa0b1c16490270b09037600087f513062d8c4c5895115362a3453d86d923260b0c06bc18d050902464f987f5130a2dc45ca88c52a7e0334a938ff9012200ae3e8865b005502465ca88f5141615a4407941f0e8e01563c8835e805719645c68090802f003452280010056005c05d801526ce0154542951117da369a02ac02b002e01540a580bb002a27cc2b482c300d50156015801713e6037402a92c30db20b6c6458a2680ab005c00a80dd2a2200ac4f980bb0ad233cc64580e300aa035c3fb898516e2099c3464055802a27cc05d89c7136e0b6c02a84211361038e00a89f301762a244e28a2701ae0b6c21089e081bb00040158a8d0db2005c06e801500564d9c05d8569073a27ca06ec00113e604ec16d833681b303c470a8374802f296401589f3002e071c06e80d90fe219540e3898501c6052c2fa40d9947611ac3f880d9130a1f4432d865912822dc45ca8231054e3fe403440dd8002071c5208b15151a195406cc7f119ba26144c581a1035225045b8820b120a004c0118d3a817b1fcc4c28941172a17d4a028ff91c1621647838eb081672f6c56a401793e6005c06b85af0ac600ac06680b30dae4b0c00c8c3d017a137424c8c5a81af04b419b8ef1187a30dc267813481671fcc4c285f514b619540714017895227cc015814b002e02cc96186d9138a2a3c03782c31cbe32347e68a27130a0e8c1d280dd26ce039454440b38952044400bc00113962a3403786d90caa336c1618985131a035c06c8b71118a17d485c888506723c1c0d38853002e02cc564858c82231fc44c285f501c61f443e9904c81c71fc44c28b951ff225045cb940510b23c1ca4c82c9204e0b8c8b240dd9b260af461a87471c2a1df470d8161190900ae0068a4514b2038c06689f3029603743c8802b0fea2eec94b811102ce2e8c1c490b482231fd44c28b951ff22dc44a08723023a17d45c689d91466069c5bc90c900d1038e06680dd0056028c0a580e3020b341c3fa4101aa221c8c3fb8985128209ec2b9952a81db1b9451840e585862e5446290b911ea331c86e856b159500ae015800c81430ebc050402b948a296400089f301ba26f4037823502961fd44c28b7112821e4475280e300562e8c3a390331465038e3c8866f0dee131c1a640dd819a052c36340cd80022982065c85d21922102021c0f704520d32015c72300aa1fc44c2811d03210006021800118ca010caac800118ea00040218fbb00550136a6584388057003406580430056000402689f3066e037406689e913ae044425985690202045206ec02b009a27cc19b8043000229245438569022212cc5f48114819b00ac02689f3066e010c00082c3019a293454a856909660452066c02b066e03b4522404d8002010c015881d029601344ef89e3139e275c32b82c30ad218c44ea856301ae26c40b885af019a3ee42fb8db302f22f0415d853d0f624e9c21c40d780de1a22026ca59008644640a58be9009a29344fe8a13034e15a474e404d97d2052c02640cd8002158c37b8db315fe3d7a026c0071135010e071800d0056276402680010af6010c06683c116d620740d98a0b14ba318452c40cd800201345b08001009a010c2bd80cb005603344ef89dd13d2278c4eb89d10c1a195c74440cd819a2a1c5298a9504c22862066c32b019a1b9c06e860d184e035c082845681bb291c53b82611419010e000857b0085030e7a99026809b00340008c75009902664ee8a77141a29f44df8a74809b27cc02680dd00021db404c8be90196052c01580c316d6305c003838916f60f0c281851d01ca048436b87030fee261446288f513b23c3c175939b02e60abc51e41218d463f2435540e5942627446218a1081870394061804c81cb013406e876d01322fa4065814b005627745238a770ad20392026c00118ea0132066c0cd150d013602680ca823b27640d38670823318443c28d5c809b052c0158001000e0134088801517d204543f5910d0c3a2e643cc83d707fe18b42a2817d0dae1fdc4c2898311ea2b0c610944a822b4b0c9b38aac809b298c52b8001009a0d841d88e4b02961fd408a8037149904560a587f5130a23140158001081e203408289f11492275c1b482c32a460a1c66941058c1a1fd44c18b6310421e146b9898511be15a484b8fd30b8e0634248804509ca2bda076c6e70841039662183e714e9030e06e876d0132032c015840101850376000802b16aa32ac5bd40c3866e030c54a89e9091e294c54785691885030eaae89d10c3228443708d58813337ac000404da8b600ae000802b18ca0004015876d0e0a442c15e80dd17c23a6a015c04d000202640068a6314b227cc05d8c75002a0b0c5228ded065218c44de802b1465026661c800080d74d9c0e38aac8057064c015404d818644640618001164603b4aac814b0132)) (q (ReplayFast.packedGroup 6 0x26145ca8b71002619ec583818d10263bbc12f814113f627b48bd916f15c2219488188710a1a46242c2858d02ba25920a0c1411309000600089f0852f295c02d87f50466291415e840f00261c1433d8297019a09cc4f942978fea26144c68d3113062d8c5ca87170eb600dc06680d910260d5c1c4860910e60884137428f81b24c3c39f873d06ba0dc411f822f075e3802139c985172a203c409825f13062d8c4c68d311dde06345b8915b04e60174881850d2312522c2c6806f1ef509be06c813f045a08bc56e85828467282c4f98d29019902de0eb80b680b7016c00641f3806209ba02ec98513062e545b18e0b0465016e531805b03e6018c009828f0fea260c52b8b6300ba04ae50f83e12885017602e87f91f225502042cbbb02550176353877d1042208c304860d07ae0a0c06c912500ba0212147c183299e28444e886e123c9016e53181f300c6295c00987f51416260c5b1805b0fea0a1e4c58951050b296c13ec9d9195a297202dc75b00b60a0c014827984fe00ba0fbcd6d03ed09ce7058a8904673e9c663823280b718343ad866917162084aa083d70efa0f5402d81c30c8a39fc56e83af070107ce4f980cd03e609c66458a1e84df1c143ad8273062e2b720f9c1f313e508ae0ec822a84cf16742d88ad083e7033415e80130e0a0984137803103e6121423e8add04e6298c13c827104cd09ce382875b17fa0c743fc41f38fea260c137801304c20af43828f8714c609c4a2183d704e607cc141827884f7203c03d84c284f30af4382943684eb09fc141802e84e71fd44c28b95184a004a137ca63002609843fa898316c61c142418f8707a20af4138826f0fc219ac0ff8289037a1a5c211882510420f5c3be83810f92157c97042718fea02cc21283ee84df1c145f1826784fe2faa130c5290fe9096e1ea86fa81431e4415e86f917461f340508e14809b4a2c15d83ad0099040e3c8866f21a61cf40818e2906b1004e009800c846708cc42c4235a0fe38d443242339c0e3122002c6b11dc900060008004846300044c342298002394a087c001021d082e00093a2840f00049f340fd800203f2102c001203907de0008a9283e3000451641ef800228020e7c001139507360008a50835f000454641a9800229ea0d3c001153506860008a40832b0004303419380021dea0c8c0011509063e00089e68307000450b41018eaa12d2009c01314b102ce30681008027000400980b3030601dc5464183800202cc36c801524a21fca0bec7531aa905e636c87f313062d8c4c589512326261447e865512822e540b9898f109e055485f83e5217620fc11341558db204b424440b394c6055406686d90caa1fcc4c28941172a05cc4c18b631316254425c8ac313e6382c05941738eaa204412d868e82df1b643f9898316c6262c4a8898502c20e5c8f24161972a139c36c865509722b540adc3eb219d05560098a5a82832e54276413b9c361f143e3855b276104b61d091e4820f04bc01740d78b421bdc2b180d7251609d413787cd163605a482e4013819a004c03bcc81002a507a011c7991745004e083802313e6004c03b80cc8207040c3e240778fea2614a938a0b00ee04b413f8e14825b1e44337827f06b904ae4658a2280ef1fd44c28b952a2201da092c3e31e2103ae3a395110cde1e4439f873d02421bdc714885501d5048639f84c70f8e0a3415f411d8f220122083c02313e603343fa8985172a549c08341158dca28ca088c74700aa5442083c80f0e8e54443c8835f1415008e52c8a630fea03344f98bbb00464a5a081ce290e7901de55c8a1e804703344f98023057a1be403b898316c60fa41df881f14ae04064c68d3113062d8c4c28b95101e1d1c1ab40bd80e2203a03bc9852a4e2a6437c82bd14ba282c337879107aa02f2038c6f90e8e54443c8913a804729645318023019a03946aa4047973e0452011c9f30222008c07286ad0fe62eec46587f313062b0c5b189d3040e0402011c001022227cc03b89e728de28b43f98071130a263c1b08941118a237c4278023008e0004516898722cd008e011850d0a0e1a448a087d10cb6196483c85cd111a011442040478fe6260c5b18b9f131e213c4c288df118a250408e839b1ff60bc41748691008e040c08387d5058e0f7420c85c908860f8c30a8af6823b2e7c77f8859022b41fc55b8dd6822327cc356840f01ca1fcc4c18b631586033410389d902031d543f98985172a382c3a9886111820aac42e8ad10e92260c5618b631316212c0d381f117b6073c5598f030c2a486a072c6e713b1035e37b85631ebe4a2a061c3d71be502f672887cd005e02862ad809382de0282048c3eb20fa0c6a035c60d16a101262b186f70f8900ae2b48092802f14bc4c24013801a29140a58001002e02f40098a8514e627e451c87f5191626144c1898d16e22e548ad8b63158634c4a0f8813101e1c5c00a83a322062a1c2339189031a3bbc2c6806f040e3dea009c017017a27cc01580bb002a15a40248101002601a4061806a80d31be43f58799057a541c3e6853b105d01260008a41162a4a343728049204500ae0008017017a27cc3fa89851316260c4a88b630026024401581c708d6044454d8a8d14f619548c9820b0faa035a009c7f5130a2e5400981110dca31fc50d401380021fd44c58905130a23145b889411482) (ReplayFast.packedGroup 6 0x21638283fb1a920cf43ee8e9f06a5007e5198a0b003e26f202ec2bd0e0a3f8c06e4017819a017400b407b8586310a00bc001002e02ea02ec0cd000227cc02e8c1d04c101760098001017600544f98a5d081e207402e826100f602143a38b06810b1c141fd8015064a0d4c19187e1028a4ca203dc26106c2296c0378a570fee263469889831586262c4a88985172a16c47fa8e0b15a2276447482c311ba01ec1fa8aea80bb27cc1308a5b0026000405d801513e6297432e87f5130a262c4c1898d00ba2e544a88ac31a62382c1618a5713b21b8499f81d719821aec298827a80bb0f441fd8703130a2e5440788130e8e0e241a983171bf9010e508865d1412010c88a40299426293404a8ff0803f549c4c28bc2800300340008029019a005e00b80a30135005e003800d13e626f41048a448003004c00b800100ba02a4053808f030e007c042408f801a46945dd89f3252e0332042c0bf1fb21bb43338b1b0b4a450c0b68beb165200bc13587c680bb005c0098fd9000202740b480c300ba0cf41fc808480bb00340098001002e1fd44c2898316c60334047877d01aa0172083c1870dda0c5c79284a1065d03de5f5810681ab2aec50540c39fb2199c05f8167023e079a05fc5a5030e1bb400f8fe325160c5c91c8364813b004c00b809d000102a6009801700023f6433385f303cd027658d808f8dda4a2c7f1812e802f003400b807f819a09c44f9405b8a1a0e7c881404d8cba33aa00bca6313e601fc0148001019a005c3fa8985009a023c522404d80260cf43fa898b12a20a141fc875b0099005e01480cd00b6005a04dc1051489016e02d807f0002004c04d80130fea262c4a882850cd2386c47c409b89aa07cc97085f309aa2fac01781bd042d023e5b8852f1d490216970808e802f005c522405b819a0004009807f00b600041fc8013067a05a438187f5130a2e54409880f07121d1c21c84cb057605dc6e88dfd038611dc355405b94b61c0c02d80a909aa364c15e8c3525c21d1c5f5877d0186531a021ca110dbe281a014c00d002600a43768667000208cc021808504ba03dc04d809d027e090c05f409b81ee097401d80130ac61fd44c28b95049e09541a680cd10262fac1c482d9044204fc06a801b023a026c27f40d58dda0ae40de83cf1b0e1aaa04ec6ed0fb6088410e8c67013902de0f093f28087010c37686670486021401c825d01ee02dc04e813f017f095419a409d86aa027205bc0f704ba00ec37685630b5e062412a8add17d6093c1a680b3079e13fc09f9239044102163768b1b010a00fc12a8e5b0699021637686670ab60212059c26d04c5027633387db1cc50216123834c8087021401ac03502d209741fc80f70086053404e8adc810b05c401a824f03c60d3201ac6ed163609545f587c50f8e158463b4029801a298c4f98029006a0332014ca5b0026000403f8029010a02a63fa898b12a209f2014c75b049e00a41a6408589aa1c14970825517d60d0203fc233001901be37086df13a9017650c95271405016e3ad813a8003003400080cd13e600d60a087f48057074440740178ad21fd400b8c828003295c0668013000200d402d802b0fea26145ca805d14a6280c54a81b31906204c407874f05c2097c15788f480bb27cc3fa805d14b900ae01a801300021fd44c28b950056203c3a3831e80c72634698898316c62eec30688211ae606347778c790c4e0bf2015c013000200d402d87f527f600ac91e405b8ef224b47914035800200d453180130fea0af437680b300b6297402e89f280b71e443ad835f01aa3c8a01ac2bd0026000437686671fb2061c0f382690fea26144c18b95158600d4501952714324b844078747062e0c7456e807f0642003c1eb8baf287900d63fa80130dda02cc13f402b930a549c02e8a128003003401a8001034e280c6458a2e800300d4015800114ea27dc0d48a23016e2772000c05b005600d4000829d0462043a01ac02b00b6004c33d840f006a2a3c52981a714fa280c4f493fb0fea1b845cb8985131626346aa91e516e2212c4a88d3104be0e2477e8297152a16c44bb933f03a22b447838f0d11763f3a01aca5700b600ac01a80130fea262c4a88063041607bc0d7818f0dc207dc37087f513062d8c8e08ac313162544425840f0e2e19a43ad80370586075ca208bdb20ae466c1eb88651566211442f828f1172240443f877d1f523e8c6ae86bd092e3c842558c1f0495018e02d802b006a1fd420780130cf62c1c03189f3130a2e54409838904be2dc44c68d310cf6382c14b840f0cf609ca031c7f5130a2e544098b0704be260c5b1898d1a623bbc0c68b7113162544425806313a252cc4f586e1195a382c881850d231216142c687d100de0b9c45f8f7a806b103c4f881cd148e292c4eb86e10fe626144c58983131a2e544258b63158634c470591c126f6522c5ed80bf2336219442c8ab5112607d46aa91890152057a015c00d00b6004c33d8085151e294c0d38a7d140634a43fa8f41191628644c28983131a28bc5b88b9512b2456c5618d310452204c12f83891dfa0a5c54a865d03a213444bb88e712123c1c015856b03b20c3c8cd813107ea00d43c18222852f1c5c881850b0a1a18dc2c286090ace15a41374085852e0a844fb81a9010a1fd2150c05b052e0004066829d8fea2634698898316c6)))) (q (q (ReplayFast.packedGroup 6 0x158c37b85a11d424bd404c8fdf25162c4495183ce8133000433792f503be06c40cc8237251501f603e80050966026204dc0010dee199cabb8dbb06950266002807d0fea26144c18b71172a2d8c04c8d7900021bdc333957701ae132c69c877d08be0d3400380d50b0a294a04cc00500fa02563fa8985172a0126024941e810b000461a834717ed01263c88d79009101f6000800500fa0054583874703ba544203ec001000a1bdc03e848b0fea26144c1898f172a2d8c427880f14161d1c04a8667029e55dc6dd8085005e298c50f8a5d01fe2ed41c681d11c5608d204ac7f5130a2e5440787471416263c427848b000a43ec3c887c705463a3450f407d800200140fc87f5130a260c5ca8b631586282c4de807d090202141658a6314ba2aec83b907f0419021637b87910ef21d6c7c3823b174212ec3e2407d8fea260c5618b63130a2e545318a5714b23834273906320f63ec41f5905715a20bd203bc0010906021c2d48f8f0ff2086c88f82d480d700041a485630e2216bc61e801909ba1134932928b18b5001606680051d5501769968000800b001402e86e114b50176000805d01822762026c1f90001001652d800100ba0304002801514161fdc4c18ac3130a2e547d88a5d03d227640eb804c80bb01dc0024013aa223552002c00100ba069c00281f1035e004c07e8bfb040e52c409389a90dbe2eec0d08cef02c6073a02ecc23000a287a02bc0010eb619a41b8873d25ea1f9411081b92242502c3524005800200140d38183035e004c0608f75031d00160028a62809b1fcc4c5895104ce4e84598939c800b000450580130cf60304002804d00ae001c3fa898513062dc45ca8b631586056c0358fb1101e204c2c2850d011d015e00987f513062d8c01880d50efa17cc0008057090a11f407b92f50d3e2cd42ca951a80af00045f5821b00ae2c942cf928b0c923f4202bc00117d61aa40e0928a809b1fd44c18b6307d60efa002ca0b009a1fd44c18b6315862aec0028a5a809b282c3f98983009a18d4042404d800200c43f9898316c6004c5058abb0efa296c3bf804d14ba19a43ad83710e7a1cfc97a82250fca088410e9121046e0172026c00114b600c400980c114161c0c0fc804d0cd21d6c35280571a8e06e4110807c811f0e5442c8589220501f600086690eb6055c7c38dbb0d4a11dc0c28195037201f4077943c80df01bc51d86eb13c101ae525845725a90176a068301090d01363f9898316c60fb45618985172a02647d8906323822acc44588af04ce32c4026405980860c42026c9831586261446d8b9528923cb416583eb1dca0db4129822a80270334531804d00261fd44c28b952861004e02680131422289ca5b838d0fea2ee471c8983131e42ec0808b63109e0a0420b4013809a1b643f9898316c619544c589512a8a26144a08b9502e6263c4278a0b02de004c50f8a57071a0f6c71580f8809b033452c8a6314b6017452d804d081e1b643f9898300d618d402c406b8db21fcc4c18b63131625444c289410caa2e540b9806b0026295a026ca5b009a01760b78a0a809b296c02686350db21fcc4c18059810a282a026c001043a103c02e8343009a296c3fa898316c62aec4c28b9509ce262c4a8821d00621b643bf8059002629da042c3eb05962d8c5618e6120ae2ed4626407f800254441a1821480f7010c40984531d4901ae02187f3131a34c44c18b63131625444c28b9516e228445048a0d141e551440791c123ca35ec1d3818d10c901760358a63258603ec4c2898315862d8c4c5895100ba29fc65889de80bb2e54273807b14ea10240be8fb120c60b2c02e407b972a139c0098cb113b901ae00092c301f626144a0898d1a6222144c18b63131625445088a1913a22834507913903b6075c7b7817d1c0e47044a58ad510ca1df407f89131c2a47941b883890742042408592f5140a4e2c4da81d50a4d016638b87f3130a260c5618b6311b62e5402c8a7f14e60fb48e0906305963b9476d83eb15660764129888b115e19e202cc0010fe6260c5618b63130a2e5427391e507120e5c1bd87e50582016453a840902fa418c02ec61101c501663f98985172a139c4c18ac316c6262c4a8907d091101365028a111432283450786550db21fcc4c2898b13062eec4a08b9512a22d8c0b984b91c0e2b5407f91e5283e0e2470a806b00020d0c1bd804d0fba39d408b82251f790136000834306f60af43f2862f25ea07ac1168fbd0f12084a021c2df000100ce1d68e12805314ac019401f84720d32000c14b0001005e7d8816080272e547d8906309110006006800100fd00465f58e21005d000600680cd002e00042598017000227cc00a80bb0022004c00f8a5b000e00a403d89d8805329344e3805913c5007e52d80bb000e007c014806f009a1fda014c1710ac616bc7788c0b223e188c56d924b28e1007e00a8a5c8027004400b800113e6005405d80130e0a0b6c0428be900ba00a400f8e7d0085017615e8135069e3f5c9254011802e00044f980150176004c0cb805d14ba023c52d806f0fee263444289831586262c4a88985146626f44ec829b058623740eb8c4309b2004477a92ff0ae22ec40ce8af6811f005c00980010b4a3f8c60585ef1f162eac0b8924b0872047c01793890402190441a405d802e004c0cb800113e60174042801f14b5) (q (ReplayFast.packedGroup 6 0xfeca4d4023948a1fd44c28b95004602f40e340238d8e419c00bc001000a0eac06c8abd10e6298c1eb822126ca18241374005800a008c1568005004653b400080690616001418c81bf03f6008c00b80bb0e0a300409d8b2915421d1c5a2845f071201ac40a899b123e3e6a035c02327560012034c023000a53b400b801500d20014011813b2a220014011813b101e04d44cd406980020014011813b002e02ec00a806b2a2211fc4078995000e3834064406794961b64524402380ce0004034802300fa0302011c001000a01a4a0d80170176022c069808f002a0af4a88941f1a06266c36b86d9123e04dc75280230f320184102851b02fd01a6000807901a6005c05d801500d2030406a8183032207340d781a10596036a06ac1c72875034e000800501a60ac406040d3802e040400b8005063200549b380d3026e022ca0d86d92a22000415e899719aa03541c4819b0fc61f7425b82131b3a520a06ac001132e460466a40d3819a000400b80152a2201e40e38d0281530cac4eb407d8cce01f204ec32701f901c600086f91a32027470a80a8802f0014057801700cf4acc00240178002005c00283190df20af406980d51262022c038801d00ce1f343e78521028101c60878071010a30d41c4877d02e1035600082bd0df211a48ff8b3281a705a400b810f02da033415e80050632035407480d32a2204a40b5877d1636531c1eb8d5f0712204c4cd899517762d8c3f88abb01f105ae0b58017057a1be428d412982522a1a0b5c017021e05b4002831901aa03a4069815f0df205ac102819482d7000459982bd0f92159401e8ce3049221bc0b590a7005d034e00082bd0df2038c7288e151666020c0b5912d0866034c0bd889481ab000400b810f02da033415e86f9010203740b787c90efa298c06a941e82e3204406acc0f01a905be00080870a3205fc2b2816b19c610ca0b6c00103f205a6002832d1379059e736800082c30cac0c74129952a290c0948afa82bf0adc000415b88f634e20a6c1b51309052e001814580b2291a00bc017015e001209dc32703e104d65dd8327075103d639e873f0242089411780f5266d022e19681ce802f033400080050116005c09a8e85014607e40d6806f026104d600080170116001418c8e851e3605c403f94ad08760e2459983d7041d01fe15d834c802f000400280c100fe04d4498813728361b6450587f1130a262c4c18b9512a22d8c00b4135800201fc060808b014607e40d681c70263419c522407f8002030415e808b000a0c6409a893100fe04ec2b18711026204dc65f941a82830004599920117ee338c14f923e8277000404580c1026a01fc00282bd0632071c00e87f100ce26144a08b9510220e245fb84b702d2338c2068bd1053e084c1be819b26ce1a3c52c41358002022c002831908d2093c5994131930a260c5ca8b6310220e243e691730869023e19689ba8117000404581350cf6001474281f900de1fc44c28b95026226346988f1b0146103c505898316c6418c7d88a5b07da47047bd8685011d04d60028f1b026a3a12045c0010182022c5318135800207e40e387f1026a295a045c00501160cb44da413593062d8c52d91c1131a34c44c288db172a103c0518a0b1f620fb48318f7b0d0a3d841658980811f26144c18b63172a3ec4831808e82630cac4ee408f901e023c409408b811624c44c2898b130625445b1813102670cb44e04131865a418c5ca8fb1138a270c8e08576823f1c0c6e540bf8ab21e543e4409180020d0c396407d80021bcc1084005800a033201bc5690c1a1fd438c8036807700043a3814f182d00163fa8985172a203c0028091023e01f401d8747017d01f65838001012201f400286ed018600ec3338747029e04be1a681279f6a0cea068c0010de62dcc0df842908fa0224068411f960e000400280911fb21bb4061807d00761d1c0a7928b0675034697a80d0821328c437589d6820f27a43758a4280771fd44c28b95101e000403e803b000a02443768fdb020e1fd44c18ac316c6042452e8a630ea21d3c6448a0b07d63b6c55d8e61072e2ed43c3813315a500ee000800500fa02447ec8b330dda030c017808905aa041c3fa898513062e545b18d790075041e000810f0dda199c3f58106823b0f5c9ff411780861fcc4c28b7123ca114c2c6410f80021bb4333814f042206fc8278b4517d5041e0ac81e5007207f41fe8aa4813f1d1c6aa403b80023f6459986ed018600bc04482d5033e0c5c97a946300021bb418b92f50ff2030c7ec802f0112044ca1e809f007600e4083877d01aa298a085cfd90dda030c13c41098dda030c3c887791e463e1c0e990ef1df61802034c4b300d104060008081004503f650d86e5144902466408091283d03e650386e5141d03de4c68d3113062d8c1df83e914ae0a2c03186b71dde31e2048c71702a602445ac40ef94a6018c523409195862d8c00286ad0122282a071c79117450376000879101022e8a048c2cb0121035e000822103623a02068d01b1c7102fe69c845f017d030e00086672aed02fe00387f5130a2dc45ca8585270d02a600085630b5e058c1a4801924ca137428f8192813b00042b186f70b5e0d2400c8c3d245a069424d809d1ee2034203ec07d1d55029e00080870ac61bdc2d08ea125ea2c44945409d96364bdc01f40998002) (ReplayFast.packedGroup 6 0x1dbcab28319160d017600c80a300ba01c404e8131014f000433386ed2aee4a2a04ec001003201c433386ed2aee007c00282d30042008c09387470ede559418c8d5480e3000402e801f000a0b4c00c8021004653b43f9898b12a201c401880950137543c52e409580020b4c334808d150211ba038c02329da1fcc4c18ac316c6262c4a88071143a275c5188a4b008a2e7ca4581d725922bac3e982cf09c101c6051906680bb000400f800505a60064010802300ba199c3769577025e00043ad8beb076a03c404182d52001015e02b800080bb000400c8023000a1fc44c180310256015e04582211a9d01161f08a1c804300041a481bf03f6017200fc0010032008c051800502c601dc01085af0ac6007c038804513d2294c54786e120cd011600080050046006401085af0ac601c400f807702c619ec022805680e3000438181630cce030c0c48dbb226200bc04182d5001e01c43c892f080e300043338dbb22621c0c061807f25e1011601194ed014637840338071008a1fd203fc0010eb619a482a81570eed01160218569000a0d844c2898317762dc45ca88df16c6203c409917b173e097c022407187c23782033c9d70dc2292a02bc001003e00640b1802329da01dc025c0a3029a1fca022cbb515c2440c12b850d0a0e162c83c804506b5007e5318001000a0064010809b0062158c0b1802329da1c0c03b82d300961fd44c18b631bc20f84411877d00ae095400f8beb0cd619b43e4828901660afc148828d070d012e0008005003200842b18163004653b438182d30fe6260c4c78b63109e012c0118a1e80970f84411877d04aa2fac3e482a30166105c1c486288043000400c816300460014a76807701460084025810514a5012e000800500460064010816329da01dc05187f5130a260c5b18003085501264ee86e114e90086000816305a600843ad86690116036408f80f504423dc41c78e1a804300043818163003e19ac3368175051206dc97881c92261007e00087031b7655dc898802f01e2020c16a92f080330334010801900921c8c02580a302620004391802329da1fcc4c28b95000a007c8f240218002008c00c80490e4653b43f98985172a012c00280870b4a0004169928b283e0ecc9518b1104720084486821901be116c0c04049809600640248071004653b404a806680e300640118049009601c400080870096158c00282d30dee029c94592a30f9d01c600094ed000a0b4c07d8985172a4a2c2f985ef283e0ecc11c837f121a072c1c293950302002c14a4067a586028c09840498096006401194ed0fea26145ca804900cd01ae0728a5880cf0004a7687f5130a2e5400292c3288e007ea0f838901b2007c7ab404b94c60064025802329da100a025c023003253b401b80eb160d00dea7692c30d8e0096002808b011d0066066807f004a0064000800505a606ec01180a3006e032404e8104806f028c8338001000a0b4c0dd8a448033000400282d3004a06ec03f80a3003200dc8338a528033000438885630b5e006426e845f00e2001416981bb0046019c7cd8b71130a012a01bc001000a0b4c0dd80710046028c3f889851316260c5ca895116c6000c50e8a4914962e7c40b832702a90096000807f0692028c00282d3004a00dc5438a430dca511c8338389203e294a01bc02500fe008c03580a9013a10540648037160d02a6012807f00d6008c05180051a0650ec8338747020602a2035c0010692008c00282d3203e0e24a23809d1911009603f8a630002008c239806b14ae183401295110285009638b860d0346009450f407f819a02f403f807d018d03260768a48818f0014a1d80c1800232ec1a640bd804601fc53180b7816e50ec04e86c6816f0014045808f013a071c3fa8d230205022e00080d90115023e00087f113062d8c00280d905a608848c88f5708c62ecc1eb8bb70816208c09f81470efa023a054c1c70fe226144c18b63131625445ca8a1d149228c452380c71496205c83d8bd70d6e464c56a953901c101fe53180010e220d2400c926500460014169807f009a544405480b7245a09144868389015e38e2054d41f13362eec025caa300962892026c001000a03640458001000a03641698221009a3d5c2318bb3176e102c09f81470e72023e39d822d0e66059c1ae407f8fe226145ca941f0002001406c807f01170904439867722621d7c1bc407f8002001406c802306920b4c110919108c62ecc5db840b027a04fc0a3822d019d01ae000802308e62912026c001000a0e24898855f000a03643af82250f8a04fc3be86091615008e0008005077a03340008023068a0014ab282d307560c1408d8f7108f60934a7780a30ede013469c806f02620004011800507560b4c12683452aca0c1408d8f7108f61dbc69c802d06060bdc11080310fc901a65b88b9500f5008e011806902c200040028069077a008ca7783ab01460134391806b201a02a4833807e80d301a40664079800215a400283ab05a6054c07184cd0e8e26544074069800200141d58079014653bc1a2846900d201ac03ec11514b101ae3f88985177601aa011c0cd0002001401183bd29de0eac051804d0e461fdc4c28bbb00d64034098807e80d72e54207941f002e419c0a58a528047000400294ef068a0eac051807908d201a401180cc80d3000415e83ab171e))) (q (q (ReplayFast.packedGroup 6 0x298c009801f000a015401487790dda05a43c8823b1f0e01fc0a486008053004c3f9801f00aa00644c18b63000a016c50f80e7005a4a2c014405b81a21d1c09740558026007c002803181be024433387790dda1d6c3c8823b1f0e015439e86011c3e2aac20f40279026203c02d8f9a803f007c013803114c61fcc0398a5b14ba1fcc4c18b63024a26145ca917b1316254432e90cd09720f940434031804e006400f87f3130a2e545b88013000a037c018807700ad021e43281d11aa9020e00c800501be05441ef80ad08320e24030816a80e7260c5b1898b12a226145138a2927ee197465c84b907e601ca03bc813071226440b54027803e1fcc4c18b63004e011401387f313162544009800500d2296c6b2944e805b00b40648100808b294c02293de80d302f4382817302ca2fac0448104804f004c0028169004e2912014d1dd0d4d007e3f98013000a03e400f8a631316254404d401f805200142078013003e01963f98985172a2dc400283610ad2204c8338d551f362b8c021c50d008500a6009800501f21fcc014828714c5012e5dd805914c500860188021027e008a014ca450026001407c802780620252012c56915c5004e00980cc802f0d3406d80df01b2400c1a64013802e00a400c8005002a30740094017804a005ca888086804b012c38b8017004e00940a9404b800a00a4337879107aa005c00c804b01ce01dc00c80e7000a037c39e86990246071409d84f10201012e00b803300521c5c356801903da054c15693b3130a260c4a08b9514b203dc04c8a1f1466205c1f08fef2176094445087d3059a0b3c65a80e9019500ce002804b00c9005e3f88985172a507c0148033000a1c5c337879107aa005c013834c802f1c5c019840f00d2005a040c0eb034a268a019c033287500de00280d301020582019c00500520064337879101ba3a1404f83d502de1a644d181630112096a014c033002a00a2019c033005300a400c8e852a2200a410f40338e2e00cc01b8027804e291201bc01714c600a401b40698fe2009c5dd814514a500ce019806880ef1d7c095406581be0a0c06c810300ca04c2034c0290032039c12c800501be087c8f28747071205b4893890d00cb51fc0794033803200a40028e850146034c06f80311cba010470d803f043e1d1c34c87f9027605c407d816328fe00cc3a0853727190106069814307f20292014c0770082019400c808300270ab400940278ad200141b087f100d2511c6a5898507420e7c5b88b9511be3a94407850d004e210c487888f20f2110c0144083802a0102032c0050032037c06980b3027a51dc070404180825444054808680831c5c054807703da006404793b3130a2dc45ca80830ad2204c407825f000601a47528f9b22f60194286910300820b348264083803226ec50e8a531492020c525408f800a02a403b81ed0032037c06c80c101161fc44c28983131e25045b88b951586213c156808f14a62a1c54789cd145e29f440b8655280a45eca23815d10ba21841c4826511820e0411e83d7044d02a6a1d8077148a103c3f8898316c6029c034c7f1130a2e54034880e814f001400c80b301a6035c06c826f01d6182408e40a387ee08fc0aa40698ad200141b087f1288e352c4c2825f0a1a01a2043c019055a355203bcd032a22005403b4083867e05e203bc019010601dc156408383da01dc52d8a1f14c605e452c4077aa22001408d80b50296058c01880c48097001408d827480470a0c13f8105019200ba010c0df043a1f9200cc0cd000a037c05380210032005401180771a9235fc3ec808300de012a041c1751b762fac0818083029e044c07e404b8032001403b80a90046037c053802129da012c05d4077800a006401180df014e0084a7680bb01461fd44c281b5000a037c05380210032021c03b81591a3a3f648d6810480ef296c52b80190176001400a802301be029c01094ed0fea01dc52e865d00de2634698898b12a226145ca880f0b62204c3a889d9143e18cc057405380762c1a000c053000105de17d800082eb0d440004173862a00020b8c3bb000105be1bb800082db0dec000416b85260002062c0c5000105a65fd800082c717440004161840600020abc3fd000102d605a800082ab14d40004123824600020a7c2d500010536475800082973ffc0004147a0b600020a1c18b000105060ab8000827f2c94000413d971e000209dcfdf000104de5d38000826b3f6c00041319eae0002040c081000104be0a780008257175400041299502000208dccbb000104569788000821f1ca40004105a8560002079c0f30001010e02192be820744c40004101a266000207ed001000103ee4bd800081f32cac00040f597660002076cbf5000102260448000810f021c000408381060002075cabd000103a602181aa81cb0c2400040e1860a000206fc2d30001036e1d9800081ab0ed400040d387560002067c2ff000103260e08000818f06e400040bd837e0002059c343000102be99f8cc10f020e62054c0011a920b4c043928b25461ca458893bd10522ea2053c0cd0046006404ec01500e3544402ec0af160d007e0188056803303345318001003e001416980190042008c051805d0dae01bc0618071014e53b43fa8985036a0d32038c001003200141698021003e017403786670dae030c01181270e8e) (ReplayFast.packedGroup 6 0x3a1400283610fea26145b88b95148a008c2c2401d8032003c7428015001600443568b070fea1d1c4c280ef1a722dc47ce401b80121b5c008800b0186199c6dd802f002a0064007801b000a00ac07880b90101005e008800f00160014018802c802b0044007800b00121b5c00c800501be3f64010810301c200d40734011801e01ac004400f800a003c07c800b025e1d1c02e400f800a002c0078c1d0139003e0088071002a0044007815300320ab450f8a45137a36c4009801e802b00540088070802b004400486d7000a054c00b804d016d00460078a45004a005400e86c7065a004200ec00b001200140508079082900560598015003202cc06b80050016007499e815f01a6037c33780d901c609bc07581311c2a11043998e71099e11740b34025800a002c0078a4501a6103c00c80df010a0094013941f0d8e265449880970265009e2b48019000a037c1b08153004e04cc04b860d1236265449a8639198a3a9440982e5101d009e00586ad0fea018c52b4025800a002c059800f0222203c4ca8b63014e005600280d30032037c07680e128ee05da007c00f00490046004801913861b944dc400f8022003c00c82ad002a1b1a012c07d0011007e00c82ad143e013c53e4015801e006400582ad02a602642014011801e006401982ad0d8d003e01b800b80120014005800f035e1b8436f818f034201a400881cc801f00140078019003e005401280270002354c8d24027803e00240128019000a3a1400586d701be00840b58d530fe900960078009002a01bc002800b0dae006406f80d3027a0fec0aa802528ee03940a7810f00ea36dc15a84f51b7e145a012c019000a065c6e38046803f003c05d801f0ad2002c00280f900320ab406f803c8023003c05d85690016001407c8019055a02f406f80112292039200fc005001e00540058069003203e405e80090dae037c50e803b00222a8c072898528ee2e5407a93bd0f3e15644078747063a1f2415c85c2801f002c0048019000a003c0e781af034e1b840c780f902d207c4103823116ce33ba007c00f003e002c33d8009003200e412c806f1bc2009401680290fea32244c2898307422dc45ca8b63004d00a60148008805b002436b8019000a19a40a0875b1b76047c081802f01ce0532012c00f001200e400f806f00320964005803f000a0024033806f0016037c3fa898516e22e54409880f07121d1c012802d00121b5c00c800501be0184a3b858d02ee117c0a3403f800a002436b80df0cd205043ad80d90116015c6dd811f20aa0884892802f057e04840b38e410aa100f68d28c83130a01845ca8ce502d500ee00480b11495004600486d7000a036c06a80108073006400f800b02d202f400780090dae001406f91a5130a260c5b88b9516c60114409838901ca3cd40a340299e622a3a011c8130086203a007c00b003e003c004800501f2019c0378029081e0d843fa898516e22e54409880f04be1d1c01280231f36143403d4023800a034c06f8023005b053c072828901920452011c00501a6006406f9477004605dc07640258cd6047a011c0090dae001406f8061019e163422f81fe801f0024005800501f201bc06986d70cd2028c0a0808d0eb636ec094811f005e0534020800f007e03ac21380be803f007c00580090dae0064002806900de37840cb80490042008c1e58bcf13790086044813f17d604da00fc00b00120064002840f01f201bc0cb804900423a1402587f480271fd44c28b9516e200240028717002e000c7cd8813101e0094286868704be440a005c2770013033400f8009002600ec6814009819a002400c8005003e00f4156800b0176004c06f87f7130a262c4c6898f16e22e544a88885109e46440b5806128ee3a9407a8a4b1376287452693bd11ba04b4041852310b5002e01e8009000a004c034800b00320ab402a400b800a004c00f801901ce00b405d80df02d603cc04480c7001605dc1e68050801702ec06f837f070209140288039001501561c491e4807b005400f4009800a007c1fd8155027a034c009801901be00540049477029e03940878db700ea20d401e82b5249e145c323809317d6519a004c01f002a00141fd8155027a02ec0098019008e043409c8dc717d6002400581570532091409d810e808f034c06f8439249e0aec6ef807501ca022473f4035800a03e406981870032037c3768fd9018600bc044831f029e039435087f90b3e17cc02f401f803e0332015c019006a001200fc01f002602ac014c005003203e4742401f808e016402a80290fe6004c00f898316c626145ca8b710cf6016c096802714a635547cd87470665009e01580271499016e0328a1c808f016402d402b808e00aa02cc059081e01540328a4480b3298c009801f081e01543f98bbb00b21bb4061928b14ad015602a8a6280b7004c02d801e80ab015400f80130052016c00987f3131a22144c7884f13062d8c039863500ff287c52e8125003226f404183e1213101ce50f8a5d14ae1fcc4c18b63024a00640098985172a001435b81190b622acc0399191000101ce3768667017a04bc594874701fe0b5c408405b8032001406f86ed00d23f6406180e7020600bc04480e080ab007c02a840f005229742d887f3002626145ca800506c2291440787470ea234e422f811680ab007c08580128053)) (q (ReplayFast.packedGroup 3 0x640078e850022001406f87f5130a2dc45ca807700020024007810700323a1400a80110006001c00986350fea2634442898f109e260c5b1807e800f00640078e850016004400187f5130a2e5400080090dae030c3338d79024d000e00080150032003c742800b002200141b0840f0fea26145b88b95000e00ac2b480031d4a203c2c2881300da010a00ac015001e04240044007800a00440058031183a034c207801500121b5c00081350186007408a80f105122fac0ad81948003001c00b80110016199c6dd80050206005400780190001001e00486d70022002c06186671b7600bc07f840f003600540038019001e) (ReplayFast.packedGroup 0 0x680cd0022003c00580191d0a014c0018001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438535 : (runProg 6 (evenMask 217) (s2438535,get4 s2438535 0) p2438535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h27 h43 h44 h56 h58 h59 h61 h64 h91 h107 h110 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438535 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3098,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z4061,Z983,Z983⟩,Z1575,(R u110 Z2378 110)⟩,⟨⟨Z457,Z3432,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,Z2547⟩,⟨⟨(R u6 Z635 6),Z3651,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1312,(R Z1902 u69 69),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),Z2117,Z2818⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4093,Z1013,Z1013⟩,Z1614,Z2412⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3495,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,Z1158,(R (R Z1794 u67 67) u107 107),Z2586⟩,⟨⟨Z686,Z3712,Z686,Z686⟩,(R u27 Z1379 27),(R u110 (R u70 Z1951 70) 110),Z2712⟩,⟨⟨Z854,Z3879,Z854,Z854⟩,Z1497,Z2260,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z368,Z3321,Z368,Z368⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,(R u1 Z1644 1),(R u110 Z2463 110)⟩,⟨⟨Z564,Z3550,Z564,Z564⟩,Z1216,Z1829,Z2625⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z889,Z4024,Z889,Z889⟩,Z1520,Z2289,(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z421,Z3378,Z421,Z421⟩,⟨Z1079,(R (R Z4130 u43 43) u107 107),Z1079,Z1079⟩,Z1695,(R u57 Z2503 57)⟩,⟨⟨Z599,Z3598,Z599,Z599⟩,Z1275,Z1860,Z2656⟩,⟨⟨Z768,Z3810,Z768,Z768⟩,Z1428,(R u120 Z2051 120),(R u120 Z2783 120)⟩,⟨⟨Z931,Z4042,Z931,Z931⟩,(R u27 Z1541 27),(R u110 Z2358 110),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3102 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4079,Z992,Z992⟩,(R Z1583 u91 91),Z2382⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4153,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1742 u66 66),Z2557⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1320 u122 122),(R u6 Z1918 6),Z2688⟩,⟨⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,(R (R Z2141 u44 44) u58 58),Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3255,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4097,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,Z2424⟩,⟨⟨Z532,Z3512,Z532,Z532⟩,(R (R Z1186 u8 8) u56 56),Z1799,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1383 27),(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨Z863,Z3883,Z863,Z863⟩,Z1505,Z2264,Z2846⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z4116,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),(R u110 Z2472 110)⟩,⟨⟨Z569,Z3568,Z569,Z569⟩,(R u57 Z1226 57),Z1836,Z2640⟩,⟨⟨(R u71 Z730 71),Z3783,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R u71 Z2004 71),Z2758⟩,⟨⟨(R Z896 u66 66),Z4029,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1526,(R (R Z2299 u46 46) u61 61),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z431,Z3385,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4134,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1705,(R u121 Z2519 121)⟩,⟨⟨Z609,Z3608,Z609,Z609⟩,(R Z1291 u58 58),(R Z1875 u5 5),Z2663⟩,⟨⟨Z775,Z3817,Z775,Z775⟩,(R Z1451 u61 61),(R u57 Z2070 57),Z2787⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4047,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u27 Z1546 27),(R u110 Z2362 110),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3180 u58 58) u61 61) u64 64),Z161,Z161⟩,⟨Z997,Z4084,Z997,Z997⟩,Z1589,Z2390⟩,⟨⟨(R Z473 u66 66),Z3463,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1144 71),Z4159,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3684,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1345 27) u59 59),(R u70 Z1938 70),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,(R u110 Z2148 110),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3259 u125 125) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4102,Z1032,Z1032⟩,Z1630,(R Z2433 u107 107)⟩,⟨⟨(R Z552 u44 44),Z3521,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1194,Z1812,Z2601⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1387,(R u7 Z1977 7),Z2733⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,Z1511,Z2268,Z2858⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4121,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1675 65),(R Z2486 u128 128)⟩,⟨⟨Z575,Z3574,Z575,Z575⟩,(R u57 Z1235 57),Z1841,Z2644⟩,⟨⟨Z745,Z3789,Z745,Z745⟩,Z1419,Z2022,Z2762⟩,⟨⟨Z902,Z4034,Z902,Z902⟩,Z1531,(R u110 Z2306 110),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z440,Z3412,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4139,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1716 u2 2),(R u121 Z2528 121)⟩,⟨⟨Z616,Z3616,Z616,Z616⟩,(R Z1295 u58 58),Z1884,Z2676⟩,⟨⟨Z784,Z3825,Z784,Z784⟩,Z1456,(R u57 Z2083 57),(R u120 Z2792 120)⟩,⟨⟨Z973,Z4052,Z973,Z973⟩,(R u27 Z1552 27),(R u110 Z2367 110),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u110 Z3204 110),Z187,Z187⟩,⟨Z1001,Z4089,Z1001,Z1001⟩,(R Z1610 u64 64),(R Z2404 u43 43)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3481,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2577⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3703,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1375,(R u110 (R u70 Z1946 70) 110),Z2703⟩,⟨⟨Z840,Z3875,Z840,Z840⟩,Z1492,(R u110 Z2156 110),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4106,Z1039,Z1039⟩,(R Z1637 u128 128),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,(R u120 Z1202 120),(R Z1825 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3760,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R u71 Z1991 71),Z2742⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,Z1516,(R Z2272 u107 107),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3372,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1073 6),(R (R Z4125 u43 43) u107 107),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),(R u57 Z2496 57)⟩,⟨⟨Z579,Z3589,Z579,Z579⟩,(R u121 Z1260 121),Z1849,Z2649⟩,⟨⟨Z752,Z3803,Z752,Z752⟩,(R Z1423 u91 91),(R u120 Z2043 120),(R Z2777 u56 56)⟩,⟨⟨(R u27 Z913 27),(R (R Z4038 u43 43) u107 107),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1535 27),Z2317,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z450,Z3422,Z450,Z450⟩,⟨Z1110,Z4144,Z1110,Z1110⟩,Z1724,Z2537⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,Z1303,Z1892,(R u120 Z2680 120)⟩,⟨⟨(R Z791 u72 72),Z3837,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1466,(R u121 Z2100 121),Z2797⟩,⟨⟨Z978,Z4056,Z978,Z978⟩,Z1563,(R u110 Z2372 110),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3099 u122 122) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z4062,Z985,Z985⟩,Z1576,(R u110 Z2379 110)⟩,⟨⟨Z459,Z3433,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4150,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1733,Z2548⟩,⟨⟨(R u6 Z638 6),Z3653,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1317 u122 122),Z1905,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z808 1),Z3858,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),Z2126,Z2819⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1017,Z4094,Z1017,Z1017⟩,Z1615,Z2416⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,Z1163,(R (R Z1796 u67 67) u107 107),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3713,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1380 27),Z1958,Z2713⟩,⟨⟨Z856,Z3880,Z856,Z856⟩,Z1499,Z2261,Z2843⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2466⟩,⟨⟨Z565,Z3563,Z565,Z565⟩,(R u57 (R u27 Z1220 27) 57),Z1830,Z2632⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨(R Z892 u66 66),Z4025,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1522,Z2291,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R u70 Z1086 70),(R (R Z4131 u43 43) u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,Z1866,Z2657⟩,⟨⟨Z769,Z3811,Z769,Z769⟩,Z1430,(R u120 Z2054 120),Z2784⟩,⟨⟨Z937,Z4043,Z937,Z937⟩,Z1543,(R u110 Z2359 110),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3104 u122 122) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R (R Z4080 u43 43) u107 107),Z993,Z993⟩,(R Z1585 u91 91),Z2384⟩,⟨⟨(R Z468 u66 66),Z3443,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1130 7),Z4155,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1743 u66 66),Z2560⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1321 u122 122),(R u6 Z1921 6),Z2689⟩,⟨⟨(R u65 Z826 65),Z3862,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1482,(R (R Z2142 u46 46) u58 58),Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3256,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4099,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,(R Z2429 u107 107)⟩,⟨⟨Z538,Z3515,Z538,Z538⟩,(R (R Z1187 u8 8) u56 56),Z1803,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3737,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1384 27),(R u7 Z1973 7),(R Z2726 u61 61)⟩,⟨⟨(R Z866 u2 2),Z3884,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1508,Z2265,Z2847⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4117,Z1057,Z1057⟩,(R u1 Z1659 1),(R u110 Z2474 110)⟩,⟨⟨Z570,Z3569,Z570,Z570⟩,(R u57 (R u27 Z1229 27) 57),Z1837,Z2641⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,Z2005,Z2759⟩,⟨⟨(R Z897 u66 66),Z4030,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1528,(R (R Z2300 u46 46) u61 61),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨Z433,Z3386,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1707,(R u121 Z2522 121)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,(R Z1292 u58 58),Z1880,Z2667⟩,⟨⟨Z777,Z3818,Z777,Z777⟩,(R Z1453 u61 61),(R u57 Z2072 57),Z2788⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4049,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u27 Z1547 27),(R u110 Z2363 110),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4085,Z998,Z998⟩,Z1593,Z2392⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4160,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,(R Z2567 u58 58)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3689,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R u27 Z1346 27) u59 59),(R u110 (R u70 Z1940 70) 110),Z2693⟩,⟨⟨(R u65 Z834 65),Z3868,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,(R u110 Z2150 110),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3260 u125 125) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,(R (R Z4103 u43 43) u107 107),Z1034,Z1034⟩,Z1634,(R Z2434 u107 107)⟩,⟨⟨(R Z553 u44 44),Z3522,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u120 Z1196 120),(R Z1820 u44 44),Z2607⟩,⟨⟨(R u7 Z704 7),Z3757,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1388,(R u7 Z1978 7),Z2736⟩,⟨⟨Z875,Z4016,Z875,Z875⟩,Z1512,Z2269,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3351,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z4122,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2488⟩,⟨⟨Z576,Z3575,Z576,Z576⟩,(R u121 Z1249 121),Z1843,Z2645⟩,⟨⟨Z746,Z3791,Z746,Z746⟩,Z1420,(R (R Z2034 u8 8) u56 56),Z2770⟩,⟨⟨(R u27 Z903 27),Z4035,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1532,(R u110 Z2307 110),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3413,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1102 70),Z4140,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,(R u121 Z2529 121)⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,Z1297,Z1886,Z2677⟩,⟨⟨(R Z786 u72 72),Z3830,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,(R Z2086 u43 43),(R u120 Z2793 120)⟩,⟨⟨Z975,(R (R Z4053 u43 43) u107 107),Z975,Z975⟩,(R u27 Z1553 27),(R u110 Z2368 110),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4090,Z1002,Z1002⟩,(R Z1611 u64 64),(R Z2408 u43 43)⟩,⟨⟨Z501,Z3486,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,Z2579⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1376 27),(R u70 Z1947 70),Z2704⟩,⟨⟨Z845,Z3876,Z845,Z845⟩,Z1493,Z2158,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4107,Z1041,Z1041⟩,(R Z1638 u128 128),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,(R u120 Z1204 120),Z1826,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3762,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u71 Z1993 71),Z2745⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,Z1517,(R Z2273 u107 107),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3373,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),(R (R Z4126 u43 43) u107 107),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),(R u57 Z2497 57)⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,(R u121 Z1261 121),Z1850,Z2650⟩,⟨⟨Z755,Z3805,Z755,Z755⟩,(R Z1424 u91 91),(R u120 Z2045 120),(R u120 Z2780 120)⟩,⟨⟨(R u27 Z916 27),Z4039,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1538,(R Z2328 u125 125),(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z451,Z3424,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4145,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1725,Z2541⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1306,Z1895,Z2681⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,Z1468,(R u121 Z2107 121),Z2804⟩,⟨⟨Z979,Z4057,Z979,Z979⟩,Z1564,(R u110 Z2374 110),Z3086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3100 u122 122) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z988,Z4077,Z988,Z988⟩,(R Z1581 u91 91),(R u110 Z2380 110)⟩,⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,Z2551⟩,⟨⟨(R u6 Z641 6),Z3656,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1318 u122 122),(R u6 Z1909 6),(R u120 Z2686 120)⟩,⟨⟨Z814,Z3859,Z814,Z814⟩,(R Z1479 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2820⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z4095,Z1019,Z1019⟩,Z1616,Z2418⟩,⟨⟨Z528,Z3509,Z528,Z528⟩,Z1168,(R (R Z1797 u67 67) u107 107),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3715,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1381 27),(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨Z858,Z3881,Z858,Z858⟩,Z1500,Z2262,Z2844⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),(R (R Z4113 u43 43) u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),Z2468⟩,⟨⟨Z566,Z3564,Z566,Z566⟩,(R u57 Z1223 57),Z1832,Z2638⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R Z894 u66 66),Z4026,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1523,Z2294,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3603,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1281,Z1869,Z2661⟩,⟨⟨Z771,Z3813,Z771,Z771⟩,Z1434,(R Z2059 u72 72),Z2785⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4045,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1544,(R u110 Z2360 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z994,Z4082,Z994,Z994⟩,(R Z1586 u91 91),Z2385⟩,⟨⟨(R Z469 u66 66),Z3445,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1744 u66 66),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1333 27),(R u6 Z1924 6),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z828 65),Z3863,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1485,(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3257,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1028 u5 5),Z4100,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1624,(R Z2430 u107 107)⟩,⟨⟨(R Z550 u44 44),Z3517,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1191,Z1806,Z2594⟩,⟨⟨(R u7 Z700 7),Z3739,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1385 27),(R u7 Z1974 7),Z2729⟩,⟨⟨(R Z868 u2 2),Z3885,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1509,Z2266,Z2849⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3337,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z4118,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),(R u110 Z2476 110)⟩,⟨⟨Z572,Z3570,Z572,Z572⟩,(R u57 (R u27 Z1231 27) 57),Z1838,Z2642⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,Z1417,Z2011,Z2760⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,Z1529,(R (R Z2301 u46 46) u61 61),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨Z434,Z3388,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨Z612,Z3614,Z612,Z612⟩,(R Z1293 u58 58),Z1881,(R u120 Z2674 120)⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,(R Z1454 u61 61),(R u57 Z2074 57),(R u120 Z2790 120)⟩,⟨⟨Z951,Z4050,Z951,Z951⟩,Z1549,(R u110 Z2365 110),(R (R Z3050 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z999,Z4087,Z999,Z999⟩,Z1599,Z2396⟩,⟨⟨(R u27 Z477 27),Z3472,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),Z4161,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1752,Z2570⟩,⟨⟨(R u70 Z670 70),Z3691,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1347 27) u59 59),(R u70 Z1941 70),Z2697⟩,⟨⟨(R u65 Z835 65),Z3873,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,Z2152,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3261 u125 125) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,(R Z1635 u128 128),Z2435⟩,⟨⟨Z556,Z3524,Z556,Z556⟩,(R u120 Z1198 120),(R Z1823 u44 44),Z2610⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1389,Z1979,Z2738⟩,⟨⟨Z876,Z4018,Z876,Z876⟩,Z1513,(R Z2270 u107 107),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),(R (R Z4123 u43 43) u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨Z577,Z3577,Z577,Z577⟩,(R u121 Z1251 121),Z1846,Z2646⟩,⟨⟨Z749,Z3792,Z749,Z749⟩,Z1421,Z2038,Z2771⟩,⟨⟨Z905,Z4036,Z905,Z905⟩,Z1533,(R u110 Z2309 110),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3415,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1103 70),Z4141,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,(R u121 Z2531 121)⟩,⟨⟨Z619,Z3620,Z619,Z619⟩,Z1298,Z1889,(R u120 Z2678 120)⟩,⟨⟨(R Z787 u72 72),Z3833,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1459,(R u121 Z2096 121),(R u120 Z2794 120)⟩,⟨⟨Z976,Z4054,Z976,Z976⟩,Z1558,(R u110 Z2369 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3211,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4091,Z1003,Z1003⟩,(R Z1612 u64 64),Z2410⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3488,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u71 Z1155 71),Z1778,Z2580⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3708,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u27 Z1377 27),(R u110 (R u70 Z1949 70) 110),Z2706⟩,⟨⟨Z847,Z3877,Z847,Z847⟩,Z1494,(R u110 Z2161 110),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4108,Z1043,Z1043⟩,(R Z1639 u128 128),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z561,Z3547,Z561,Z561⟩,(R u120 Z1207 120),Z1827,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3763,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨Z884,(R (R Z4022 u43 43) u107 107),Z884,Z884⟩,Z1518,(R Z2274 u107 107),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3375,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),(R (R Z4127 u43 43) u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1687,(R u57 Z2499 57)⟩,⟨⟨Z590,Z3593,Z590,Z590⟩,(R Z1263 u91 91),Z1851,Z2651⟩,⟨⟨Z758,Z3806,Z758,Z758⟩,(R Z1425 u91 91),Z2048,(R u120 Z2781 120)⟩,⟨⟨Z925,Z4040,Z925,Z925⟩,(R u27 Z1539 27),(R u110 Z2356 110),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z453,Z3425,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4146,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1727,Z2544⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1307,(R Z1900 u69 69),Z2682⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R u121 Z2109 121),Z2806⟩,⟨⟨Z981,Z4058,Z981,Z981⟩,Z1569,(R u110 Z2376 110),Z3087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3101 u122 122) u128 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z990,Z4078,Z990,Z990⟩,(R Z1582 u91 91),(R u110 Z2381 110)⟩,⟨⟨Z463,Z3439,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1741 u66 66),Z2553⟩,⟨⟨(R u6 Z644 6),Z3658,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1319 u122 122),(R u6 Z1915 6),Z2687⟩,⟨⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1480 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2821⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3237 u59 59) u61 61),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1022,Z4096,Z1022,Z1022⟩,Z1618,Z2422⟩,⟨⟨Z529,Z3510,Z529,Z529⟩,Z1174,(R (R Z1798 u67 67) u107 107),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1382 27),(R u7 Z1967 7),(R Z2722 u61 61)⟩,⟨⟨Z860,Z3882,Z860,Z860⟩,Z1502,Z2263,Z2845⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3331,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4115,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2470⟩,⟨⟨Z567,Z3566,Z567,Z567⟩,(R u57 Z1225 57),Z1834,Z2639⟩,⟨⟨(R u71 Z729 71),Z3782,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,(R u71 Z2003 71),Z2753⟩,⟨⟨(R Z895 u66 66),Z4027,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1525,(R (R Z2297 u46 46) u61 61),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨Z428,Z3384,Z428,Z428⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1704,(R u121 Z2516 121)⟩,⟨⟨Z607,Z3606,Z607,Z607⟩,Z1286,(R Z1874 u5 5),Z2662⟩,⟨⟨Z772,Z3816,Z772,Z772⟩,(R Z1450 u61 61),Z2064,Z2786⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4046,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u27 Z1545 27),(R u110 Z2361 110),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z995,Z4083,Z995,Z995⟩,Z1587,Z2386⟩,⟨⟨(R Z472 u66 66),Z3446,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1745 u66 66),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1344 27) u59 59),(R u70 Z1935 70),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2145,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3258 u125 125) u128 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1031,Z4101,Z1031,Z1031⟩,Z1625,(R Z2431 u107 107)⟩,⟨⟨(R Z551 u44 44),Z3519,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u120 Z1193 120),Z1811,Z2595⟩,⟨⟨(R u7 Z701 7),Z3754,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1386,(R u7 Z1976 7),Z2730⟩,⟨⟨Z872,Z3886,Z872,Z872⟩,Z1510,Z2267,Z2850⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4120,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2479⟩,⟨⟨Z574,Z3572,Z574,Z574⟩,(R u57 (R u27 Z1232 27) 57),Z1839,Z2643⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,Z1418,Z2016,Z2761⟩,⟨⟨(R u27 Z900 27),Z4032,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1530,(R u110 Z2304 110),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨Z437,Z3390,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1715 u2 2),(R u121 Z2525 121)⟩,⟨⟨Z613,Z3615,Z613,Z613⟩,(R Z1294 u58 58),Z1883,Z2675⟩,⟨⟨Z781,Z3824,Z781,Z781⟩,Z1455,(R u57 Z2081 57),(R u120 Z2791 120)⟩,⟨⟨Z952,Z4051,Z952,Z952⟩,Z1550,(R u110 Z2366 110),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4088,Z1000,Z1000⟩,(R Z1609 u64 64),Z2398⟩,⟨⟨(R u27 Z480 27),Z3479,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1768 u3 3) u43 43),Z2574⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1348 27) u59 59),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u65 Z837 65),Z3874,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,(R u110 Z2154 110),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3263 u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1037,Z4105,Z1037,Z1037⟩,(R Z1636 u128 128),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z557,Z3531,Z557,Z557⟩,Z1200,(R Z1824 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z709,Z3759,Z709,Z709⟩,Z1390,(R u71 Z1988 71),Z2739⟩,⟨⟨Z878,Z4019,Z878,Z878⟩,Z1514,(R Z2271 u107 107),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3353,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),(R (R Z4124 u43 43) u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1681 65),(R u57 Z2493 57)⟩,⟨⟨Z578,Z3579,Z578,Z578⟩,(R u121 Z1252 121),Z1848,Z2647⟩,⟨⟨Z751,Z3801,Z751,Z751⟩,(R Z1422 u91 91),(R u120 Z2040 120),(R Z2776 u56 56)⟩,⟨⟨(R u27 Z907 27),Z4037,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1534,(R u110 Z2311 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3417,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1105,Z4142,Z1105,Z1105⟩,Z1722,(R u121 Z2532 121)⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,Z1301,Z1890,(R u120 Z2679 120)⟩,⟨⟨(R Z789 u72 72),Z3835,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1465,(R u121 Z2098 121),Z2796⟩,⟨⟨Z977,Z4055,Z977,Z977⟩,Z1562,(R u110 Z2371 110),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3231,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1004,(R (R Z4092 u43 43) u107 107),Z1004,Z1004⟩,(R Z1613 u64 64),Z2411⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3491,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u71 Z1156 71),Z1784,Z2583⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3710,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u27 Z1378 27),(R u70 Z1950 70),Z2710⟩,⟨⟨Z849,Z3878,Z849,Z849⟩,Z1496,(R Z2167 u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3320,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1640,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z563,Z3548,Z563,Z563⟩,(R Z1210 u72 72),Z1828,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,Z1519,Z2276,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z417,Z3376,Z417,Z417⟩,⟨(R u6 Z1077 6),(R (R Z4129 u43 43) u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨Z596,Z3596,Z596,Z596⟩,Z1269,Z1852,Z2655⟩,⟨⟨(R Z760 u8 8),Z3808,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1426 u91 91),(R u120 Z2049 120),(R u120 Z2782 120)⟩,⟨⟨Z928,Z4041,Z928,Z928⟩,(R u27 Z1540 27),(R u110 Z2357 110),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z454,Z3427,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,Z2545⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,Z1309,(R Z1901 u69 69),Z2683⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R Z2112 u107 107),Z2817⟩,⟨⟨Z982,Z4060,Z982,Z982⟩,Z1570,(R u110 Z2377 110),Z3088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438535 ok2438535)
