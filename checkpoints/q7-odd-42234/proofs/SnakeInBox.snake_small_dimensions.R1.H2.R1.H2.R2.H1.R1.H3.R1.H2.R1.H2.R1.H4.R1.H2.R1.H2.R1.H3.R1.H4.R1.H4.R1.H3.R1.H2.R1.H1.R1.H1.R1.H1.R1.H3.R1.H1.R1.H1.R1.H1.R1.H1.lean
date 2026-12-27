import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 4228358193) (lf 68725718605909)) (node (node (lf 954848893111279762) (lf 3375385) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719399) (lf 1785946) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 13758980293) (lf 131407411765419)) (node (node (lf 10699552938607316860963) (lf 3482023) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 12685107355) (lf 121510330671253) (lf 69826438291503))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 1490998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 1135028616763703452)) (node (node (lf 118208171548823) (lf 3178789) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 6375989319) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 3219847) (lf 95119098552483) (lf 95119098552483)) (lf 4094074925) (lf 12617996332616565440534) (lf 140203773485263))) (node (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 136351925076026) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 101715094462613) (lf 3260715) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429847708) (lf 119311307448473) (lf 1657386792527724592))) (node (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 6913024035)) (node (node (lf 32437539397651) (lf 3522871) (lf 32437539397651) (lf 32437539397651)) (lf 33538661720085) (lf 129207314800843) (lf 9150666052578913616040)) (node (node (lf 8191210140627843104918) (lf 3506535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424628740248) (lf 6107586627) (lf 1957999)) (node (node (lf 127005875298467) (lf 102265856147496) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 12765570287955625001034) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 139104060407996) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 125356405981236) (lf 101716168335497) (lf 101716168335497)) (lf 1441185969645944864) (lf 68725718556749)) (node (node (lf 30238247673875) (lf 3522841) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (lf 1035945575865442498) (lf 129757741613220)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (lf 1396149973103861782) (lf 14832771277) (lf 129758144315562)) (node (node (lf 11476983971) (lf 3473779) (lf 11476983971) (lf 11476983971)) (lf 12550758555) (lf 118761551593620) (lf 132507192090855))) (node (node (node (lf 1679533) (lf 17114800369) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3162407) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651750) (lf 128658296356966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 127558852591782)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 14027448523) (lf 68727060930605)) (node (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 8389107741) (lf 122060287959238) (lf 9372026984762366017742))) (node (node (node (lf 10109185061857406386195) (lf 3350935) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1053937981860438178) (lf 117661166649416) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 140202699579551)) (node (node (lf 119309428007063) (lf 3309873) (lf 119309428007063) (lf 119309428007063)) (lf 131953275011240) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 56628540137507) (lf 117657945423896) (lf 56628540137507) (lf 56628540137507)) (lf 4228341807) (lf 977398781112287384) (lf 16175194321))) (node (node (node (lf 10182836931263069331474) (lf 3244303) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11611234469) (lf 136353669906516) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3522875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136010772) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 1297054836638056472) (lf 3441003) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 34638710399019) (lf 51132995625029) (lf 62129856929839)) (node (node (lf 1035927981128999074) (lf 119858042454056) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 105015911309487) (lf 12765570287405265141786) (lf 16712016089)))) (node (node (node (node (lf 40134926082057) (lf 210015244632126) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 136351522422836) (lf 101716168319113) (lf 101716168319113)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 1884262) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154308) (lf 61029808365607)) (node (node (lf 6241361947) (lf 3342667) (lf 6241361947) (lf 6241361947)) (lf 12416639143) (lf 15906611405) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 4094124077) (lf 52232641470535) (lf 140203907735783))) (node (node (node (lf 148439304618014) (lf 17047716088) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 963870386419851410) (lf 3375401) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3288703017) (lf 139653412798566) (lf 3288703017) (lf 3288703017)) (lf 128107668906181) (lf 136904835916005)) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (lf 8120639543) (lf 13893198023) (lf 110016824881924623630434348)) (node (node (lf 125906229502117) (lf 3383707) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021045) (lf 122060220711062) (lf 9372026984762097385646))) (node (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 954875284611965122) (lf 1144036915530023070)) (node (node (lf 119307817394313) (lf 3473717) (lf 119307817394313) (lf 119307817394313)) (lf 1482899) (lf 12175328513094859710530) (lf 136905372803241)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 131955422757064) (lf 139104127590605)) (node (node (lf 10847144912193109418018) (lf 126454038577176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 4228309023) (lf 1794139) (lf 16175177905))) (node (node (node (lf 117108257235091) (lf 3391763) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 1753174) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 1603340847750594628)) (node (node (lf 120407194837147) (lf 3408193) (lf 120407194837147) (lf 120407194837147)) (lf 12416622741) (lf 5436448837) (lf 13355938164705535475786)) (node (node (lf 10805805208) (lf 3342701) (lf 10805805208) (lf 10805805208)) (lf 1414164371881812010) (lf 1531274456545771588) (lf 69826572574799)) (node (node (lf 22542605918217) (lf 128654135607336) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866527) (lf 122610245001371) (lf 136904768684216)))) (node (node (node (node (lf 13423018121) (lf 1720444884026638398) (lf 13423018121) (lf 13423018121)) (node (lf 128105521225897) (lf 109963377180726) (lf 128105521225897) (lf 128105521225897)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 10256632915856673923090) (lf 3244321) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12819243183) (lf 2064508) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 1612345298024710182)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (lf 12819292327) (lf 6376005711) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3473785) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 1540282755446358086) (lf 140203907735727))) (node (node (node (lf 13825851550) (lf 3162371) (lf 13825851550) (lf 13825851550)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 11953868503918762827842) (lf 12913288357382577569822)) (node (node (lf 10330428896601853558792) (lf 3522857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11216124826914795126824) (lf 139653681234026) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (lf 3825639465) (lf 16040714439) (lf 132507057873101)) (node (node (lf 1026919682631049378) (lf 3506559) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100905971869) (lf 136903762043081) (lf 1657386792662171728))) (node (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 139651399532616) (lf 3288703013) (lf 3288703013)) (lf 1026937276964864197) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3408183) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1532067) (lf 129206375243971) (lf 9150666052579048063144)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 5704933395) (lf 8855504637150434525356)) (node (node (lf 127005338443943) (lf 138548666662936) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 51133398278171) (lf 811091))) (node (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 1603340847750348836)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 7315497029) (lf 13355938164155175485482)) (node (node (lf 6644080675) (lf 3375473) (lf 6644080675) (lf 6644080675)) (lf 1414164371814563866) (lf 1531274456545656852) (lf 61030076833839)) (node (node (lf 10920724715757726105608) (lf 139649252048936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1144019321196298414) (lf 120960977551514) (lf 208915598770236))))) (node (node (node (node (node (lf 548883) (lf 16980484317) (lf 548883) (lf 548883)) (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 4228259873) (lf 51133398294557)) (node (node (lf 954862087250813074) (lf 3408153) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 963883583378350274) (lf 129757943210180)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 14832738507) (lf 130857723322570)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 12819325099) (lf 120960776315076) (lf 110620845065368920025317422))) (node (node (node (lf 147339658756124) (lf 140203706269886) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 1135028616763637916)) (node (node (lf 118209782161559) (lf 3195173) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 7449731143) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 3375485) (lf 99517145063587) (lf 99517145063587)) (lf 4094074909) (lf 122610110881991) (lf 140203773485231))) (node (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 119307280507029) (lf 3309867) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318457409704) (lf 139654620758136) (lf 97318457409704) (lf 97318457409704)) (lf 8560262142083443753096) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3211615) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 1513254010252525640) (lf 139104127639757)) (node (node (lf 56628003282983) (lf 102264782405656) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022027194524) (lf 136903762026649) (lf 16175194349))) (node (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 126458065109076) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3359035) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674337476644) (lf 129207314768067) (lf 1925227)) (node (node (lf 1318945) (lf 3539303) (lf 1318945) (lf 1318945)) (lf 1116994424628641944) (lf 6107586579) (lf 62129856929895)) (node (node (lf 127005875364007) (lf 109962437656616) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 12765570287955625000986) (lf 25233924152)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 126455917625396) (lf 128105521160359) (lf 128105521160359)) (lf 1441185969377509408) (lf 68725718556701)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 138553095848026) (lf 7449468971) (lf 7449468971)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (lf 1396146674501730326) (lf 15906513101) (lf 130857655943338)) (node (node (lf 1368227) (lf 3506547) (lf 1368227) (lf 1368227)) (lf 855787295844155546) (lf 120960574849172) (lf 140203907735787))) (node (node (node (lf 13691617436) (lf 16980582641) (lf 13691617436) (lf 13691617436)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 819742003801809042) (lf 3211559) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 3539285) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 14027448519) (lf 68726792429645)) (node (node (lf 99517413531813) (lf 3473789) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 122060287959190) (lf 9372026984762366017710))) (node (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 1638472) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840344261) (lf 1144036915530088654)) (node (node (lf 101715094446217) (lf 3375413) (lf 101715094446217) (lf 101715094446217)) (lf 1499317) (lf 58829979639883) (lf 136904835899561)) (node (node (lf 86441664369572614550798358) (lf 3342691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279021593) (lf 114912791199944) (lf 132507057823917)) (node (node (lf 56628540203047) (lf 119856968712216) (lf 56628540203047) (lf 56628540203047)) (lf 4228341791) (lf 1117012018962530456) (lf 16175194289))) (node (node (node (lf 10182981046451145187346) (lf 3260687) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (lf 12027664488512367419458) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608667668) (lf 1679437) (lf 61030076801099)) (node (node (lf 88521357631641) (lf 3457387) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399003) (lf 51132995624981) (lf 69826572574823)) (node (node (lf 1035927981531652258) (lf 1376296) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015911309471) (lf 122610379350219) (lf 16712016057)))) (node (node (node (node (lf 145138219417609) (lf 210015244501054) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 30238650327059) (lf 3522847) (lf 30238650327059) (lf 30238650327059)) (node (lf 91277957943850287122169894) (lf 1917034) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477220814650114056) (lf 56631493189671)) (node (node (lf 2214830101) (lf 3391821) (lf 2214830101) (lf 2214830101)) (lf 12416639127) (lf 8707854109071898132676) (lf 62129722712141)) (node (node (lf 55528894275619) (lf 3408249) (lf 55528894275619) (lf 55528894275619)) (lf 4094124061) (lf 52232641470487) (lf 132507192058063))) (node (node (node (lf 1433759) (lf 17047716080) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 116560715481146) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 131957099724906) (lf 62125695672361) (lf 62125695672361)) (lf 119310502109321) (lf 128108608659657)) (node (node (lf 8117414157133615939732) (lf 3473751) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 14966972619) (lf 110016824868412175078228012)) (node (node (lf 810742502202319010) (lf 3408255) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100906021037) (lf 119311441764553) (lf 1974385))) (node (node (node (lf 1237139) (lf 3547567) (lf 1237139) (lf 1237139)) (node (lf 3020251173) (lf 131954818023496) (lf 3020251173) (lf 3020251173)) (lf 1026932878649893058) (lf 1144036915261587614)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1532087) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (lf 136901614297241) (lf 5839167571) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 128653061865496) (lf 96218610196643) (lf 96218610196643)) (lf 8523341879) (lf 52233044189259) (lf 16175145169))) (node (node (node (lf 117108525670547) (lf 3522835) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 1603340847750594596)) (node (node (lf 102814874558611) (lf 3440961) (lf 102814874558611) (lf 102814874558611)) (lf 12685058213) (lf 6241787981) (lf 13355938164705535475754)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 1414164371881811994) (lf 1531274456545771540) (lf 69826572574767)) (node (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833775) (lf 122060556427466) (lf 2072701)))) (node (node (node (node (lf 13423149193) (lf 17114718431) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289417) (lf 116560447045686) (lf 128104984289417) (lf 128104984289417)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 10256777031044749778962) (lf 3277089) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040468655) (lf 2080894) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 1612349146650951718)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (lf 12819292311) (lf 7449747535) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3506553) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 1540282755446358038) (lf 140203773485287))) (node (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 126456320278586) (lf 129204361732267) (lf 129204361732267)) (lf 11953940561512800755778) (lf 12913288357382309134366)) (node (node (lf 10330428900450345598984) (lf 3162411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 136355548954736) (lf 97318524526761) (lf 97318524526761)) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (lf 3825639449) (lf 16040845519) (lf 132507057873069)) (node (node (lf 1368103) (lf 3539327) (lf 1368103) (lf 1368103)) (lf 851282596235411612) (lf 119311441666201) (lf 1657386792662171696))) (node (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 117661971955796) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3424567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1532051) (lf 129207314784459) (lf 8855486620552901755048)) (node (node (lf 12819095703) (lf 3408231) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 6107619411) (lf 9298240007368015970476)) (node (node (lf 127005875314855) (lf 139648178307096) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 52232909905995) (lf 24831082578))) (node (node (node (lf 117110136316053) (lf 3211543) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 130307766132933)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 7315628109) (lf 131407546245323)) (node (node (lf 2886000675) (lf 3408241) (lf 2886000675) (lf 2886000675)) (lf 12819341499) (lf 121510599237829) (lf 69826438324303)) (node (node (lf 10920724719606218145800) (lf 100067638165556) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1144019321196298398) (lf 122060489179290) (lf 208915598639164))))) (node (node (node (node (node (lf 141841429446674) (lf 16980484285) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402149) (lf 119858847760436) (lf 128104447402149) (lf 128104447402149)) (lf 1441185969646010416) (lf 68725718605901)) (node (node (lf 954862087519248530) (lf 3424537) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 1035941177416278210) (lf 129757943210148)) (node (node (lf 981886983818403986) (lf 3408201) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437260579666835849238) (lf 15906480331) (lf 130857723322538)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 12819325083) (lf 990910679573102740) (lf 110621361578709332567638062))) (node (node (node (lf 1417373) (lf 17114833145) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 1135028616360984732)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 130857454854342)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (lf 3825655861) (lf 7449862223) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 3391869) (lf 125905424130211) (lf 125905424130211)) (lf 8389107765) (lf 122610110881943) (lf 140203773452495))) (node (node (node (lf 5570224147) (lf 3293443) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 101715094462601) (lf 3457325) (lf 101715094462601) (lf 101715094462601)) (node (lf 131953275027628) (lf 139654889193596) (lf 131953275027628) (lf 131953275027628)) (lf 1663051) (lf 132506789388489)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 1513271052884099148) (lf 139104127639725)) (node (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 136903761928345) (lf 132507192107217))) (node (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 128657088397396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687899719) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3391803) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674337476628) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 2214846489) (lf 3359083) (lf 2214846489) (lf 2214846489)) (lf 1116994424494424216) (lf 102157552558725185994768402) (lf 69826572574827)) (node (node (lf 819750800968704162) (lf 116559507521576) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823216672799) (lf 12765570287955624935450) (lf 25233924152)))) (node (node (node (node (lf 13020446866) (lf 69826438225983) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402121) (lf 128654940913716) (lf 128104447402121) (lf 128104447402121)) (lf 1441184869865881632) (lf 12839352759550854397980)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 1892455)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835849238) (lf 14832738501) (lf 1941613)) (node (node (lf 1400995) (lf 3539315) (lf 1400995) (lf 1400995)) (lf 1548349) (lf 990910679573102740) (lf 132507192090831))) (node (node (node (lf 385055) (lf 139654890193136) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 138550679928886) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 963857191877664914) (lf 3227943) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3288719401) (lf 136354877866086) (lf 3288719401) (lf 3288719401)) (lf 128107132035269) (lf 130857387475110)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 14966989007) (lf 68726792429613)) (node (node (lf 125905692598437) (lf 3539325) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 118761685827734) (lf 8855513644349823500462))) (node (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 125357748158536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377215173) (lf 1004422578034032798)) (node (node (lf 119307280490633) (lf 3391797) (lf 119307280490633) (lf 119307280490633)) (lf 1532085) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 131955422773452) (lf 139104396091597)) (node (node (lf 10846928735012546469922) (lf 1245208) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 8523341883) (lf 1117012018962432152) (lf 16175177961))) (node (node (node (lf 10182981059645553156114) (lf 3293455) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15906218155) (lf 139652204838996) (lf 15906218155) (lf 15906218155)) (lf 12027736550504854511682) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (lf 12685090997) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10805821596) (lf 3178861) (lf 10805821596) (lf 10805821596)) (lf 33539064422427) (lf 46734814781461) (lf 62129856897103)) (node (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 122610379350171) (lf 16711884985)))) (node (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 139650057355316) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 1966192) (lf 11879702699) (lf 11879702699)) (lf 1477224663142154248) (lf 1612349146651181126)) (node (node (lf 4093911069) (lf 3359055) (lf 4093911069) (lf 4093911069)) (lf 105015777091751) (lf 1695823) (lf 62129722712109)) (node (node (lf 29140078370853) (lf 3424633) (lf 29140078370853) (lf 29140078370853)) (lf 8389107771) (lf 47834326425623) (lf 132507192058031))) (node (node (node (lf 1695903) (lf 17047683312) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 117660227125306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3424553) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703085) (lf 136355146301546) (lf 7583703085) (lf 7583703085)) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 16040714443) (lf 132507057873125)) (node (node (lf 1026915284316102818) (lf 3441023) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100906021021) (lf 136903762043093) (lf 62129856946225))) (node (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 4094009387) (lf 136352864600136) (lf 4094009387) (lf 4094009387)) (lf 1026937276696404162) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499299) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 10671579287) (lf 3506533) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 127004935774371) (lf 131951596797976) (lf 127004935774371) (lf 127004935774371)) (lf 8523341871) (lf 52233044189211) (lf 16175145137))) (node (node (node (lf 117110136283283) (lf 3178773) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 1603336999258325028)) (node (node (lf 120407060603027) (lf 3473729) (lf 120407060603027) (lf 120407060603027)) (lf 12685058197) (lf 7315529805) (lf 13355938164705535279146)) (node (node (lf 2617548835) (lf 3309935) (lf 2617548835) (lf 2617548835)) (lf 11584834534455803985946) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 10920724719606218145828) (lf 136350717116456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551833759) (lf 122060556427418) (lf 68726792364093)))) (node (node (node (node (lf 368669) (lf 17114718399) (lf 368669) (lf 368669)) (node (lf 128105521160329) (lf 117659958689846) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 3391779) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 131407277777095)) (node (node (lf 6241624093) (lf 3227987) (lf 6241624093) (lf 6241624093)) (lf 12282290327) (lf 5302214727) (lf 68726792478797)) (node (node (lf 10773132750418941878306) (lf 3539321) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860077) (lf 1540278906820018198) (lf 131407411994831))) (node (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 10330428900450345582600) (lf 3195179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 138554572243056) (lf 132503030849709) (lf 132503030849709)) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 6375612447) (lf 3490139) (lf 6375612447) (lf 6375612447)) (lf 8120639541) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 30239321546787) (lf 92369177608216) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022429913260) (lf 136903762043033) (lf 13577312605488510795824))) (node (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3473719) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 837769598329962642) (lf 120410416439491) (lf 9150634525732254580904)) (node (node (lf 14966579351) (lf 3424615) (lf 14966579351) (lf 14966579351)) (lf 833265998702641304) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 100617059360931) (lf 98967321215016) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 52232909905947) (lf 2039929))) (node (node (node (lf 117110136348821) (lf 3227927) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 130307766132901)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 100344827939109294114947140) (lf 131407546245291)) (node (node (lf 6644097059) (lf 3441009) (lf 6644097059) (lf 6644097059)) (lf 105016045559963) (lf 121510599237781) (lf 69826438324271)) (node (node (lf 10920724719606218129416) (lf 102266661453876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1144019321196232862) (lf 1810525) (lf 1711436585126035516))))) (node (node (node (node (node (lf 1335443) (lf 16980353213) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 1474612) (lf 101716705222823) (lf 101716705222823)) (lf 1441185969646010400) (lf 68725718605853)) (node (node (lf 1237015) (lf 3490073) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 1035945575865450695) (lf 127558718357668)) (node (node (lf 981886983952621714) (lf 3424585) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396149973103861798) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 1351843) (lf 3424627) (lf 1351843) (lf 1351843)) (lf 105015911211163) (lf 120960776315028) (lf 110621361574202983892762670))) (node (node (node (lf 1679517) (lf 17114833137) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 42336097181763) (lf 1826911)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 130857454854310)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 100949364644900102929465414) (lf 68727060930637)) (node (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 8389107757) (lf 122609976533143) (lf 140203773452463))) (node (node (node (lf 5570256915) (lf 3326211) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 116561655005256) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 140202699579599)) (node (node (lf 119307280507017) (lf 3440943) (lf 119307280507017) (lf 119307280507017)) (lf 131953275027624) (lf 50033081294923) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3342687) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 56628003266595) (lf 116558433779736) (lf 56628003266595) (lf 56628003266595)) (lf 4228341815) (lf 1117012018962530504) (lf 16175194345))) (node (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 131955623329876) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 106993846205060452603936802)) (node (node (lf 50031738707987) (lf 3440955) (lf 50031738707987) (lf 50031738707987)) (lf 1387139475112755220) (lf 1053955576194228418) (lf 59930565173323)) (node (node (lf 2214830105) (lf 3391851) (lf 2214830105) (lf 2214830105)) (lf 1531963) (lf 1744981) (lf 62129856929871)) (node (node (lf 1035923583082487970) (lf 117659019165736) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 96114251522628260181950494) (lf 12765561280206010400794) (lf 25233924152)))) (node (node (node (node (lf 1122313) (lf 210015244632158) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 131953475846196) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 12839492372788972978204)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 1867876) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 61029808365639)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (lf 1396149973036613654) (lf 15906480325) (lf 62129722712165)) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 4094124085) (lf 1761367) (lf 132507192090799))) (node (node (node (lf 647199) (lf 139654890193136) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 139650191573046) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 963870386017198226) (lf 3309863) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7583703087) (lf 138553901154406) (lf 7583703087) (lf 7583703087)) (lf 114912455598217) (lf 132506789404901)) (node (node (lf 14832345237) (lf 3408215) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 125906229469349) (lf 3359103) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 999917878962077846) (lf 9372026984762365821102))) (node (node (node (lf 1220755) (lf 3482023) (lf 1220755) (lf 1220755)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 1144036915530088606)) (node (node (lf 119309428007061) (lf 3424565) (lf 119309428007061) (lf 119309428007061)) (lf 1482915) (lf 12175256455500821782594) (lf 136905372803273)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 131955422773448) (lf 139104396091565)) (node (node (lf 10847144907794660253730) (lf 125354526933016) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 4228309039) (lf 1117012018828214424) (lf 16175177937))) (node (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3375425) (lf 102815008792731) (lf 102815008792731)) (lf 12416622757) (lf 7315497035) (lf 58830516477995)) (node (node (lf 10805821592) (lf 3309933) (lf 10805821592) (lf 10805821592)) (lf 11584834534455803985946) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 121510733373595) (lf 136904835801273)))) (node (node (node (node (lf 11275534473) (lf 1720444884026638398) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222793) (lf 102266795671606) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 2031736) (lf 11879702695) (lf 11879702695)) (lf 1477224663142137864) (lf 1612349146651181094)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (lf 101717107859607) (lf 5436465223) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3449251) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 52232641372183) (lf 140203907735759))) (node (node (node (lf 1695919) (lf 16913465584) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 1523770) (lf 96218878664867) (lf 96218878664867)) (lf 55531042086981) (lf 12913148743045081579550)) (node (node (lf 13745439023113) (lf 3457321) (lf 13745439023113) (lf 13745439023113)) (node (lf 7583703081) (lf 138554169589866) (lf 7583703081) (lf 7583703081)) (lf 128107668906121) (lf 136905372803303)) (node (node (lf 2214846491) (lf 3539287) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 14966972615) (lf 139104396091627)) (node (node (lf 1026919682362613922) (lf 3473791) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100905971885) (lf 119311441764505) (lf 62129722499121))) (node (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839618) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3359031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499283) (lf 120410282221763) (lf 9150666052579048063176)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 5704933443) (lf 9298240007368016167084)) (node (node (lf 100617059377319) (lf 136349643374616) (lf 100617059377319) (lf 100617059377319)) (lf 8523341855) (lf 51133398278219) (lf 8892402629997261095088))) (node (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 128657222615126) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 13134568224772871192612)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (lf 12148056213) (lf 6241755205) (lf 13355929156955920744490)) (node (node (lf 2885984291) (lf 3342703) (lf 2885984291) (lf 2885984291)) (lf 1414163272302936090) (lf 12544200348022960848916) (lf 61030076833871)) (node (node (lf 10920688686960707141640) (lf 138549740404776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 860289795624386718) (lf 999920078253801626) (lf 208915598770268)))) (node (node (node (node (lf 630813) (lf 17114587327) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 119858981978166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 1135028616763703500)) (node (node (lf 100615985504407) (lf 3457315) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 131407277777063)) (node (node (lf 10805813403) (lf 3342675) (lf 10805813403) (lf 10805813403)) (lf 105015642742935) (lf 6375989323) (lf 68726792478765)) (node (node (lf 10773348923201055662114) (lf 3187075) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860061) (lf 1540282755446259734) (lf 131407411994799))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 84122774184073) (lf 3244331) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 139654083887216) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 62127843434569) (lf 130307900350669)) (node (node (lf 56627600613411) (lf 98966247473176) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022429913244) (lf 136903762026697) (lf 1657386792661942320))) (node (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 1736788) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 6913024067)) (node (node (lf 1269787) (lf 3506487) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 129206509461699) (lf 9150666052579047833768)) (node (node (lf 14966841503) (lf 3457383) (lf 14966841503) (lf 14966841503)) (lf 1116994424628740264) (lf 5839151123) (lf 9298240007367613317292)) (node (node (lf 127005338427555) (lf 100066832859176) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 52232909840411) (lf 3080313))) (node (node (node (lf 810733705035423890) (lf 3277079) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 14027432139) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3457393) (lf 6644129827) (lf 6644129827)) (lf 12685107371) (lf 119311307415701) (lf 69826438291535)) (node (node (lf 97318121824421) (lf 109963242962996) (lf 97318121824421) (lf 97318121824421)) (lf 1144019320927797406) (lf 51133398294605) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23da661c4e70bf133063ba869495bb2b744a84cbf8eea1a5a65ec4330ce132ee2ae883a9973024465bc3c7061132d6386880899671c5c3fc4cb1838a1a62657c7e5195b2bfc18448d78cae1c6421b86709103235c4d888809957195c654c70f0ce1329e00288ab107b268441e485b90b600c212cc2590809329622d859c994702442ce4ca184be09642064c9f81220c2a64ec6f90de613bc2674c9b8e2e2bb264cc7751865325e03082e497ab01945ea4c95871e101a649c0870b61324619e838f05c5323e3878c7e991b1b04352485990b2008a645c00b09cd32261d2833d0ff6321e5e387e2990b2b7c4ca484b9096269463b4c838aa63206032857298ff10d43384c7d86861f8a586c84b134a2bb241dc83b161931ee232859898f3266c428857298ef0e943fd4c7580ca0b92639c7f7188b31144d2478380621e0c436894512e931c626684c9160d31be5cd8672902b0f3440a490d933e24321dfc41f0a02115a1dec3bf004a0ef2636c053015531ae0ed822698d3142c283868298cf1e54632c1df0d4d30f62408c3c98c714342284c6188fe317c35285b10f2a1e4c054803898bf002c23f8c5d8d4a316e354879503c931665258c578b7229c262ac50d08ad314e53f85b514d92c662fd85f30b62014430c810092cb16ac25085b08fff186458c45db8ffe268c42a896513061bc42ed87da98a311dc3524c4f8b6e16b2626c6b90d4d312e19e87e298932cec3ef4c4783a60892622c84b13261f7a621c9b518832f9c3ef4c3f930224225cacb950fbd30f63c986a498771c343414c39878e30de0dd8306986b248c4c94c3387a62042618c44d0b1107de0dd81f69217242c34a4c2f8fee30b65c889a2985716f43f84bad8ed62eb2614cb9b05d5309e1e98812984b2de42cc4c23932e24c2610cb230b3124b64d8892c83fb0adc0fe4c1f96d2253260ec65d1837119434a4c19835e1b1c39a868490df251c424c031109221ba60bc39b06e5305607f85fa982710742424c118efe203a607c34d0fe130363a4802a9173214c45c48b5932e22d2605cb91129930264b087fa980f11343414bf38e9a2fca4b0cadd119d242e4858960980b2b744924c038ed6300632a869497ff195434c4bfd8caa1dac34b4bfb83b61a9a5fcc4790d492fde1518038963b2c744d748cd934e23325facba9101d253e4d3894e97e71d3c0154bf195fa22c25f7c99b110f25244434bed8892160a5f5c8d7136223ba5f4c7e117cf21344ca488b933e222a5f2c6d5173d2f8e0af83fe97c3204c292881090cf00c40758867111b26844464bdf8e422d925eec4e30bf12f6e3f18b9310252f6617e868897af26644af869697ab154c2ba48b7872a1fea0fcc8d103f2213e42788b697a71f6c46589b113052f4631e8bcf89c217ea5e6c75300552f2e23f85b097931fec5e3c993178b269c4d24bc3909626943fd4bc19722232a5dfc5b50fe12d065a089ae977b2bf44654bbb9096256a5dcc6270b552dfe5bf81f8976f19042d84bb19762235a5dac7610d4d2ece5b882e2976321544c887e2975f138c2fd48d590a623525d6c855135e20425d5c9930fc52ea65c987e2974f1f944c989a7119a0b9a428c85112512e962ba895392a626044934ba392522e864a488d2920b2414491c9a712452e7e1ab87f0973b19d45cdcb2911a12e663b58b978fce2e564088b9393222e464d889ae971f1a545c6cb6913212e2e4ca899712f92e2631f85b0970f118c34a48ad931e22b25c2c38f06e12e0e1b888e390aa238a5c0c47916e52dfe5bf88b69217124c428890a96ff213c5bec9990fcd2dee23485990a4a1a525bcc931132e26d25bbc4790d512dd64348901931e24025b9c5b30b592dc63f28b39967223325b7c4790b7216b2460c89112e623025b6c39b05c52dae19381c505ce1a644658b69936225625b3c4350ce92d9632a867296c704c431185030a221c225b0c5550fb52d7e2da85aa96bb26bc4da8855109a232c47788db05ca101c05a830896b71a1c342850f0e9600aa5acc6870d0a143c2284b578a722d125aac7a70a7200e25a9c6570e1e1bca5a8c1d50d7e1aa25a7c7890e152d3632b87170de12d2e32b871715da1bc45a4c9a3168f26c44b24b45854e00e25a1c76315212d064d888b0967f0e042fa4b3d84720e2a59dc94f1673269c4c94b37812e02545724b35939a01945034b3391ba257e4c0895e96630b8c597c18f0d112cb61f8864910452cae07f85f49653213c4a94b2781220c22592c1c5060d2c8e58e892c9643200c3814b1f9096248c2b94b1d90aa248258dc6890d061b2c0d94b05800a066c5824b198c2e00aa58bc3b515ed2c56382870b04f22c4e282802a90b7219c41fc023107e216a588c7630d2d2c3e41d805f161b20e40024b0b89c61c22584c067160f0014582c0231072267c42c4b03933e20e2580c7e5060e2bfe4c88afd9362235a57ccaf910c92bee496885513221f7a57cc99f122d2bde3a2874300552bd62708af38c8617ca578c3dd10212bbe3908aed874a1fe2575c4790b512ba62378ae789ba108a572c1c903962b8e0028031107a26844334ae190ce00c256fc7f715bb21344d44adb883e1c0a56cc1d50d512b5e05185ac95ab076c3544ad3888e1622568c07b0b112b3e19887e2959b06bc3434acb868e277a564c331067a27ea563c1210055) (q (ReplayFast.packedGroup 6 0x263c4364841931e2102452c98f114921f64c7887c90ef263c43b4857931e215a487c9a1121d22f64d088bc9147268445148bb933e22ea454c99f1151224e4cb88929227269c4c244fd934e13f2435c9a710d501264d3804891f3269c49d48e5934e2392439c9b110e5149e4d8852691d326c449c414b91f2052a431c8f910c5231e47c88e8911323e444448c5929224f244fc949126909964c08264830326040c047db931a1f6a44ec98b0fb5224e4c387da90e7260c3ed487193121f6a333c94b0ccd159648f856490db24742b24527922a149a27ec91309f90a4e463829284cb23141324181913e0602435c89d0301052e449814a809321c4024486390e60122018c86d0061217e43580308047218c011485d90ba008a423c85f004500164238004908b2114002484390860012420c84100092d761948b5c983f195460f4e29868633926d2c6551b49389e3b18c1c9ba70d6c6e94e258d9233d26ecc2691bb1362e2808d8a9c471b2c3f84e21994a1aaa41cc6550cbe1984002819f1072267c4504e1f84ce0b1270ec1310c4a00a41e14e1b89c217ca70cc4e10e11385e24086ac935f26bc4084e1589c21c0a709c48d0f71384635481bb1c1f0c1c67688109c1b13843ce87029c17138429e496b930225aa704c2030979381e6438cb29c0b0f8c4084e03802a0372700c1bb08b61aa26ffc2e3119f265c4674dfd8c5629726fdc99312cf269c4b34df98e7e1c0c28086829bef1f8c4d289929beb156c52d4df38e721cec015486590ca00c26f8c50d0d1137be13082e29bdb0eb43fd429185220a3c1834deb80c20eb41724de982360b92430c023128a21826f3c62b1bcb156c2cc4de38fb219c26f0c7110ff1377e5e2892e907b20f400248fd931e23f26eec28305020c1a47dc9a111f5376e0268121010937660c281b89baf00540694dd5935e1eea6e9c0150b8a036a6e8c091138d373e61687f8934b269c4d287f89b9b072433086969b971dd44074af995f200c26e4c4710b59371e23885a89b8318fc4114b8d971a1f7a688cdc10d29256668889589b8b137c2114dc38ab629726e0c7d90b3936fe3dd87f91b7b2f144bd4c0d88961a0a3abc74b18191d563aa80290ead36ee33986790cb210e26dcc3dd06e536de01380250eb10fee0ad815f16bd0fe61fd803307f136d623287df19ae167a6d9c3e51ac318d44094d139a262bc24aecd6112b936c64f58a95153628dc15b83cd080936be05c89eb0022292a6d6c4830a5614e43eb42138c3a186c0154211842608442614dab8a2e16626d4c02700520eea6d3c15f07f936963f08b8d0d31368e1ca8a3c9b430cb46cfc3c7060d26164c287da9b3b06943424d9b865a3612482c905092536160e28d850d29366613883ba9b2f16d42c34b61886a2d843388b29131136360cc8d8d19fd36560ad85b09b2700246c8c00b05b9363e32a8657155133763ed8cdd19a921964cf88649b1b2e6c1714d8b883e139a60fc695183e19c26c4c7db19ba166243fc031013221ac4b9887e9b0f0f1441149538ae2254c33a4d8596660c1a6c1c7170fed360638687f69aff06ec34c4d7d856e1f0256fc5fd116d25463388adf12a135ae6b586949af31c846bc4d7b980a15c2492c997124935e621a8d778ae22b7c4924d75932e2542442c9971109357e6af89b69ae70f4c6b74d7186ba1fc26b7cc77064a35926b6c6c30fe135ae68b87f6920f265c4834d698b662baa6b3c65d0eea33c25d8cbb1061935964d48d6391b60c22470c8f911c135864cb89b51021357e4af86949abb002402888f69ab706bc3444d5980aa04026abc00908fe02ac2d84c7f8caa1c8463f4d558e421fda6a9c7610e0926563ef8995132e26d46194d518b321a546a7c95f126535366018ceb102524c649889a89a97321c45b4909933200444c089090925352635886a69263265c49885989a8f16646a2ccd70fcd25fe4c0897e9a8710946a0c7df186a15c25d0c1af0d6a1a1a494c92917420b9269fc3cd102134f63878d329a771dac2328d39984a203a69bc091065e33541e98cdf061134d61848afd124134ce32b86729a631ad4341430386061a6a697c309166e0c1a434c869006134b635786829a571c443fb4d29801203fc47b4d278f16208a692c4e316160e242fd4d238d061a742114d218ab63352604cc0905c5347e38686849a3b0dfc3844d1b87361fea68cc38d0ff52c0e0028b031129345e5b489a29a2b26b446a82e29a271ee44d7c9af1a2326c44bc4d0f80f60372686cc2d0ff5342e616880e990b32143f04d099886203a683c35301b534163b1865d0d29340602b8d009a07028c6274d01884a162267fc19916c933f63b5880e909b257442689b5101d33ee0f787ba99f31c343384b7588d62dd4018485590aa26bc6134cf788f21af42dc84c099eb16e43f84cf380ca0b9a678c1c50d2d2eee0e287db0d2e2eec4c24cef87a6309c1838ced936a236e4cb88da99d726d4674c99712b9339e0cc82e317362d9a672c06518f331e43f24ce38146036a670c38f06e5337e49a894911bd337649789a7130930866108cca99b70adc0fd4cd986b2037266bc92d13213356048859a99a70adc3dd4cd18aa615c2667c765101d31266248b66999b0e344044ccb8aa615ca664cc490ce5331e3f38b3b0ce533160f086ac91ef139c2fd485390a6) (ReplayFast.packedGroup 6 0x3e061f083df15c13dfe03981329efb13fc2a54f7b978a346a7bcca8107360d9c7178d1b0e1a13ec2fe860710ba365c7458a711026156c4da89b3112623941b9868501ce1ac4420865f15213dde61688129ee304fc02180ea90cf0e6c7b88a97170626a44d188cf11c62e4417283731022204c5f0810d007e347c0a1886697070e6c68d87f909f62e0c7b9811102360dcc7bac2e5119e239a7b9c60d108e24fa7b8cc870736346c3fc8f7102362dc65b882e49ee313ec30689411eb2008a7b7c03d0abe166a7b6c5b50b8627227b5c6e904693da6226868a9ecf161c5344f65889a160a7b1c2e3072e3d860c88b069ebf157c021859a9ebb111c2c14f5b872e0b94423803f112203aa7accb711dd9347e1cd87730f020a2c54a8a9106e21adc47388c7119e26b4171898b0ff2063c68f8a8e9eaf222c42c4f518736217c43288911ea2346c3fc86090c1621645c1c39704ae2e0c4654f519352268c46788e31ea20dca7aac6ed04693d4e2de8ed89ea33c4c172805f01d53d3e2ac805f0ae53d364af88709e97148c2cc4f498c663094608442d90ca10b45704f478cae28327a2ca0f0ed6282a7a1c06301793d0635c8bf8885b2164216883c9e7f196c32c883c9e7b2d0c54a4f3b95223ce63ba8a9291a70ce41c783cd1196234c46688e317222144478837306e220444098407080a050c145852502160ac44328ae11092225442c888d128e05a4075863700ca157c66584f70ae93cde54a876515253cd62ab855910793cce756847f16b13cc60c48246977323644d983091026021c5dc4f2f8aa629fa796c3c7145d3cae31e80389e53120401c4f2781be17d2792c285051e07d2791c28b06f13c862ac805f18f110b62ab842d0ae121f65f388e681370c24148887d01353c7e21a8678918303ac46082349e3b16e42614f1b8aae198c4494f19847a1c1278bc5530b353c562a988929e270e64788c06705c93c3e00881fa89df1bcc27786f89d931a1c34181831d913c3639a8f089e171d043444f098d5e1a12770c1990caa33fc3c08ee08e33195c3be87189e0f06645d94f05833219e2781cabd0ed62aba780c28b10cd3bfe2998d8a9dfb3bcc1b94efb8cbe19845714ef98c6218bc76b8665107a2b841ef877d10213bde1a0855503321f844c98923119a244c77682e70cb2196c033805f1076216474bc5ff1d2d3bd63c486a49de7231c4dd4ef195221dac54a4eef883a16c2776c341072d3bae17387d90ada19d2774c76b15e13b9e2ab855910753b96313808716bd3b8e2b1884097b70f341a38bda9dc319d457084f9107d3b7e4a788cd0cea34041734edd9d9e1a1276dc5b71db3028c2d54ed78cc63b562b089128303257c32e89130ac6158476986970ef221a4420823103220602769c1c3037e2b8a768c38f05c93b3e0c78c909d9b0d043f14ecb8d0e1a0c764c27703653b1e634854a872f0e5c762c19505c53b0e15b87be9d83109475fc18f0d0d3af60f2800b03062d6275dcb79101d3ae642989ba9d6f236c1834eb5856e0ce42024eb387ba0c22758c65d0eea244c4d9880e9d5f14e42414ead8d621a92755c44708451c663398ae10e3220fa754c3e107be216a753c841117e08d2752c0e7160d3a8e41e887b01313a8615b891c9d3f195432b8a630f36299274ec841111d21f643e886883cf0b540f34e9b9c9a3a6648989b29d2f10dc2b84e958caa244a749c3cd13022f044094e918ab6166a747c347067a2772746ce8d066a0d044fd4e8d93ba0cac4ef4981871e2602745ca9b150218ac5384e8984761c1a743c589083a16b2742c6471d07192401c452d8a5a14dc2604e81878e0e542024e7f947a0f1c1b944ab895612c43eb4e7d8122167a73dce7b13be0d2c4e04e7b866e0cd44de4e79944e1c5c5114e778eae00ac22786889ceb077c3564e73848a37cc3824e719be61c0a737c0370a6639b63858935048d39ae35c86a49cd314dc29984229ccf14b42a74e658a6e122265fc65d197d39467288e63879a204a72cce591cc32ae438b8aa69cbf39345148ccf144d39763b186f09cb705640804e599572393c5534e579b1e395638b86709ca70e546594e51984e285a727c6570ce138f671e8ab30e2e2a8271cc9891c7139361ee88129c97192c29d8651006605743d8869d0b59193e01986528c97193c01a864a9c931f1c3e687029c8f05740564e4582ba02c25a1cb431525390e17f82cf0369390671f89df065e26f271fc345065a270271ec7110e422a7a71dc1010bf138e622384e30b161c0c49a85f90e7e2b1a71bca23131627ea71ac00b031a13943854e2f9c5e28da719ce310c46160a718c589025e160a4c4c611131138be3fc839b140d38b603d80d69c57107c22189969c3f1a9c35684a50dc126c61cd87211316269e4b087f89343009c080499f838a244c34c85958b2a0c2a4cbc703126a1d7a4c7c91f0d1126363828685123f063448f498b83322db24c4c5eb0c2a24d4015498789c6136c2f584530b0526162df89838d7a1fc24c0c33903320b8a4b9c3c7065a10124a5c2d512930b5c0064945888e24f62718422927716fc49cc6c90fe124d6381826d0e15247e13481b2923b0f1c19681c5060e24565f5840491db0a5470f402391da008a002c8ed000900c64a28030908b2514422485f92e6217a423c973108d210e4b9884290db))) (q (q (ReplayFast.packedGroup 6 0x25f44bd8d75178a2d9433887f70ff213dc08e825f2021096e3b58cfb101e148412d88110506052432a87210f72219448b8e130ce22ca44d587f709e6150a709c52109e2150a67dc76b0caa1c844da89b3136e35d46748bc512fe2d943388bfd19f61fdc3fc825f02ea13dc08e8861114e2bb40ce425b8ed61954390825b101e26d44db8d7512fe384c338425b84b61dac32a872112fa25ec4bc8d75178a2e445b286710fee1fe4408825f086604741419011907e402a12dc76b0caa1c843dc87bb0a821234338894d16522e444d588110fee1fe4141900b023a096c41f42838ed61c84146828317fa25643dd500f8c8e1e94411500d82aa02aa805c52102922b82804c309051a0c2a22ec55d08ba1672803c1db06a20892802c05905c9400e00a84be9623197458850018892219a7ffc62f18213c1e1a08f069ffb1e243534ffb8b5a14dc6094ff98a72304a7fbc44f1a593fd63158a729fe715542f14ff1809601fa7f7c9a917ce3e3a7f6c06518fa2ce41724feb867601aa7f4c17704a608d269cc77108c234e27f3c179033d35162a98d450b353f9602f88409fc3239c4da8fe09fc7198c41e4fe186e21b9440848e9934623a42f048c7918e26b27efc85111393f76157840498eb0cec63a4fdb893a1074229463790de18da7ecce9910213f5e2108531090534f60cc8d3c97472e8c2ba4fd599563f4e6058cce9fa32ca44384fcf87be1dcc4084bcd8ea22f327e6c65d12253f2e2a1802312352c3e58788589f9310dc3918f048ccf00143334fc793022a0a7e2c6950fb216627e1c6b70fe13f063f988329f7f1c9c3fb4fbd873e1fea7d9c39d1f271ca43fc4cfb97fa1c8467d8b649ef310946684f519ea2281a666c5fd19991f0639187c0837f19840df8696931b1cf4359898c9eeb160c6ddc41f0a02114a47dc8fb107e065c6dd4f6b9f0a162a7adc6c310653d460c08a9a9d2711942484df19be21a2434287c70d8a2b6c2284db18456037c1bb4d1f8cc621025c1c45d1f5d219e2d98582872f16dc2c341f38c26161a0c0c18113d636c454c839b1ed60f3419c81f314be0e5c4098be11022347c7a888671352268c4d688cf11c6214c7898373080e050c469cf9302d1219e19c839b1a361fe4300870d11a626045b68a8f031e1b0c342439786720e6c4da89b31376233c5e288e510a63c4c68d8373080e180430481371eb507ce19c83cd0736159c1cb862710ce174474585b50b523dd422d8d1b135226b4467890710a626041728b6d080a2a3c02b81f30b121094226849314950e5e2b38339079a0e6c4098e93136a26cc54788cf178a0b945b683971706015c0c781910ba23de27b5c1811b6220ca7a8c39b067e3ecc46588d511c626b41b98d1b028618047a8417f82fe3daa7bac5fd0baa365c1b980571ee93eee46782e49f17171449c4db193d60d9c4158a95079a0e3c19c8db111e623c447788cf11ca2e441cb82e306e60dc44098be1102206440a1828b15c21d947c54fb9978a23627dbc6850d121b242284fb592c2346a7d9c33f18e93ec64b082e49abf1dfc2318d5f18213ebe2ae85989f5b2f145dc4fab85661ca43dd4fa98b6a3e9e35887f09f4b036406d812702d93e8e2ad89129f43154c2cc4f9f8d7a2fe24c1c5c51305341e05185bd1a0d3e763818f95900617ca575c5b915d53d661e68eb5871e3ad277bc5bf1ec93b866cb8f850be93b767ca85f2830306043f988309d9b1cd43414181830226d45f389eb1d9a2a5a657c689192f247c3844c93917608d21b5c6af0e8e1a120c0c36b153227ac54b83411cc6189c0c089cd19263a2c76d85b714420f342d58087195d324e4f586271532184c2fa80df1d9a264c4728ef68e331d9454a44278a821c4c3dc41818c4e2a5c1a08c9315023a2c3178631030228841ee8af1084e2c045484427952e0d046b48a4b002231f47ac8993133226444668c3f15fa325c1488309060e2b840438089037a20fc2d8883d08b6109c24941818c4e324c54086310c5e2a5c1a0871915221f844c9899903022a4c1a087e11326233464b8eed11ca253c1e6881117321d847708a95151e1d1c382838f04560dc238cca97068231f47ac8993129e233464b8f9d15260f3440887190eca2a3c54a87470d5e3b727cec2d705aa003423f85b101520c743568cb58f3a1e7c01c4c9381662a5c1a086130be617d47c285870b16109420f8c7d132626644c8894f187e2bf465a8a8f089a292c2e680110926116c7ce8a2107ba324c1844f9d8b62029c7cdc2d5001932d61a08f071e0a0e3465a4f998022124a38cc77b0e313e5e7c285f89f2b05642fc4f9390be226a7c8c1e30d593e16090804d00fd3e06090858a9e4723944784ef7879a3382580c1c516011c660cc871886d72a6454b8e6314be27ac7c88a810c5e18c477b8a8f1f0a3d64766836b132617fc2ea88e5107e3e045708f2310213be63598bf886d715544f583411d9a3c844c98923119a23e448985711df21094549873d0d12063c48f82e30e121c1426287610bce0dac4084f9193d60d0452f85d11f0a3b344c988cd11ca0f344088be1071e3c06172837306e2017c0a18f009bd31cf44044399873237a27c7ce8f0fc53e3627d883e9f1722f411a4f898e7a1a2264bc399192d3e1e11587049f0b0d043f18b391e253d661a08f589f070e743fc825706e1) (ReplayFast.packedGroup 6 0x240a702c7731c09470642489470c7146fe03282ea9e9714947a551bd87aa1e0440841fd80220d140fe51bb884a30ea8dccc77180a436a8dbc3a7080946d628c85250f7146ce0c78b64a3630f4c59351af89c617ca8d6c6b515a946ae15b840ca3531ab4352820b0dc1469e26285f2a34b1c3c66451a384ba10128d0c70f183d467e3ef8b3b0ce92e365c68e26a33b1c5c339519b90ee01a28ccc39b05c9465e05385b0a32b01c42e649518e4225426bbc7111aed464e3f68226a3232ca44d58aeea31f03fc2fc518d864e36328c5c55b1d3244028c4c18b03c9461e0de9074a30b2b841d3883ea307120c352518181ba036c02580b0a2ff01ec2c3517d898240b4261517b891210843815179872a285a637c19918de26028bbc70f0de145d650b8a451ace28f2791cf2306e125de4248976a2e70b648b8c2db001945be1f787a3104545b635f8b9ea2d71fdc3fd8727073e2162828cb69125a3f142cc859f0efe1f642ae855f20a13f165b4892d1f8945a61ab8359002d26e607b8132918b23144dc51678c8203ec2fa51658b6a160a8b1c511026200aa771c5611dc5458614b87d6a2bf155484b515d8d76456e0ec86a6a2b31cac65e51579ad22e048aac15d01550a164088be1027a0a1457051539486367c5165151804625c4397514f8cda0b8a8a6c7e1167632aa821d0430be9452e1928306a29304b403f51478ec628328a2c9dd141627ec5078ea113f9450e5928a74a28312c4631513f84461fbc10f4faf856a216a208c4111f5d44f60988125071544ee1939028a09b413466551398a1e114a89bc62b101d44d632b9133a12a1f7a898c5c100fd44be2e080d4a25b1404272508584d64212895c271058944a6091810097d326d41988be8a24f093413d512584d2091a891c65712a544861958bb2a23f1e6c356511d87a62e5a88dc5531a6d44661d28800960b10dc2178b04a22f1674290859a9e4b070c7928696a22b064c1734c35986a15d2889c553174701945d14fb59f6a2db2888c79f20f1443e39683a70ff12e964d48aec974710d45d28ba2a21b19042d5510b811e442a0a5c0e50796052a885c62d1e2d44261c78d8c98230f3488346338c663042881c55b2205441e3ba8810a20b10ac32c8674a20718ac2cd51018c56204a803c6bf200d43fe2a98912a1fb198442050fb8be643e629d8702a1ef1e843218822827b04ec09e8812a1eb0a6416250f38f8e208a878c76321df0adc1d28dbea1db0adc20287f921d72f1447850e7851a439a874c17505c5439e1408404a1cb156448950e3892e124c28b8544a1c300f458350df81223c5a86ec6010ff5436e2aa86010ae543663f680d29d8b0e8476242598742096417150d783b21aaa86ac78b106d434e2db8588a1a31aec35350cf914a067a866c84b11e1432e121870aa1930a9c1ff50c7874a0f4c19289b51376233c46d885305c60c1c862c1ef2181430e300862b1eee31da860c3a5080942fe19283d1012e0c227b0c1951ec13c461d18f10a17b18cc2308598992b0c941e38c94a1771d9440850b9829e02c285bc6bf0fe142d64098be10c6d24a60328929190542ce17288cf135231da858c7211001220605c888106152e8e0cc8ba2a15f3cd457050ad8eca2d4a855c1e50d5942a63bd88649f270f94184814710250eae1d58f92a14f0f940468308a14b1f8c851ccd70b3942867808f72a13f104c267509d91c20c2a84dcafd0615426632285f296fb257c5be50978fc242564398990a127071419a909197ae1f825ddc7630cba2eea847c3c5211b189c411411588160454202508b89e213cc6685089a112101c08b81131995422608e81191995421e2dd85aaa10b0dfc1235083855e0a443dd4d398c6634e2840c3950ff141fe1cd8df6a0fb066c1d082e2a0f70f8c1488810a0f3090c38250778c26162a83ac3d3060d19ae5e287f71246244c3358570a0e70664663507182be05641c5506f9dce22840ce506d81ba0364050816ca0d7196432d883aa0d30894114829705892e8e21a8b6705ce1f645d15067856e07d2832c1c503e9418e6368035090941861d282b70ed636fa82fc3a505c9269e4d382e4a0bb26a43fc4973856e25ca82dc199056e41666ff88f30809415e06e80d9029e05b282ac4350332254a829c6bd0905414634c808f1da5413e36a87f0a09b3d3c0cd819300ce412e21b842f160d412643989a29647154c66a8b231901411e0b6814d207e17d2822c79d1cd9410e29985f8a083055c1fb503f82a605b2699c19b1a6540f63a0873f005540ee0e2865f06160254420475d804e00943ae4403838a02442328011194624cc49b884f111223840fd80bb08060c3281cc6cf098540de233846915c540d61db83b9005540ce47087daa06303dc2fc502f8aa601944948574a05b1074244502b8122276a814c3a51b19409e1ca8ea097171ee45c587e0a04b0a1c0bd8232a04706bc3425021874a0ce480fc1991bfd40761e98d6515d9406e32b87650ce24066669894f12f53f4632b8fd11a7923ee2a188fb1231405e1d4816708194056184900907a221927e5c7f90fee0ea41d384f31f95404e27684389c273f443384b0583262c1267dc3ab0e5a1fe2141c65b1225096e39086550ed633ec408825b0d2a256c6748bc512fa1fe420087ba84b71dac67d88110506203c32a872104b6)) (q (ReplayFast.packedGroup 6 0x2bb463b825d050a045c7c6534191b6224c32f8d2ea67f0d4c1a88016a67b16d42d4533b8daa16fc99cc3510fe14cde1a48331138143861d28325102226d44d989bb119e236c5e28853060e0c2463b8aed04b20b94874811b09f6438299ac3f325654cce0d28686909b1dd44268cbea6631cfc3588ead0d4e4adc0c4870aa65f1a9c75786a8a4f749ec4d1532d802e12ea649c3c719254cae1e38370a653090401c53278c9a208a992c33d26471f844c988cd19214c8632e9096a63f1ab435386b309054c7632e92eca637226c0b453198d66314298bc809262b0ed4989c3b300554c46264885aa61f0f4c50e478390222f843c151a384c6468a8c3c32d230d4c364728db8a6171f845c9cb931a7d4c263c6878f00714c1e381870905421e3401c530580e24802981c553212d4c062ab855915c94bfe17182e70cea046427c885ca5fb066c5b2826305c54bee23b86aaa5f32a2c8808ac499c70d3c67152f78e6e1c1a97ac2af05161ef2979c6150c2200aa978c07b25df04ac2c352ed867a425a8cec65723394bae13a81b8a5d3190c32280389d8b3b1441f52e784261d6a972c3d3157d4b8e51081c515214b8615b81fb116a23cc90b52df87a60c22649c33119261f8296ecd0516660c2296dc27904ee0bfa96cd0eb21014b5e35e84bd0972171400b52d595ee1c12969c5a90b6216ec0554dbd9b7a1ee2968c535259f17ec5c485f3259b049492852cb8fbe28aa4abc04b015522e619381c50caa066433a894d12ae2bf445c88d5060e07d420082e2a5931aa435292c7854a0792962cceb23cd4b0e3b591f317f94b0630885f8a57f0f4c40b42478e121c0c1508246a57b0f1c1988d2ea5770a7c12352b9889a3d9434186871c62144413b802a9a9f11947138d4f0b3d4ade298842109c9218e00584df0491038635f86a680bb20fc41e805d01c2218a5bbc6c116ed4ad616c800ca5671e9c411525182aa4942958c15f25554abe35786a6a55b1acc35352ab82ae17d2954c4750b514a9e3ba8a0ca54b01c404e80d6866f0cdc4fd52a394220cc44fd52a1872a4372454c8a911414a7e1fa83f300714a761d382b508094a6e2a0843309214a660ce9297908a229a649c99d10a6264457e899311ca2f141ca88b721023ecc183837306e213ec088871110b2439c0bd8c92a52b00542e55293845609ea948c657212d4a3e2a99094a51b24946684217842e005a945c5291ef94a2638085faa50f25fc3dd4d0b9a161fda942cf5113f9215642a87f6a507096c507490580222412940c5b9224949fe69f8c2d210149f60ea8224a4f72e4469f4c1f886a307a93cc1e30d4d49de6858d82a4eb1dd460f5273a10249c66168e62a4df1dd48f1526d8cae3952935c465183d49a628184e6a4cf0c9465b5265a0921fda931ca3f1472278451d9233142d498651c819913c138de71b89dea4bf0c9419c89dea4bb27f41ca9144a4b7056c1fb52598bf617cc0928100a4af00943125255947e1c8451c525380ca486a928c0510201493e3908c771411493632a8670a28f283c8a38a0aa497297c3008a80a4930aac11052478aae064c5845245a48617ec2f981250a121892921c52909fe1532920c3bf0bf617cc91fc1250a1a189291ecf4d1a0948ee0b6816f024e005406c43c3825a0f0a91cc3f1071e290a5e9cbd3130148de14c82269b1b29cc53c89e7074a1c8419c8d8ca46b0a9401c52338e4244ea8d8c1ed2465406e387901a9fdb0d0c7f6418185be0602799c32f2361395e3588f329a671b8c72b47ab86522c9a3d4c71b1a6518863d480370f55187e30f80270c41416e19c905aa467202c7a851e18e4236fa201c32d080537c639a8df08303202c0c0501d864a4072839c34120e53cce77c8f32a2ef195c8bb510986724422762c3391d893fde3a48ff69cdf14ec7374cc18cba3302647c657191d45763ca915ca027104c809417f84ae05fa798c29d1e61449629891e0a10b06348424185830a4492806c051201948c619c89b098a3314401c522f867640ba916c9f503b62ab2915c3531f1548a6226858aa44f0f741835225874a488e19282e2a443248c668521f8b7a48761ac87f083f300440fc8cf2a4370e6c4d3521980ca0ca41725217872a25ca90ac6cb241d484e1d283d316ba309a56cc48315b1215642a89a2a4230e6c3fc520f8b8648361ad87f0a4170f4c8a5509d93262f1484045958b2a33524b1d09d12c548262a98d78a40f1084736520587622022901c7b3106d48062e08586a3ff015c17f51fd848a1c128fdc087171141761d2902120b9378e491894f1bc5380e1aa85c100f6380a6f1cde30ae147e619787e292ef196c0ba86728f0f25dc3c34ca7994e07328d2c657234931363c88c4ca3ef1cac42d4d7f99d235fa8fac00900fd47ce6758816a3e3343440851ef8d7a1a920e8c8ab03a147b62e18fc2a3d7377c3fb51e987ae204a8f3c6550d2d06d60c181b4a3cb1c9442c51e387a619540e2895d0d2d26be3b289af19a547862108484a3bf16dc2d551dd9752398a8edc117080d47665d48e4ca3af174c37851d58ab618ac63d51d382363dca715c4471c5547462328d10a39f0ea48e6c60b0ff5472e30484310ae147266218812a38f431c61351c586a61fc27d7c2af1f5d470e39482b50f75079e0f383209ab71c346ad50518aa63502481c46520a2) (ReplayFast.packedGroup 6 0x4f7624e841d08a92e6616c8b98a2774f8489d86d128b22a945628ab7157a204c38793dca8b735d433854599c7a464440989b5136635d45e28671284b1fe4a0ac3a5141146465538a15157e464472c513ba7da38ec4099441136a35d4a014e3b954e285451789f91562398489d4b99a84a50549588039053e0a9ca2c867f089a1c14a2d8d8b276e17cc71d80df024620243f48b98a8c7295c55b8aaf14fa2af44ec8d4f1459505e87789e097332fdc01c82a70016168c73a82d5059e0a641e2881f1732194a6a7c0911a9d2e6631385b7282e0064363821f0646518c5608ac5155e2e6455e5463952e1f7c4c9899111ca2e444098a45182e28522d1c5a309055166a21941500665164258945b800e516aa30c6d11065517e594945d93564202a2dc587286a4edaa2cc0330016001c229802702024edaa27ce3d289e2a92a2bc7f914720e6c504545587de514e1f88038a82b0b64a0a54518c4e4f845b49441102626d46ba86711c7a513e55b870f1579513699b87e0a88327b454e8a9f1446441c6758d66a037406c5554b6993f22b145588ab9157e28bc72c81c5129a2da4588543d94ca286c5308a6714c627943b291e2a82b5094a1e84b509621094a2086b30d9a1b2436294151b16510c01c815f28864aac01c544b9de22042a24c76b1521511e4de8b01138151165208a331fda270aa21c2a7053e1c12a0ac3c51c7617cc3138b450e060b3c16a85f901be048c08f8809282a505ea0b8813136a2f9c9ff89f523622902a0bc9f9158628541a089f915622b0c5808a2ea82b057c1e2863f06be4604a0a925d282e4f4ca0788e5182d51060058457077e009c71d543f872a3782a1ec00b08a2009c2808e3b9c7650ee0af81570bed38ee0038e3aa87300dc1fe5437a85e3d445228a391476096c51f543582420402a19c6cb28633d4451b542f9ea2290aa16c4b10b0d50ae5528abd19562adaa14ca0b1406283471389fea84f062c356542585b200dc01a82d507ed508e4f78a3b1d6a282aa10c7111b7d30d661a87dea83f036406d8127010950767c78a96a837197434b541994ce154c53c5417952e1f7c4c989231226505c59a8574a82f299432e8a62a82b2b0455e8ab713ee28b45578763282719748495411a5c627aaa07ca350aa628caa06c4b1281712742d454098ce22a3aa03c9f915722b145538a7f156228bc4ed8d33038a0244199909b129950166ba8ce9280a500e9f09402a80b2a7c5398a9d149a119466054038cea34cca00ca0d033227c29ffce8d0fc14ff65618ac50fbe2cec72c53fb90224fe654f877515394fd69fa8a14a7ef467c55353f3955a27bc9f98a9ca7eb2b0c4fc8aa727e706648cf53f18ce22a7c9f7ca73153a389c52652759c7a2afc5558ab3154229e49f19274a7db2a9455789f7145a22e450953eb95224fa612d8a8ea7cf0b1c13d53e5957e2aac4268ab2a7c72aac2328a52a037406c55453e19b1e2a7c32e8a9ca7bf2acc4f98aa11576283c32b9072a7bb302c33853db8cae467a9eccabd158a2adc7ea8aa4a7af29cc53c8cab14ed4f5619e8b00961b38f458653d391b2264c3ef8a2b13ae1eac53d53d1942227ec5078a0d14120cc48a653cf8a0e11429e6c2cd1f094f2e01584db1ce14f260aa805101614f1e38793c58cae384a9e1caaf0c022a129e0c0dd1c46006a5becb7d23cd0f6e3628c0687b30f641ed8ae0a77f259c4ad53bd83864eee3bc8696a47b197491e53b9886a253c49188d7248f2d9c7a78579248e15c22cac92f11b216529dbd0431b1617e29dac58b00ae2dc293eccd10ae2155453741a3834649f29d9c79b10454ec6168800ca75f1a9435686b503c94eb605285b0a7571ad49d4c1a516b14e9e4bf8c3f0f7246ec24853a58b6e45fa9d1c5b7273601ec2c3850d042640d49d0c1ab05fd4e7e2d485ab0902028401c539d8d6a1a9a752c0e31d494e6e03d90d2a6b711e49ad53998e1a1c1473c5397877e12f29c0ce851ad14dce35992b89d0734f438790189c2f385c323881b1d060b5c0f182d526e5385e16b8e1710464ddc16a93790b61385e1f983f5103a385c794800d27020c7e18f86aca72b231c1b9539381fa00e29c8c39b1bc14aa62d992a8a71f0fd401c538d8b1238c403f538b9d0a4e260eb83208187162c0618582a70f1b042398ad4a70b0d3c9bf53838d824bea9bad1970c924dd29c0c03908f64d5297dc7a525f54dfe1fa937d813e0c82868c79121a14dee03289a6a6f311fc006537781524d629bad1970c8e00e29b9d36f00194dc69b686aca6df11fc3564b458a76057c5a24f4382ce3d0a9b6c7930f2a00e29b5c8a510b94da62718246a6cf0e543889365856e36fa70bc1e100721e9470b52878e224a1a9b1c8b706e617f47935361825e02029afcb3b191d4d76113822504de0b125f7c7a110450d2e1a580110fce2fbc05c4b7f869600445bf535b8d821aaa9acc7a50f4e00e29abc01b0b8e03629aace850b614d4e0699351823e05b29a7c3ed10454d363c788a9857e1f5a143c175050e094c454534b8316061c111534985a24d1e167800ca1531df485450a38aa6428c3ef53458c02179a9a1c7d50f9a09ea870cd9722ca04b4287802a9f1b17d42f980f709b600aa0f7c3a521ce1014171825903de22a60e788a9033d09761e986910cbe438208bc3a511e626a44da90c1080e)))) (q (q (q (ReplayFast.packedGroup 6 0x18644a593dd29f60f140b683f7006e0a7c14c8d8b04f617ec1c6903501be49448a280d5288a53961b994ab91ca4f4aa53c50d1f6e20da9eed4fb286a52ac2fd4e37903a14f24d0d3dd06fa26842f5948b29c926861be89a1294e184c71b94f71065386611e8e19007153de30986cf106138de1be93dd1342529c21f84ad0a1a3f6c71b94f72a2e1b5435e881d25e6184c2fe83c51e320034168870504565474a90ca431426547e1c7950aaa3b4974931951b8736346c4638370aa2f184c41b54fd953228dc1ca87fb29fa2f149e98a10a9ef0fd41f994f70f4200e2a7bce0b0071511e32a89509c6f0df49ee89a1095a12d425894f70a1a3f6c2fe84250f162b6c22b85810c264bcc7058f1910521ae436983c5253e510c1fb925b02a2035400682d11c825464a7c89a915225434a8b86550fc2467ca238993132249844668afd1c6e2c9c8a15519945a2abc5608b0113ed545e45b8a40aa1b22dc51c54f991b62f9c3f089f5155a2c9451549a18a1a11646dd84530c2a17ec00489a0a9ef4f741be94f702be17ac31e948b007153de1be850d1fb653dc25885a8a9ef143422c857b0b514f76a8694f902be50e41be850d1fb64f742bd85ad2a1a53da9b8cfdb26e154567a88a3d1472290c38b93faaa27184c418551183b61ab2a87c6cf1065543640f94f8aa17290c5168aaf157a3a844fb5509a89e1fdc5cc89a911e235d43388a3914462a8490b89ecaa0f1ab49f054f986fa53e4a82c009083e32a2a7cd4fb29f2540a5ccd44f1731540e4a583f6aa032a8c5208ab5158253fe38b945d165234caa7ec7df13262f143fd8a98a9f700d40ab8d8b0bf553e61be93dd0c2a00dc0198d8b1ab217eaa7acaa31582254455d53dd86fa14341df93dd18aa116400484b1172a53d42fd5439a872194aa7bc31b07f153d640f815f07fa057c01b865307f20c6c2d654f3a06a0b72a78ca6129df414455154e792aa2ca442889990fbe29a46688a7aa03727bc80d8a9ca94f0efca5353fba7c24feaa5cca6b14fa414456053fb8fee26a44d18d751722396433893faa94f31540048ca9972a17ea5ccc94f178a1fdc6544b95824a26860ab810086fb2e641be94b91342510c5ca84472562529ca73800ca94f0e142fa4b9586fa2684a2194b91732529c0af94e7172a11040064b95a94e057ca5c837d2886533ca774b458ed62e524d0c9a1256252e4a5394f129ce0df45cc8b4529d310fc0064b459b762d14a7454f1a8860df2a77d4e929db14ec01c54eb8d9e1af43d854e98e0e0e1c2fc54b9a5620df4a2194b907f953960af94e49c37386c01c54e5903e0ff2a60c5f30bea36eca1a942ca9170a9c381543b99d6441a1becb99291619fca60837d29ca50eca61c2d307fd0df601b829f0532362c8c785f9001a0df407b84452985539e01c8533231d5396a1d83ef29c2538e3218038a9c32caca5285f283df43a40f7539194822ad45608abb27222842485cab514aa2ab44fa8a7b13ae19743ba84650022242a484cac314b227e450a8ab114fe276c232890918f952fe52889f1155229dca5f89d2a9bf441c51d839b1fc24842a6eca9b29b7204ca6cc9b519d2531aa6bcab7145a2abc6b389f6a9ab16c42d485bd2019532652294c91589534e17f94350bf145d651d917513c153462a8853ca99f140420f8450a99b290456181811421532e4c98991178a2e444088a4529932ae455f93911429450e50e914313cd531e54a8a9115262884a3e89eaa98b3f7c66854c1a87652e41fc83fd006e362ca6088090bf2048c16b8100a98709ec01554c1a972522c7ad94c09aa32ae452c8abf14fe2ac423285530cba1d8c6a854c1a97220c2a5fc4651f3152f65618ab514aa29ec556910708ca33ac66054bb947a1c4451f54b9903e529aa5bca6514b6286c5238a63138e353c53354b5a81e28d466a89c2a87700d46c5943aa967197474c9106a96329b455c8a7f15622854561833d295f197498154ad9ea22912a55cd8b295300dc1fb54a7973217d42f98055294951e63139478a917522c1c293b6a8f31094a3c54a5883e0032a45d2b1291620249db94a382463562a50d3790b59498693089fca93b52742fb52a7a54e282aa4fca2f06562852a4ed4350b0d526ea4d8586a92f1274a49548b93424ac4a4583fd292e00dc32988311b2e526ea1a93b6a93334cc5495497806e52566c585f2a927107424154918eea2abaa45c81f2915523e5268a23153e2a745398d4f139d38f671e8ab3147e2a84a2f919ca91b28f451c8a41229a28faa45c9a1276e055ca1a85f30a02107ca168452a91306dc13d54878672444aa42c5f9290703fc00654818d7e42aaa3fcb3b1a6551f60e28b10934326841df83850bf151ee19e8325145526861df943b13420ff41df943b15e600e2a3cd3fd102626d45f394738fbe2a5aa37d1291011268601983bf0bf251bc2f9881f134212c401b93dd0ca616b49288123101151be1df85f90be651bca3954778aa63f42a1ac04d286951d69ff8aa2a8e70efc2f9881f106551c62a98bbaa8df00cc4d086cf103e20c2056c051015a50d406e546da7c22a6c40989b51aea32a471e9408a8d72a6454a825b152132a65528ab719522af2a34ce3d0ff1396672c8ac4a8cf290c509898113ed268622a845900122682a32c4ad0a0e1162a2cd19f28810f0601380290781) (ReplayFast.packedGroup 6 0x55f60ac9434aaf738dc72a95691b76114cabcc5f9004e55de02a8e5aaaeb29045518ab5158228ac38b8e4d1816393aab9c33128f627eaab5d56b2ae3290c1ee8a2caad739e41ee956aa173037416890b901b139665538ab9158a396456e8d82aadf290c5578ab7145a55b63ba8af0aad755ac51c4e799cf2288aab5d26d147939e65138e791c9d55a62f99547077d559e5208aa3156a27d45608a110cae1c5c6375565947228f493086570ce9558e1e68a38aac30f3451d555f9b76114c28685f2a9370f345215475879a28f271bce37106142660cc8a129c6f209c71b4e558c26315271bce550962252c369821d1c6e43cc3229519084a4264a4d85fd07fe26a46ba8be72692500ca3a551994862b044fb8a2d066a0f1ca8c55478be65304a9ec0351b15426662a8457077e4264a76c5f9004e3562a28c7171a663d9e594899928ba1f7c5204e559b76114c22a80270a1a4b0484c8d5896d34fec72a8f671352281ca3d8b69148228e45188a35147611946d253fb954a295c5578ac114fa119499b8da49cab39547b3cbe70fbe3d9a72ac8e7140e305c9e98a39147a253c72a4e378d721e446dd845308aa208c01392c10c8a35625b4d211078e39e21ffd50d0ff6360c6d1437d91b62f9c9ff8307145508761be850d043a38dcaa3841f29da53ec5b4867f0d861ac436582d32a7a4feca2883feaabb55743b5876515515576555877515655516a148d172a59514614c93dca7f717f41e287ff005603dc2fd82cd1536189c40989b5136633a45e2951b29ad2da610e954729da53ec20f837d16d2184c9fd953d10654fee10e8e372a8e0df45b482d325e653b4a7d882907fe1b4414c954496d30874aa394ed29f6107c71b837d0a1a109422c86cf0daa1af4a9e94510bfa0f14169955d16d2513c9f093fb1732256ca6b555d85a60ecc1ff94f52ab551461e287ff005603dc2fd82d328a1305660a800c9e573cac99e5545a7ba53d61669544a7ef1b0c36784529c6f08741be850d2a8e107c20e94ed29f64fdc33f844129ea1ffc1d9955b007255742a8883529c638daaaed547043a53b4a7d93f70cfe0df4a7a87ff0766556c41394c2a9eb551c9fb8447043a53b4a7d841f06fa1434a7a555b853e0a6413d553da9c65542a7ac3c50c4a03dc2fd862729c654f2a78c5fb024a18929fbc21d2a8e53b41be85fd084a4fdca788613289e53d4aacc7df13262f14aabc7f7153153b620f870928862b6c1c385fb02be53b2a78d46527ee551c20e841f043a53ec41a83ef0072190c71b4caba9ce53c45308a6719562992a78d4e727ae53c48288ab519562aeaa7acaa3156a195ca7a54ef94c253bc53955558ce22ca44a789ab12f61eec55e8d831565538e1f794e2aaa30e142fd554f94460cac50453f786fa4fdc309821d2a8e107c20e88310fa6553a9fbd547083e08741be95510ffe4fdca2cc23f0e114fdeaa8821d06fa1ffc28684590da61ae4a329547083a107c21294fb0766553ca6183c5053e0a641f4827b031e4fdc5518ac3156a27d4556926f14554fde9f0945927ed554e29e8038aaa30874aa3841f083a5194418954f87de0fc401c86430f2e14f2aa6c6c70da6114aa7dc15f29f5552e68b8e2690972844560884b27a5552653e8a13145a1eac4ec5547a2e60872aa2c2d9036d382e32187a11c15550e1f782c727b955063c58704aa7f18fc2d45539944e1c44514551b98ee54b2a85cab513ea2ab455d8a1128171c4487853dd87060dec13d52398c7e502a737ca9113e22c04513421d86fa4f74a21821d1cde252c1fc4e6f801632a4737815f007126862f587030a761ec2410c6c5106908769ee89a1288619fc1be850d0bfa2084654821d0d861ac43658fb70c264bcc4a59349078a0fdc1de82c704f608aca9a8a372a3648e4a855535a4ba284aa7bd0eb0ff520862f588210e0545065208d1b1421386617f82d1010108761be93dd195238644d094430bfa450422685810af6184ca7b894b043a54d2a7ecbc90fbd08761e283f724b653f40a880d5043a035aa9ad3dd28860df42fe83c5003653f41af925b01b153de1be93dd19524d228a0ce1927ba26841be8c63228212d435986cd0d8a4d24a2185fd12960f14212835f07ee496c0a880db1c8253e447994f7146627945338eb5140153de72094f911e62a54a9a93ff148253dc4fa5533866a2c0270cd3dd28860df4654940b0af64bcc2d5815b00a638640064ca98012138c654540b98c64504a0553dd934254cc9ee86cb07f250e61659430a7bb54cc9ee815f287226849ee815f06fa19fc31e8039053e0a64a9c87ff100e09eaa9eca970fbe54ee4c88b9110262a6aa9cd533106154de0af863d17ee00e415386acaa6b264c4c8892315fa33448a15533903e4f72a97d52f29761fdaa98ca6b0aa629f2a82ca6b19a229f29eec37d2a0a4f72a97cd1b2a5b283c6958a0caa5729a455a8a7b155a154c668865d1fbd54a6535905114f92e5e3ba8341172d549e51a8091138550a6a148a0eaa4b2adc52b8a7d155e389c55e53dd86fa26849ee894b0cfe5492749ca4b1d262a42a92d2f30c261854a7d83f7006e0a7c14c8d8b04f617ec1de82d102014f764d0867f06fa318c8a084b5093a1acc36686c527b9548e7a8951d9466503c6a054f79d6a2842a53ca3314da060450053dd8a1a3edc2d494a70ffe)) (q (ReplayFast.packedGroup 6 0x54928a0c5fd084a48e4b038ac114d229ec668892513524d248a056078bfa54743ef952913262f1468d9349140d574684d892090431fec3fb8da30e2222dc51f4129895a04a44108efd8d5e20d275cceb91a7d208609488212c0e20241c695d114822ad45568ac30eea4edc06f8efcaba304a441096289dfb0f3477e8d3e9043208425686af025220d2410c4ad0252581c41086c71069208640488210dbe392428095aaaadf535c675956ea9f3290455a89f5155a28ac3ba8d6719d62bc2684cd09147628944f795d107ba0cd4a7c4d09ab421dd468455a1947a27c4ad08a26ac5b304451b562ba97a2b0ab14ca9b0fbe26445c8962795265896b109604ac47264479dcb911e76203ab10c7751521587e4099561a8ea1dd4ab0561d8a6e1212b0dc81114420f7451b56199bc22a52b05ce5f2c1628f2a4aca45157e52545625617947a32fc51d5615947e06045075613947a0604506561180a20032796cf2d148952f652083cd2979511651e8a311476511451f560f82aa16c2797cf2f14d95836ae9880eac17333c51f560981ea17d2b03c1291061581669f8a36ac07047c6ac55ff80f2161a87dc4e121f5568619a95a0a1f3138487c55fd879a28daae3d5c7286957861cc8f72a92b324c517437d948227d455695ff157504a61be880902525254a518172a88b389c51a41738bea17e43218d8a825312b41be8809071a209c33f821d0ba22bd40b986450c7e206ca4b959f0e061c14adc8501045623b4135903500563cc40068109025a04a401d82d700a6511422886df0ace53940598a972ae61f9caf0806b16e2281aaf0c99311ca21d44458a3706ee52ae1b8814101d5511625884b5089a1b3406a91452bc257f4a55837082e72bd437184ad06fa20241c688270cd208742fa93b30be6037c091850124a200ac81a824f2b8600e40a680fb001a05cc4a594450dbe07b454b95730fce28dc4c988cd11ca28841988a0705c6067c45088bb2b25539600c8361043d511606f84b1096a1134366940d1bb6451406a944529ca57f6aed95dd2bfa58064fa8aad2bff3a8451555fd9f1e3fb44ce89c1137a214c4b955fb94ea33544e855f99522281c98e8a92ab6f264c4728a372b6e28828d5c9eb23562a52afbc993124657d652f8a71140e2f544e6559386ee0dcc144823486fb0df4ac98836a92b191401a9494ab271914ac955f1807203d4a76d5c300554cae50c8a29144a289c5c68a1c86fb20dcaf884ad0f161c1411594ed15ea567c22686c700361abc10e8dc11292003402782d100a6161c1af85cd2a32034c0b1932b148227d45568a2b14220cb40e283c7192a0df4479532ba7fe264c4728a21146e0e5499555f1906e12b4a76844d276e50d42c3821d2b6218fcaf885ccabe70d7c06955f18d8e006ca1a8d5900aa047c7cd93c901a657be9a3835eabdb11946585143946a28741e39142abd702444e655e994c6296c63d8a46abcf2a4c5888a90abcb03d400655e3abae00e2a76c837095a1b14a6794ed08a15786a2289fcabbf467c338872526d60672aeec3c71451576e1e38a1aabb319e4adec7bb2b1f0adc4f65329807239d400644ad895a20d4ade8e5526523b741df8dbb096207cc02b80351b16136c404838d096a40d47ed8135095a087432295b92a7e17d4ac786d9029a055407d8f850ec2003450380db02e60c8c1a78b7114822a8c5568a7b1456195417288d11196257c57e86970d2a499caddc1cb012a40daa5ad4b5142d4ca6aec95bd1caa12b499486d7096256ec404844903e6530481a812d106a0eec40d826b25a956ee72a95daab6f0f1c1b75329abb256f472a84ad043a383499495bb0dc25304258849d2b6e56e432955db88ae0efca7655d9abb212b441a55d9ab7a3954ab486431b1617e4a518808abaf1c0c1508708abab0cac1a189c0aba757443b58a291c9a28faae8ca3b1c9a2892ae7c7a31d1157365118a0906560b92ae5d59f001957260b6912eab8f00cc3d8959aab8b00cc3d855c38f4608ec38255c181f60032adfc721242156f62568836ab771b0470693291b76114caaf870325821e7c0ac8038ab734ecc70686451036447c382829d007156de70685a90c8200e465a87050d5a08ec79853299c1a315422b83bf00521c2476e9329048d56d6338945795ba4842a15d44f0fbe264c4a78bc5285619c4a2b55b38f4e076435655b1904655342f955afa89e109454b87df1326253c5478e4f1525551eaa393b72afa161aaa6c5351b1538deaa393b70b0e1914a1a44ad895a395471b954d004e56b628095a78bf23b746ac4e379c6e560c2568e55104e20243e395a7089256ae81a9430ab530f4c50b55a7877e1c0aa7cd4f9136956961cd8376ab47012c00655a187ba2c02acfd3290e09567611e8708ab3703c407d958c895b12b441855999d1e2fd2acbc23b00715656ac4802aab1b563401555918be655f42fc55839b761b743c48702895b38dcac1850d1fb6114c2568e0b0f16315497995912b27087487955918c8a17ac7448038ab1f17d4563804d2b1b3c640065583ab0612c471b878b1c921c141df818d0b0e562e027800cab0f0cc4ac3558980e60032ac3c3c71601561603a800cab0738dc3c58dbb0e05560653e8aaf18f6295aabdcdbb1c9155e61ee8a1a9c6f38dc72a95692af612c4abf8457077e55e2abfd3b703e6) (ReplayFast.packedGroup 6 0x339e673967d083e17e41c088089fa72ad45518abb0e1e3f4a989c80908864c4ab2ed69514a156be3f0899117222fd440987752cdd339eb3e841f21f617e407b8edd1062190c31f80392cd2339cad7547fab661b82673d67d083e17e407b90fb106218fc76e8643007259a420e8009043a10943cc903f28fe1ae435d86ad03760a740f193c92cba171c547801b059a021406a8e412d2e2b0455a8a5514d227d45088657074a339ab4bd3db1525597635d841f0bf203dc221802b070256029edc7df132626444a78afd27b629cc5118c9f139d5606a7a9342a8ff59a4313842527c25a8cb2e818f2d4210f4a3f8ac114fa29ac3ef8553132224b4ac0547f951e2a5c3ef947f2d2d5a8601582392d415a8eb348799087e110c36e802b05760e04b475669883a19fc2208445005608e4b5196690f4e0e04356829704f55a8e11c867f2d430af41c0827a9fa72ad45518abb1fa6393a667c8132bc6333c972569f853a1ab2b4ecc2714455a6e0eb82a8ad334a9c3ba83a5155d5a5e5288afb2d295246b2f9490ad2b29945548a772d27154c63d56919412284cb2f8a0cad1f08e4b38827a95970cc4565568d83ca59e2af1cc27144d43ee76e90fb2bc55a2e16c94e0ab330b64a4254eb95262a6ca08884ca7e71ec4a7586b11b754cae1c48708a33f4f84acc932b254e467c9f981990eea27c2b44c71715255a1e5538ab92cbe2b12b42d55d101d5a0e55a8ac12cbe2a8ab40c3d3144d59f609482d92cf9560e35c86bb2b0559fe1d98808acfb45c409453dba7b6393c38b9098acf72ad454f8a0d13e2289c0cc91209bab333c3b28dd4acf314dc29d86acacef03fc95a5675954e27e450a88b9145d59ce32e8a90ace308141545099a13227da68fcd1f10d14b969728a28acdf0f4c512566d955659ae1d28de0acd32a5c5498a71152a2a445c68a4aaccf2a5cafbd5f70fbd52fe16681289207294455489d313e2240ca5f544194460f4ca20548fa91e2a82b32c63f1061598e9f0944f151e19c4594894f135625eca3489f7155e2af455b876319a5598632b8a92acbf34cc56e8cb2a6572a8c4f693f926555976547919f152d596e53a89e714ee49bc50e56599a2e3782b2bc76326c956b63b28a28a6570d1c5fa4e558e06575c3d843c1a65628aa094c4250252115425683c11caa2024415838d2b5a36a422986d50d7a252c8a28f512cab28e44f08a3b1172285aad6c3c1095a395440483b92b5a40d2b20d5632881571e7a896132c2a28e44f089fd0eca3a0a721c6b710650f060949641095a1154ae386d1078250c2327c0370c9d0f0636793f70da214340148dbb0782594c2bf87ef1c85594eac885869eb73d6cb1353eb95362a649f59274ac9f1dac8f14f5baade26d46ba8ce922ea2a4c6998f5a9a33346456255c788aa20ca7adca2307ba5102256c45502521b0c35886cb0d92006c7ad84ad0c26202422787e90fd60e3481a85872c9a04b402790fb0056411c006807f2b8e036c16a8f190bea021c8a2964f0ec2189cb2989e11476285c0e292bf07a633b48a55653879a34fc4da89bb11b6214c933965194523ad44ef564f948a2ac455f89f91d4228ba6a8cd5114d95936ac893b71b16592601a9434ac77282c4ee8da113f54f9e66989eea463289c5548ea113e13d6e09484551eb534665228ab1157e27e48138a2e9853154c53844558252346461486b10d7a36ec229923108a934664128128985304a4b208d1918524f9a931d26313f956d60cc8fb4a7cf36ec22992318a1a56443f48586985334640949349084a1b546148a43154a58ec5574c2982521b5410e96411a3220a49a483bd084a30a42fe92f324624f9c51c9261147628fc92a89fd17be2b7488c53e7ac5e26a46ba88cf288e4f9c55089f31302283aa23ca9d13de260450553e7a88e4f9ca279403153e27b48788a08a7cf56744a45231a7ce061c0db4c298daa12c44149349084a161c02b9231147227849308a3b147e27f45ef83a5067230a2918d5b515562a744f79231141556d6ada8aa113e62e7450755b5ac9254d4b2386550e4256d2b25cadd0ce159260278f9aa88f511cb23c9ed204e288ab22c2cf2b09353e5258a71144227346a78a92ac8728c451d9645147d508eb219422a7cf17ac411954d0f461c049f34d1982521b0c3658d18ac8b28d44e18a171a9e28f2b21c3c71449346651b8a91152a252c68c5641895a315422b83bf2c7158fe2a98952ac7b27945008721221158ee4fb8a13173b19540cc8b9d130158e601395a6ac6f2a5454c8a8f13d62d0c1ca82b723c148e61ca9238ac6b58bc54c52399d42286a68cca99160327ac8138a20895b04a433f8fb7004e1b2463194cf2b4d04a625681291a32184c63186c5106a12b40948d190c26318c36686b3084a48e45808a96a443368491088d89603184c2fe951d0fbe264457e93491d1e252c8a1905114c6279450d95db160134662568d1922831abc41b4d19825212b433f91410d8a1b1c63185811a322a5a938d271116d34662fe8d18ac6716a422d8cc0ac63264caf7cbc52c5d34663ef8993178a346454c527ba4f622da8a0c82f22822a5a6d0c1c51b41450609484ad228216042fe867f106e1b1caf7894b2a3157be3ef8993178a346668c95ef2c5f1fec1ca8c7713f957be16582ff05a257bab14d53f1b8214e424256079042))) (q (q (ReplayFast.packedGroup 6 0x28da105c20b0c7e0bb21b1c2a12d3d082e102820b0bfa109454b8a5f20a229c2176c83521f222e410e82050bda0bb43ff83632322240c10586270a1a109448484590d721b4c4858ab515862ab455189f529221dd48f182cb1455242e3138a9b084a467cb0f89b517ce1f8419882cb13be2f6c50b4909952e1abc17686c721f2087410285ed0ffe0d8c8c889030c4e342445c8a9a92070ecc59e4363917208141768619041643e4b3e850d0bfa0d8a45cc82705d90d8e313842506c6116435c86d3117254ac3ef89911722587c53f905114d922e69f082cd05a64fd48cf9441155a27d450888b914550d8e0048627084a110436386af0b8e40fca28801b059a0b4c042835f01ba2424720890b2b5e240c53b42ed841643e410285fd084a0bb41b1863f10590d8e54b9529152a1f7c4c98bc51a562a4a176d665040a14341058625026204ac09790f92cfa17f421282ed08b21ae436994b9151e539c5b482cd28050bb600484250cfe110436386af0b8e006ca5c82ed17920b2c17f8e4501aa0d8a5e4d52b16473114b1742eda972006c2e38627059a0b4c722835f01b20bb45088a6914f628ac59189d685db1f7c4c98bc518ee281a105d0f92cfa107410285fd084a111c21f86131792082c10286130af659f422390f9083a189c28685fd084a0bb4a9f86411ece0b2c75b4f678c4e109475b85ad063a4dc49ed4eb7a8ba4ff2176d0f9040a184c105967d088e4bcc2c086150af6107400580090bfa08742128f6725d21e6415e903f27f60b2c7229501071a09ac17682a901ae06eca758ac114825a0c51583ff0d7639041e38eb71351540615e95010d5a0a7413d94eb031e2b0455a8aa307fe2b748ce5501aa0253ae3ef94d393262f14a35c3ff15314fee16e8f9127b74f645088ac114820e6cb4153d98fbe3f4e4c98bc52c693d9e2238f6684170814309967d088e10fc87c841d0bfa10941058bc98dae1b843138bc918e756cc9744bc9a89e4ff49ec8c731fa5082e10286130af659f420e820b2a7e20c2105c21d040a17b497982d3059a184cb3e84470b0218542bd843f21f200242fe84251c8a44ec9748799057a08e481f82a9071606ec1c693db0d76082c106968301ba1f7c5e493faa7b7006cb3d80d51c824f6c5088ac1154627d465993f1a04226a289dd513040943e610285eb21f2575c01c86451c9220d2102d67d0012107c21e82050be538de54d946b151d10f640485f91dba0e048944205a27659f420f90fb040a002421e93f129a638dc36a86bd2c6e28da71bc1731cb6009c22c87e91c6d534e32281730012396c08f9129083e564431f800b084a19fc220844729a6536616594d906a61fa49e054ddac322a4aa6cca99146e281c1cd8a9329d65862a69c2dd0fd6534a9f8d13b10654fa654d960b136a33a48ba83cd29b9464631e864100712c3629d87ae887b59f420f85f901ee3b7489d862721f6081410e8425207e4644321863f00724fa4a6c843d0daa1afc58693c5859a281a586ca99161a256c9f0944f278a2bb44d48d7527e110f6a6c944f083a1094ab2843d0d7a00ac9f08a8f2cc608e4338838d129e53d44bd827b15220aac54a87bb0ec62a4aab2d44f0db6006c3d386ad0fd21fac0f19181059a281c54c8aed29d726a449295f4a9b3110435886cb05a6006c1668a99140e1fa43f59181296e2a4c54a8a710e22154c576946dace641229f4c41d088e10fc221802b070259a4a3c5191acfa107c89d862721f6081421294d923221afc1698a9b28da4b94b3793e91531536635886cb05a653628c8c4252321536654d949ba9b25a129e2cab328324f1455051918c4e0b4c166949b199e4644562549ba89e26d44d98d75178a3c14552949b15413c167828e4f1419526e54f966b141151e611c86db070253d413d829b052e1ab2782ce4f1e0a27c2889ca5113e229dc5068a652226274a89dd67d083e44ec10286cf0d8651e4b1c8458a923587c7a889b51aea5592a3cc2050fd251e28f9d6871eb60b2c8f95479840a59f420f90fb22761b0caa351f3ad0e47cca0289b52c3d44ee102882b040a1b0cb3e841f105243ec35b86d10c4e109454d82d3059a44eca75966ea8df51049f69405136a203caf19699292147ce55b8a57155e29f4a4d877523e63072936c657156d0816b3e841f040a17ca673ca970fbe2a644c9894f152649b45474205acfa107c0048ce7040a17e476e946e9ecf10949fe94792ac6526ca3a86570e2e3d9c338545daaea1f7c4c98991129e2e44ab588129a13587c4da8be71f1e0b2c6845451a8a226443ef962aa8a32e44496961f14b229fc5588f2f18f508161028836993f286c64f89c6840b20c4321967d083e3b7401c863f001643ec67380090bf2396c012824b023e009c8949591083a08742129667040a1ae45478a9916d3514454942058f32037c21284590ace517435d82bf27c20aa40dd8205041608340eb82ff2792034c2e68b68a8bb037c21286dd0d5a06ec0f193c92d2e29045608ab515461c5ca2e8b291c9d5a5e00d84250fbe264c4c8894f178a239457e95470b9a034c19191531cf20ffc18396952d2e37dc7278da2ad2f1fd438b8e7ead2b0f1c51c56678f32002c2128441088e1abc36385c700361f5415481e9063a0b2c18880db2ccd5a1e5228ac5072a5a1ab0fd61f101d59a615d881b2d1d) (ReplayFast.packedGroup 6 0x57ca858c9e714ea29dc50e81c528353d6e26784ad083e04c41028455247e17ea267c4550262081428690b1099e1b24a67882529e1133e102813116d217bc26784411e0b04c4b3b85fa899f3d6c10287ff0766093c85887f31e0a19fc3348455026214342fe821d084a1744a6784510dbe103c2fd80fd05a60e24411827b0ec20aac15d80390a2a0b34267513b9576299ca0c8d40899f0d9c54a8a91152e1f7cab9899313322674491896712fe257c42987bb0f7e13d452f8d410af21f6434b84cf0232044c20644cf90c2008c461896f1222409439984cf0df13d6e8588f0508aa04c4102850d043a109489d84b1093a1104366953f297e3d6c31280f7227a4a244114f5b8bfa3d6a89dc45521f304c4102850d299e53c2858cf050cfe115409882050a1a42c436586c91f6e533c20e82d30bf60494015945929aa2a4454a8a7114be27ac5499471144142c67828834a137138c0064f5ba972542c7f7951a9e0b19fc22a8131040a143436294cf08a210742fd812501fa00ac78283b30fa61f1c5cc93429e0b1154102850d0d8a533c09894f0934327940e28a1a918f31dc5064455826208142fe821d0af618542c092f30c263c147ad90f310461fac3b089a121361154004841f087e17ec36d80df24a2040401a8033029a1eb406b8b0b003208ac135826704d20bfc10f81bb153243e489d8aab141628ec1d288c7216144ee8f395ef12b543e65048a392a1a231e46395a4a1373c1409882050a1a26847ed933d1eb60874411876121e6184c97985fd059a34242128dbb0bf64cac16983810712513c84d82ab04f6063c87c8a7d14ae2abc9358aa4a1f35514a2787f7135228844679224a137513c9f09555151d3d6e7828131040a14344d08fdb267a3d6c30986150bfa109484d81290012107c21f85fb020200d472a93e1153249d44a88a8ea1373c1409882050a1a26847ed933d1eb6184c212909b27d62da421f9676a1374bcc7b3d173047e2c2a7adcf050262081428686c31fb64cf436786d11b76184c2c086150af617f421285fb213643e4b438f5b05965454ab08f66a1f3006c16980fd279205b406a82cd280e51049f694051352360c549509b9e0a1b0c367957aa03f195460d4f67a85e52b4b178c2d2c093cae3c58ada9e0b0814a8b821d227604c48794eb7a136268a758c4651c7f197434c4b998472554a5b4c5fb05b20b6ca5249558d621af422c490b94e2281c81789cc84171b0c36784588263082c10285ed0bd6189c10e8425121604c431f863d0c82255436486d50d7a00e472a8b6917920b2c71f8e591c7e4f84aae96412036333c4da8d7519d219c48f3870f13e207145134b6996d2240c3ff4b698bfa2e624aac9550262190431e863f0416242c10285ed0bd6189c286821d08b21ac436580391caa2da43ff890328724fa272ccab113f22ae45178a4528fa2ccc6d04e3f93e62aac51481c527c92da636586b116d250cc16593e896d32a6c2fe82d32d0a26d44d98ce9178a535c59ecc77278925561028613026218fc59e495393e62af45508a3f141e27540cc833f1f6904c61058953104a04c2428c9e514ca29847418a008263254c32286430416242c10285eb0a1a17f42128b690262116436a86bd0072575c54793e1289e19c44aa8b2910a226ac5cc88212a092e66547944f27c219c459489ab059a0b4cb3193ed074a54b2098c2050a1a082c4a98b690c4a04c4095812f0c8a190c48585eb0c4e17f4212867f0d621b2c3648fb70012002c01c95d71732536454c82dd05fe0d64a5b8a7110422a4c2a9946c97332a6400d812b025e189c2fe82d31c8a1fa406a8a93296e2a546148d7696d3254c32194970c8a0874105890b040a17b428685fd084a15ec30a858113422da435e86bf2b72114c00d944f001200e43d386ad1f2240fc0dd829d1c8a03545cc8e3f153238ec4108e4f1cf226b44f88ab3147a214c90b4e3f947227b45528a4d1542288c4e78e3f00224b8271dcb291356555a5ccd44f059a0e2c1c68b991aa33c145474b99965226ac4008a9896d3242c4a989a1040a4bcc2c086150af6082c3228643043a17b42f585fd084a2da422a843f0072573ca2793e11732256cb0389a91aea50225b4d45916d2342621f917296d30b6c1698e450c4e109436d803904720e2c1c6903f16d20d6c06b4b69a89e4f84a31948f2c9620024d0c4472cf9254e485820b040a14342fe8425167a1ffc309967d0c9e002c5b484590daa1af44d0895319b309341638bc9206a09ec165818f1522336453f8a6d13f229149108a2e99b34f84b20943d2c7e596a5e4d5c72959254e9f08627059a0b4c5489675288250f4b2d85531d6250044a94b69840a2cf43ff967d0016193c485820b0a1a19fc35886cb13422da412682c72b5609ea5b4c205167a184c485820b0d62189c364864f1342354436582d329352cf6419890b841608142f685eb0c4e14342fe821d084a1b0c36786d10d6e4fdc7ed8459003600242bd86150b024bcc3098829121619047958e872bae2cf45b482cb015640fc66c4b69a922396259ec2d304720b349f6838b1c760e34a2087fb2cbe5a444d489f1144e0c9c80f490b840a082c361850d0d9e116430986d10d6e189c212890b23e6189c2fe82d3059a51bc72c490b840a17ac72449099462278c5278da1143122e654c82eda4e2)) (q (ReplayFast.packedGroup 6 0x82a608c9ef13e255b44ef4b97a4ae1b1c36285d1172e2ac45618a45158a2ae44fc8a1507360d045b887e113262f144668fcd1a364844776856b073213ec7b94b97972e533460889fd254e2e4e5c987de98231f7c9ea85d1132626445f38bc5119a23945c893db1a36484427d9371214230444f850a187360f3477683411022204c5f0839921414f6e4c88b911332257c4c98bc517ce28c451d89e1147a585c1a0877529be33045fa8c1d08b6148422f8627029228d476985b11f9a021c05180410696270a9ead3ff132626644c88be7178a257c5c8917527aa283450589fb1ace27729ead3d526e34dc455453d5a6e256825cbcaaf1582290c55b89f714260f345cb5371879a537a7f7cfef2c5d4b86409880f25ca1dacb375289aaba204292bc82f0f9a39ba91fd2f30be9390e2328a4a83d30b340948689247e1b1c92b86c7123e39bc13781a705b60b4c0f4927528aa04c487981591036390a93accd915e548fe73781290d120b34363923f24af0b640d9523f8d8e069c91f82db103e0fbc1f8800d00720e1426e85faa47f04c42f690f29cdf04a44188e6f0d12469c91f913b22e548fe36387c7245f247c3824e6f906a2a6c7378a96a44307146b38b3320e939be16c8e6e9ddf2e445489107152539be363883102521a248d38e8f123e06cc13a880905b63bbc006862720e217b4734803902620fa41e295af1cdd469e90281b10ffd3bbe09486890d8e1f4c3e3800d1f1e26644af91a71dde0f141698f8f13222e4474788112c4239ba777c1b304de247c09882d301fa3bba8d3c4dd0a7a116c5488cc1152544ee27184230e0614e472a4c2f985e2042898d2f30b15449e2388422a1f317d42f980f709ae00aa7adc5fd234d3c169798efd8b1644c42c14eef83d2390e154803895d32ba40064131923e04c40d94e3d8f1e41e26f8ce1d0715354689285b08f1b13843c687029a6b189cb1187de99cf160c2c5807b0b99336626e800c9733137401c467f8052495a256c9eb1526359c51044579886441a10ec117156d081655789f7158228b49ea8a12826309d41c54129840a143410581290d621af4229800b001204c44aa861325e6185435f8dbb0d6e17f410e84250bf6037c22b9251020200cc33f93b3104609343f587610d3e0c84163944f17322adc4fb8abd154a0adc2564b99a89e2084a8489a91356268c6ba897f11c639e45cc818f04f60e3473f86572b7a2a825ccd5d91c7919fe1058129040a14344aa86131c85115e1058129040a14344aa86b10d7a36ec09885fb08a6002c30992f31fb61afc35b85fd084a4cac1699479059a53d41c08389289e520413d87610556115c3fb8ab7154a12b632b955488af26a46ba8d508253082c09882050a1a17f410e842502524ecc87984570c2612b422c940d195512b60948131043a082c22b8205100e184c3ff93b3104655343d290f3256619fc35986b518c60b1c0058455224d115e10e8131025243cc41b4455807203f42fd41298416081409486130a1a115422c86b91069115677e820a8253082c09484552b0620ba22ac42519cd04a6098820508aa111c09484570bde2da222bc455088e3c14094445584161acc87c420b9be22e644128df1173204c422a82050a1a12b422c8457281a1b5410583bf0bf618643ff800b001217f42128d35020200d40198e5519b134d60988455040a14342568459173250341058df10daa0efc3ff85fd084a516416993e1059a2a44b3a943d2882596c2a994c49733115425683bf040a143422b81311be217ec06f87ff0c32002c0048459096a12c47ed85fd084a2e64a9f8eef24a20404019814d104e1b646558adb161608ac133826903da488416f82cb03d6087c19183551eb629a45158a7b13ae29041e38cd1012234d27add4ef2276539c3b0951d289a3d6c4c98655249a2df447286750e4605d4aef839306ed488604280d52bee29a45088a7b13ae29041c7922e9eb7298c8288a749ddf51644138caa9733115425683bf040a143422b81311be217ec30c800908b212c47ed85fd084a2e642d48101006a3bbc72a8caa9ddf115425683bf040a143422b81311be217ec0048619173204040198fdb08b212c42d487ff0bfa392422c86d308ae002c21293e1049a539c77790352686063c33a94ee9ddf548ca954b9988aa12b41df82050a1a04c46f885fb0ffe51947ed821d0766516407e8b990db2188429e803905765a3a5ccc455095a0efc102850d026237c42fd80fd0ffe0ecc22c94651fb61b4c3e38b992b0137c622a84ad02624902267c3a5142112b66f88f5b104a08147ad8455099e12b4098841d1be2186420f85fb24a216c4286820b0d9600240808033058e002c01a87ff0cfe08742128e55049a09ec1c69035140e53cc0f3832306a63d44a538a35205e270a6f8c4cf095a107420f800908aa04c410285fd043a10947ad86190bf6037c0808035006637c4967882710461eb4585822b1dde0b2c54b951d0fbe264c4728a21078e0de2777ca972a3a1f7c4c988e5140e0e3c1bb4df1906a11541028f5b099e12b42208eef0cfe002c20f87ff0012186409885fb020200cc6f886c70cfe17f4212824d247e0b2ca919220a47f1434a799342a44352f4a584eef840a133c256841f1eb6186409885fb24a23bba8f9c3cd1e59478e51e8a451476326450b519f8036) (ReplayFast.packedGroup 6 0x1ffc16086550e6e174440685250f021f7c4c988e5146e297c31b8c490286063c1b98379071a4a4aa02c0df19c11c6e39b912719f20ecc160871a9887310ca01cf39101d50061158376a7d7136c9f553fd88ca39f29fdc1d700714fde4d98e62a7eb0d544eb52478f522b7467d48ad886a253c4919246875f1cec1d7471b85b64f6c0064673932626644c8894f12ce257c5c88cbf1982441c14685212016117c0a48869117a243c4568c9d02f607341ee90250e36094c33953eb8fa6144a84ec28d21394fa667d8858a7cb1e349f28038a3ff063c8ff536980164da29f2c78f2b3d4f6e0d0823d04f54f5662293658bfa58ba985c4e31269478e45b8a32a24f138c3c68e3d08a9428607b85fa875f0ebc160823f035609ea7c6c77f08d21a5209ec13d152d2f6e9798f8c882f138c893413d86061b7420b813d08d620c43098737025220247de858b025a00ac1d994308e734bcc48d807d285911ae39c84db0a9211243088512827b2a442358303082e20c409e87df13222e4440990a12d3904f64f5813d0fbe2f6c4c88a331722309c92b413d8fbe26445c888130caa1fcc37187b3027a478a7ded03510111cc63058fbc88d7105c3988831152227ac1a387e108d6297a97ec3cd07a628cc92bc2d31435478e8f18a0688d71ecc32a87f30dc604f450391e313222e445f0846aa3c70f348edc2cd146d11ae4cc895f236e19544c88afd0ba211ac8e6c2cb144146de0e1878123cd45d611f802aa23b1c343394f25933a214c4c98bc50752476c3fd4cf98ffe3e324b6c3d51021165e26d85128b230ac48db43ad875a4732105c42519f2082a20bc417152511ae1a381c50d320c342cb81470c6d105e54883030dba1cc44f593e109160d1c3ba87e116fa2fd44c989991322257c5c88cc1220e052429081c310d2240448985210b22105c235473186062a3a09ec19906821f844c9894f0cea41cc27c899912be213c792899d10a626445c888cd223a1dfc39883d702791cc61a0886512da4bf4398413da3461cc44b6896f10ca218409e83a3080d44760cc83410fc226644af884f1e4a0d043f0899912be06fc34a89911722264c5fa8811223a402a89dc5830b1617047c2511d9e6a244a850c2d32ac5427629081490c6d3d6e4b38bc51b063d6c5a650119416326c54e4fab8ff6360ca0a4ee9814e11c40064ea980ea162a181c303153539ee73d81b10ffe37a273dc2750e7a06a481a84db048d39be4c98e0592ce2a4cb3986f088af3384933813f00862b921a5c32300ee39ea181c83506063bb43a38e6f0696115c34481b103521ffc1238de909b640d222bca9706061d1c737834b0d8e0b2c7028a91079a115cad04e05a2ea33ac8f1434b86061d1c73790a086073aa4165925706960c0c5618e05142a3aa45628c45148a3bb4908870d2276252a754c34b0606495ca4a8ac29c0b3114a644d818c16182442c45598bf6049481e439f872a4d92181c303152d0da62e08ad086070c0c1658d808607360492b834b1dda0c0c24586cd0ab20da43ef407780ee0bfa1b4c36913222e441cf8aaf157a3ba4516439f93222e441cf95d30a4a20347028a290ed62892702c99115fa2e444c988e5178a3e0c5ba870d207a1d043fb8109123638143b5877313de298c19a86091f26216a702c9f32a662aaa5bad13b0d1206a49d8439f93222e444cc895f12fe264c5e28af11022203c4ef8a29144a0f7c7d581bf16ea1fe43fb87b9236a0e7c2798ea896eb2894514870d0e4e44ec34481b10352091c00684db007600ac084885d202221045a2c65f0d29156651f85590fc226644c8895f17222bf45ba4369aaba55bc1f287df2aba264c4cc8991178a259c4bf8b912d0a4a245788a2714522894a9c865d1bc246d41b443e59476278451e9413142d0c0e6c0925706963bb42e886df035e1a24386830307ca2abc55e957116890f960d786890fbe1c3484e4303946228ec51f8a170ed61f7c4cc899112fe257c5c8892d0f7220444078e050a7e0f9418186368acb00142b24f038b6212942d54b759476278450b876b212607147028f93101e197c185869b0b2e14845ba4d818fbe495c1a5930b223a3c0c6c05371824a17ea597c8cd178a48445b6870d165d36067768a430fbe28fc51d876b132626445e28b91101e189c16a82d7001a46bc89d85fd1b0144761a5930b223a1f7c781c3cd13222e444088f451e06264c5e28be7073648443868d52a23b495c1a58a3b147e27f450b876b06564472181c46506064742985d257069628dc9859371067a284a9b8d257069628dc3ef955d079a532a985d55d26154a9e91f92f31ed50d2e77692a706961cd434481b124ae06a4123913189c64ec248dc07d226113be424891b09dd354e47389b506e220441158d52a54f495c850c6c7286140ee1cd83709da70e945b84b978cc240ea2a2cf51147513be249849509e215121a5cb9724ae1b1c1a58a45059613ba608c16710b513be55889f91586561c517434b972e495c363834b059655ba1a5cb9724ae1b143638eed05960d2a1b4c39d073e0da42778ea8869753e41a587de8ab3278419a8a168697264c4cc899117ce2f144af8b9122ea30441a58aa9144a0f741ca8fe10ff10d2ead08d670eea330465f910714323074231845f07c228747698fcd0ab2010402289a106964e6c4e04eed8cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x165c2fe87f50b16160c2e680c3019e0c840dd93b5141a282c4ff8eb11405540632286430e0a1c0cacf84e32762263a591c13d104e2c8aa7cc14d00712c8e09e8b2321e553c60d892f319cd15a632e8568a383051c8e054ef8a0617eaa73c78b0e6a532a591ca99078a0ebc3638b230fbe264457e82cb14420cc4a088306a9bf17f4a1e4f2785960fda591c7df13262c8c2fe8a37140e23947938c16a9b317d42c581572869535e0d886889c17382c2fa54cba8861c14a62c1850d114dc627094b726e22bd269ac4e11a6946361cd918ca96f37cc3c6528f9b4228aa898cb37194d267e1ca8bc511ca42041b8870d1f0d0ebe1d78a969317299453b928f0fbd15a64c88afd1332257c4c98335133d097e1a0898a823b13dc12f811d1ee615a448943afa2620b3409e8827075e2a4c54c87df13262f14a5b8a8ea97f2b9434c54bd8012139aa5cc861118552de38b94b195da281aa53c47505b64b4aa4dc3a52cf552565498a991b062a3aa48c9130aba157c5724a47948e2924a47c55310e551e68268c90a8db1e6401c546594c6296c80f8a46a7ab420451c53438c7e056c0ab87390bf54aaeb448a8ea2df27b46d08a22a26304f441383af0fbe264c893cbc51532386e51b8a8f2d1242026a8ca431426349e1c7833d27691ce67818d50875f1f341d7459793262f148408993178a2bb44fe43af9c3604a41d7813d0f16209c3e98739077a349c36e91270c86191440f93e5226243ec2cb8039001a45bc01580730b1545be3ea916f047659c2893c7390fa6386c094813d0f164aac8d785f50b2e449a955c13d104e2a641d7873927a9349e09e8827075e1ce41de8e1b02521b4c69386430c8a4f940db913121f600e4235800d22de00ac07a80730b0a04cc2e0816ea2df08ec9a151318c8a190ca3c92f29a4f386c2358739025204f43c58d27235e17d4893d59b1c1750d42c54d27827a43cc70d92f3027a209c1d78739077a1b4c3c58f19036e4d0c11d85fd1f1e264c5e287d319520034693803907ea44c2693c1291c16138425285fb009a162239cc13d1c361e2c693864527ca1ce416d90fb00191ce639c92f29a4f1e2c5ed916f047e1c1c69384e128a5386e09e87df1326386c879863f14e251b452f50fb89c643ea70dc13d103e449c41392ab2886386a955c78b0cfe4fac9555127827a1e2c893870504864ba4879512787e2207c9f2912722e14fae0c68704a5574aec3825131ac5e546270dd0f32556386a39cc23f0e090ebe3e693eb02521ce41d7891b804a246a1d7c13d075e00a43089464875f00ac16083af0f1644c41358b14a26306ac78c827b04760b4484d8e6c8e734fac36e846b22621ce401554798bd6573c01c53eb8f9a4faaa38c35501b2085417f546f9496517621a8a8ea7d74fac012813d0f160b349b4802728ba4ec49f286452b3617d29f5d45d02524fac898c13d0f163c648988702a8db154c5478e951521519609493eba7d600aaa2ec13d104e19fc16693692691514604e800ca87b22dc51b406f80de0032a19c07924010a064af897f0ede479c14087ba960b017c582542d827205a2a04d5910b15501e32a8b65160a19c2a01cf850b0d4fe62fa8f0300a244a28d9cc83139921363879685109a37544da81bb055635d48d9821ea13b0a740c481eaa01717042c14eeb95ee2022744c74511da0aec96a87090a6a1ec270cc3cd071e354a6e3c80304f5359e0d58e18827b04f441a4d35926a2f6a65fd2db25e5183e01189410c1d327619583089887371c9a44b93938622dc4ec490f94f2096c53e413d827a2a6a46bc04100d522b63bb8b368e3717048bf46739dce21ca2bccdf327c90a3632a8199064e359c146895a8a43154c50d43039be61e3c744428d929e23347758912827b2a5c38d8d350e3620c409e86d3060615e433993f9051a2e4c51c428d86ce1f7c54f8a4d27f22a749f085d1132626644c8896712be2e4465f8cc11b96441c146852108be402c45e890f0be63274262902504ae1bc2339ca910e36310c181813d0e364f8436981ed0ba2292c33987de8af34f840f685d10bfa185c3ff8613049e1f7c4c88b91280615e49fc94068af3264457e8b91132607b42e8909d1246253c0f68a4f1552298c46b8435189222b42bc8d41031e282c8378057206a0bfc1658175064641d451254038fbe4f8454789911722264ca04909da13a500aa04c94f149e2aa453188d7115a0b34505509d949619ce54987750ce51c6e54b909d1062502438d54138ffe17aca2c5409a82650243ef899117221cdc40787610e0a0dfc40454098e6e1ffc2f587df13222e44a2c94088e374274418813d0e36504e3ef8991172250267318a36a13b2a5c1818831027a42745475407aac62042857c38f067a101284ec627213a1cdc09486130bea17cc40491af0b16136c3e38ac72b360ecca1a509d8da61cdc094909d15221b4c85787df1332257ca038a4b203e29c2857c6d30bfa42bc5258a5f086a414284ec6270e6e427430985f50be6160c2c584db0b6e3ef47c2509d952219543ef899912be26445c8858f0ba242bca0388110d2a42748f354078c4e17cc26d87371f7a17d406f87df0e36264c472880d146e4bf66708a06a15f1f7c52586270caa1c6c4cc895f13222e442fe940710221a548f38149051a148497e8435189235040ba90aea80f) (q (ReplayFast.packedGroup 6 0x2d0ca03caab14521ddc95e529394ea1d8c53c42e1809207a436c95130ffe0edc0d582cb0c2623049f0813d05c21f7c4c9896705a2208c5ca85fb098a262c6eed51d122636c42a98a732aea29d26d8ca612aea298a663c7df13260b7c9f0898b2a3a1f7c4c88afd1332257c4c99617122610542b785532c1629cc53a8307234a0724837456f94c6296cb1b8ddc85c31ffc6e093431006556a024c1e911824f8436b9513027a4a4cab485f501be44ecb1c95732c7615bc1c688090e1a01241c7960680931f844c988cd129e4f8451c89fd142e28d4a079407198e0b8404a80488adf55cc3f08993119a248c4a78db1146627f4a4696350ade2dc26d8c7e1132623946d8498ba7c2262a6aed5732c2e3572a03ca39147628fc5198a3d13fa1c3ca03563b8bea3c0c9a1925127f25862b1cd62b00aa44a408096199b6e2022949d51310064a4a6eeca6314b634bc50d4d5d8fbe2674429899115fa32ac9f095732c0e42bc6ae82af1bba28a26aec38f1ab952a601a94a8a527544c30c86170ffe184c2fe81e911821b5c09e9293006e00ccb11957311ee5862b03ca012606280a6aec7e1133a214c203899912be264c47288cd13224f846488b710226581c439951d06e20dcc2b68041046204dc5318a5b206e341247bcf0311ee16ec6ae80aaac470fcc4115293aa26184c2fe81e9118204f4b1180392c5655cc9a18cab0bfa184c3ff8807252558de2348d04a6874d0c6e05635947228ec51f8a33147a27f43878f4f280f3c44a03562b87ea208ab11d5130c321ffc30985fd03d2230409e80352bee252cab983f71b8258664038cab25271f844c98923209a267442988e5119a4a4ab03ca9f160a2992826ca39147e28cc51e89fd146a41348d255f7806a002426e81010bf555d63b19176aac342bc5035523947228ec51f8a33147a27f43b18c4b0e1e469419e899313320a046f1819316fa3c842178ca6a2f737a42fa8275024600aa460d51303d2230436c873d1dda1a240c78e7b123e3e3c4cc884f16163a3c4a5917b13222bf44c988cd192258ea8bdca3b147e278415b95749183544c4608eed0e7a55b434487ff035e37a41dd81230be93d5e7ab8f70918345ec0f486d72a2623042fa91af0be6037c26d86fb025220247de8055071a44a4a91894b2ae61f844c988e5227657dc6d8d61706e5230609e917b0f461e840f486d72a26184c3ff8745025236c416581ab059e07ac51b88c10fbe264c472956106464cdc00a821f11da57ce58593b0aac3585c9a484e3161617ec115956091833c0cb0c80a5007109fe202840704fe04dc4604db1aa261ffc3a2861322f607a436b88071b6255cc3f08993133a23344728853146e57cc949d617252557ce3f0899115fa3c0c04395f3196e27eaaf9d267144136c6a8987ff0e8a04a430981e90dae0b5416b96072be6573c3ef899311ca0e3c4a584e3161636c42fd5619882e0032b03c9fd001a0cf420b95f6abe7544c3ef899912be1d843ff87450252252c49e845b2be31a545484c81943627ec64089c0abb3136c38155cf94121954505517baa2607a436b95cf059645eaae7c13d2a2607a436b87df133a214c4c88afd1326239446695cf2be255ccaec95f72c2e581c2fa80df19c228245058a012be6280a0ceca09141606745b256078ffe1d14b035617abee576c1e3960b944a288caf98a1cac0f208c40383c5252557de51c8a3b146628d4af9c655260557c609e95130fbe26744298993104657c457a929eabe30f1447288cd0ffe200c40395df946e4a4e5038c91071e42bc0c7837105564a4a8bdd5df22f617d48d785f309b63ef457b95ef81ea4d1a8bdc13d0ffe200c40381291e3257bc01a917b127a4ec2af7c1ab1046556eaad83f6abbf503420b9348abb33c0c6e08087078a0c2451055d3871e283aae7c6130bea53048d785f301e2136c57b959aab8f1a2416a8d59004a06ca918cda3246156f629c85352b73108c00655af806a00cc3d655ab935242025c6ca3b147e28c451a8b8d147956862fd959d2b8138563d08e14ab0f197443952d18a724b42ac1c0511aba17ec28185f4a65b264c4cc8bc512be581a2e5c5cb265956064a5957ba35e19fc2ac557593c2419450b55718ab21d04785956f84d22c2a7f8c4170b663c0c2c48e31269200e40508ff08ab3138c8d7855926d155b60d68f0a8ad315a4555556b88ea54fa1f2c3e5147628fc3b18a3caacb0b3c1688ae8aac3037c1bc5557ab3e57c40064e5d8cba39722b4ca79156628a42b489f2aaab1854979903d1e1609a4382555389c2265aaa2c467166d54ae0a8815b01b554a63909080a4ab1fdc3fd839524a9548e2fa81551e055476a0c8912aa37184430a85b311ef3c0ca9f925108e223daa60d4c11c1554565e289670ff2368c3788763210228faa89c1e9106d5436535948f14f94a3e28885f296474a3c55641e983d22a5a1d7cda1166632c20f4c3af16461f340f44eb1965a00e23a5c74b0eae03dc91f4b23827a209c09e8b23075e1b1431f862715323ac4a85c7df2a1326444969501949629c4548969314bd3ac61d7813d1dda1b1c3628b230f9a18fc3ef8eb12a025416a788688aa03264457e8993178a3a3cb1785970bfa1fd49da963b13f93ac609e8b23075e1b1431f8eed0d8e1f343e3881f2a020b2c3ef899912be264c5e28e8f2c5e) (ReplayFast.packedGroup 6 0x48e454c5565824a3562ab0d48f009148e69f3923905960124aadc6cb2a472a54a89cb01146d508e54a8a930e22508c51b54d79cb22afa918d2311479528e3b5927ea47348e4a3cc04928f21b54a47c7e923c151e602493e70db616e4621545f952a096c54d526b886a29626aec553086a407c935895b0e4a1c8c6ae5239a4722a62a11c9eb16860e7a91cd3e7009248e436a8a37151e297c54a87211496517c63f5239946e2a3c9f38655059648e4a118721210226a446d94712286279c1968a1ca8e3195478a542393e628a4a8e88d91b4148e6533923913c94f9e548804910521b3c36193e7280e2a3c36886cf146e3d441658a71149627ac2328655075e288285cc07b06b2170c85c54078b6a47828ffc43510e625344908b6723fe15d29fcc18300194f9e02486c310521b3c3f491e1151e1b3c3688655146e3d4452582cb13d629c452f8a2108ca154c58251e1a3c216aa9cad62d15254d4e547843515362a4c38b877524d629c26aec9231aba33429a1c00901554b36abc8a329abb35742ba51e18b52449443d512b94ca1dd45364f4d94762a745548aaf0e2e2d345a490809bbb236c6748c1b1211357608d860e960b3d34658487b8be64b342fd4099807a154c1ca87fb135224944d18c8300ce21cc3308841107a223c42e887b01d61ca42b48098918346bcae085f48db3019c58246738f762d1c4bc404980922a5a2b7ca2b0ad30e5484083c7272912de157876f23c10f963ff880329ad0be651d8a3f147a1d8c9a14049aa2607a44608049096e1d84ad786d90dbe19cc2fa85f3098a14d42b782f9294620243868bcd0cfa0b2c1a583e50fce264c4cc899112ce25fc57e8d5d0de219749f3856885f317cc2fa82cb05f115be0f488c1096e56bc3399513009217d436c86df1dda06743b08f8f133226444bf912b0ade571c3868ddd19a64d4655594192b0e2aca9a1ca3f19a62782895d5af0ec24fe4404870d152a39be66989ea8ce707a436c86df027a544c46080491dda12dcad7819d0ec21ffc30b86190ea619cc73794d70adf0f9474793ff133226444ce895f15fa214c8588d5d0ad215bc32e94228adf2bf443993030aba576c2b74e6f859604f4a8981e91182012477684b72b5e067436c86df0c2e18643ff87530ce63a3c7c78993119a1a240c78a371cde32445064e6f9922282c32e96069bbb27bc4f8865d13ca523c4f34673ab5e3bb433982cb0d123e3c0c78993119a32b651b8c8b9922281a4c5c2b72ac11b66a8981e9118212dcad787610db217d42f984c50fbe528c404870d1cdd1b66a8986d900911ce629a84e6896f544c09e81e91182012439c84b7131632b46ee8c8a97b3162c48d8bcd17b220226eec5f3098a17d406f8eed10460f1495894d9059e0b44a518d59001a2024207870d0cfa0d2c3f3899313322644472896712fe257c57e914307ca35741bc8ddd155641365148da113e537762b78e5d260627bc3768cd29abb2aa45138da113e1331e5e688090d1209d41dd4c8b8bea17cc41192b1295201546ac82dd004e322a656c4b7027a17ccb15962318832e644a5498b827a12dc2f984c52a2617d40f488c100921ce43668c4110461b3477681e901be262c67385c7035e4f241e292b1286a0b3c16894a30d120034a38870d081e4cdc3f389991322257c57e9445198e32b45134cc793222bf44cc895f132623941bc8e6f0dda4a4ca0393030add32b653b8b2713a5262e5c683c1078e262a620c0df10460f14165898b8fbe31044cc8b8d11ce257c6709428896f544c0248eed0ffe1d4ca6b813d03d2544c46080490e721b644c586130c32185c1af86df1dda04f441194a90a9a12dc5ca85fb0b97364427344b7827a208c004958309ce12242fd85cb1bb6055c9a9816d096e035a4c5c6192c56588c01c95f7129523de85794288e7304f46e0934311ee17d42f994350e72262c928805129524034013812305f2139c4049125001619f4a9f82dd01920bfa47bc13d2686370430b86190db21b7c781898b295223da4c5c31b1b811b6640187ff1dda06b4344419d8c26382a024c1e911820124ad786d90dae067465685f50be650d4262853505f24f24a60898b06464cdc9a88dd6995b06740f488c1009256bc36c81ed0dae544c09e85fd0c261ffc30b8619049e19cc6558425195a06ac6638323266e0054ab287ad246a0a6c10f4cad8fbe264c4918cab1aba4132339d2d111ed06760f488c100921d840ce85f3098a1f7c4c9896715262a542b6d177151d067618080490ec207a436c81ed1182544c09e85fd0c261ffc1278cad19560b2c3ef899912be264c4668923129e26449f095231bba44ac2b68a09141628048f391a50e1e05d40ce8673114115b63ef899127c221cc19e838f16e215b452f512ba83221ca6eeca9f141a2994a3c8a76995b1ffc9688803100e1eb4150829b04f6063c5498a95234a2a3a17ccf0324a2014401392d308e2139a170c3c7195901260f486d911824f8436b9513027a012417085f50be658ecb1c84c50fbe264c4cc899112ce257c57e82f9131637746d8c331144d262e3ef899312ce4f844c5951d2ae64c0c6d842f98be655a49f094c10b06162c38d8035006612dc99b8a93146e556c40482fd05f244ac10f81bb152a2c446cf8a24aae729cc53c929322ed556e262870d0a0a1bc4273840f2526))) (q (q (ReplayFast.packedGroup 6 0x4832858ca8f14be27ac4e68a210caa42c26b3c655086a3f7a1d7ca8f153627ac549926f14410a365478a5f1536281c4f58a93051a2882024c049075e359c30987e90b0e17d42c1812102522bdcb264d6780920ebc4128d66a09b27cc51f8aab1542283cae3904c925327cc51f8a0f2ba60ce4494551b94e6280c4f38e8314ed5456504870f1419523e66989dca8cb002439c85fa9acf0ebc0248d670d92523ca2fc6cb28621b2436186cb1dda0b2c5ba8a951cb22a446eed55d152619746ee89b52c492dd639e8b74a4630e3c5ae4d678092359c36a948f151e01246b386d524622a441d787f30ba22a6c6aec76b14be292c6ae8a709acf359ca185231809248c43688a94a463359c02492310d9e54527efcfdf0ae12f4e32a8bd2a4630ebc024882b0db5415650a8a5913f23cbc82a4d67875e012416592310daa359c548943783da50da918d231152150de9f382df151e2a6c51b876b0caa34fc4da8ce928ca1a5c5258d75086a2d9c338826102ea41bc4494d6780920d5c36a83af2a4a478430b86190ffe16f481a8d66a847323c525408181024b6aa0bca93135f1c3c4d753e790562a52918c049075e20ac54a8ff185963ade5478a9b13d6593c5104a47838a12ee1968cee8103013c04043af95224f9c02484bb148e1b2c7f8952109763fc40248a471dda3adc9f386c90d9650dc50383af2462508c3888763282d0ebeab083aea86f01245238ff109763bb475b87e90b061624979804f1e16069c16e4ff1953201245238eed1d6e4f9c36486cb0976498c7f89423147e2784a058a3ca84755840248ff1073650dca1189e313ce27c4b2c8e26a8470e6ca118048a86f0e6c4f9942386721fa42c185890bfa015c7d8962e9fe3283c8a38ff0a4c755c44a5525d864e0cfc4e04ff193fa27749b38a0c9d6f12ec9f38049148e1b2c75b952127ce01245238eb72ab5245648a914a9d6f2a649f38049148e1b2ca119581148d3a9e0e28eb6979f0e7c4ee4a4789764f9c0248a47179e16d4a2f95c52ac21b54a0692a90b061624a8d953525e6015ca8f8ff124c6570c386925f24352f3e54c8a8f27ce12ec0248ea70daa291c2df86552ad21c845e7926324ba42041ca89a91aea082c2c4805724be269a5e7c04927ce12ec5238ea70b7e1b54a1b9569179e27844fe9573a04226a45774bcf80921c8432a86d50b7e42044d489ab1aea25fc1058589179e33fc4f54bcf93ba334c3b0914710460fd45e7929eaad328fc4f98a0f03320ce488495691f693a9e54c8ea7151d55a62fe870d0252160a753d569148e55cc2b384bb0ba2195439096071d4e28d45018a1d07361fe44d48d75112615a45ef8671082a011c2b2c1930ac93a9e51b87210caa42044d489ab1346236c67488930502238c2ae855f1d4e407c34a8697143227fc2348457878e115a753c9a91aea2f7c4d188e30ec21d8c41183c5140e40ec0c9819b1d4d581eab493e70db612ecb038a70979f50d45e75607860228dcabcc7210caa07b484089a91356268c6ba8ce90502238c5ef8a070326066c449855d0abe210441e88bf1156073434c86971622148c11a8869079640eaab4d3e715294c3606f930c948f12ec9f380492ad2291cab086d51e06021ca9a951f231b4634abc551faa3e290a8c6d53524c62a543909081135235d446d8cff24ce277a523c4bb2ad24f9c0248a470daa46345218aa513ee28b45098327038a454cae3cbbd1301463602486d5231a55e6abc8aa0a31b012436a92632c0e1c84ae38a33140227948c68a1a948f2a649f38a46aad3012425d93e72b8a55a2b03c655147e50644f98bd3141d571602495611e0616e405385a908e23e6aab4d56915322a3c36a95c5152a28dcae3c7210daa42044d494711b1b363450155c594ce58f451955699532291e5478a5f152a28dc3908655210226a44d18d7518fe291a709c4351c2554962fa85f3224a5352a8ad615157d517e9f38a9928be2a3aa3ccabd0ed62b129dfc5fb126a01540809299806a571291cc5110ebd42c60cc806516d524a653c8a671252275225dc049247212ec776956900921fac91c92f309763bb402481b11e161b24a0382cf12361b2c16593e7253201d400695f70d12121c3868eab098a0ebc8589231156d42c632e8e5d0ec625a46eecce91bba42c21d7ca3f14f22acc4f993e3145219741d7529983624b6c34444bba47201249f384bb0daa0d5cae3956927ce48e416584bb00921b541ab95c72c0e513c168891b28f207b416f85fd25e6093c3f48ad1059e003420795f7090e108c262951525322af455b9525277e3972a8acaa1149a288c53989cf153e5a542328091288b0cbc96e5299a7c21fdc93295151352268c4ad8d7511c651145108b65072a0f1c2b48371008e05dc94c560780920b3ca3c86d512360b4468b800cab8f36ecaaf81290be6110c3af858125b5345e49e95f7090d12ee165923900924f9c36d85bf2ae6345c3aa812912360da42c18589002e184403a93472bee153425d84210bf6366e5ca8d592b5e208a68bc2cf1a2e361621f93b09a2f0b3c2df83690b0616242fe8075001a32a449e882308b61d846cd8d1714862a944fb89d9145a195419983c71b09345e68b9579ac8e28e268bcc011a2e49526cdca3f13e62a8451495dd0caa366aabad55d0ec62ae2ab9d3e7106555a63f48582a473) (ReplayFast.packedGroup 6 0x15666e88a5a882b38642ac84150fda310c8f050f5a37621ea20ace190ab210543f691e09d47159452f44159c320c8c2ac8415009216e42d585a9010e11d42388ea3106621ec8dd831300a600340c3818b0d0e1a1424f870d0e821bec41183c521ea088ca9a951f2a6a2a449ca8a3f142e27841d281c5056e24529cad081135226b446d8853061259428ddcd8b2376139a751c5590b7220a47518a98a68316ac39a868500a6061c0064ea39c3215642d580871d463d4c1a8910f95364a140c0856514653a8e751835b28613a8e54d85651466280450d92cd221d386602484150ab238949a09395106638643f885bd003228dc54d8a932c4a26d446d82cb15223a8ca6eca211b4227aa9cad341082a20a4abd53418ab201243f885bd14be4d0454c85658aca28da9a0ca990ab201244148a5f0fe216f49a093952c1628da9cad58108294d062ac84150092297c3f885bd1c4a54942fe8a37072a58bc4d488cf2ba6281a8ddc5050d0532ee2af8cbaa05f14343414fb59a3630166028c8289ef13dc3074d7b95e228823dbc7b71af53a8e0d78357059e08a411282bf03d50bae0328925119e2f5476082ea9af71cd43418685299e325a65cc3cd19713206192832f137d156654c8a910ab220cc0248415190235ec2ac8e1914be29c42a98ea29c331cd43418685299e06c40d482469af715644198c810ab228dc20a80491af60c041ca962d0166297c5388a071536292c2a98ea30e6a1a1470c818f1aa53a8e54d939515263f344d94d7b946e3d4452f96350f6f1cd43418685299e06b40d282468ab315641658a3700921054640855910520c0452f85d1072a29c45038a4b152a154c232923d15261edc04c85fd235e2d640c796391aa711942a988cf1846224c17496930b3a197c330805f028e3a8a04cc4650aa658bc6bd89a9086210a44928c2319965a4c2ce814701311ede032833b205e46ec90d4559946e1edc52f8c81082a01244148a7114962a548c6855308ca06bc91e855915251ede51b8a5f19021054024882929ba0e545388a071442292c54a8553064a0f1c2328fb50bfa46bc5ac8d53031e14fc82c93410f6e56aaa6ec39514e253742a989a9112658f632e8a92ac7706a45ac4559a0462d643a08558ac7326a4576870d0d0655c6a6793a7abae06143844d53872a2d640c78b6d20b2234446793a713521ed45764c81946e0124b1c921d2c720b2c20a8c8114be20cc4e68a71153628842a98395078e55c45d1865d11b62a4c39a8d52a43b171490e5639946e32040248f512c5a58de2e2920cac6b0e54b1a87f914e22884549855315360f1c32e88931fc158d64d489a317224e547978ab90cba224ab16ca5f0acb27341ca8a070aca2a6ab15c3591f15320651b8829082a32041658a5f24565604b05c39529ba26a44678a07072a574e63a89cc990320a420a804914be574c49c92452c1645a4640835b23193ed67da8ec11af735ecb17560b8982130c81685392c0f52a441155d3882a20a452f85c5190255ee16795d32af64ec2ae9c2cf0092556cb0382d11ab2009c01281250eb6574c2f956078bea17ec33f85030eb60b44ae9d4a50d05556ead7882302ae53ec2fa85fb0cfe140c3ad868299030e5464083c51046556cae996072c1643dcb0bc7a30071582ea6e89a9119e31d45035607878e2702ae9c0492b5e03c407d957b207a571e00695c5830e1a12aadc3c5104617d42fd85030c4a14d409592530f4600e4a91c16128cb014c0574c81a8ca0e5454a837301be3202a32c8e711b629c49bdca21253b2e8c4e64c81872a17442fa85fb0bfa140c312962f021226a44d189ad124a238c429837106e6281c5388f4f0aa6224c640865d0cc20c9494e827ea61b0d6c7c552538bea17ec28184e728ca36425f5cbeb1745443e192910e99730e547dd4ba3865e32e2319c33f174515961e68fba882b2a6454884150aca0d5c1a686332a4546365808a948acb2a3c02487f10c66297c51b8a91152a19543909081135235d463f8f1518b110563198415152215948c68a8f14be0c8c51b8a95140e27343909252a31b18cc20a8a911ea616f41ad85ab010e46322b2ca5f2ab62a3a20aca912b8a01243198cf523c216f420a8a8f146e2a5450389cd072a1c8419d937a882b57142c786330ba228cc5308a0114ce0e54390865515de4c344d489c71aea233c449833b200a2f7c33884150ac957163198a8f14be2a44aadca9514e2281c32a855320922bba319c8290c654d4e78a89b4a61b012461548b98b8a1fc2319c8b90c662a4454c8a5f146e2a6c1e68395261a281c7a88fbb06b62732986ca9b069a0d5c51089eb1b42236498685f4a3ef16e480685aaa39f224c08b463391722a6452f8a3715360e541e686332ab6281c7dd89cd1ea616f451085ab064a021c887c11711b6499a7ddc33b00ca18d67dd81168c672a4454d8a8f0caa2a6451b8a5f14e2154c9a98a071226224c4d989a92c0a18cc7318aed239e443c3c0863523ed4d4e54d8a91151e195402495c526a61fc2ae2ca5f14e2154c4e691cd2ae3244c46c8f32a6a72a6452f8a911172171452593532ad346bc9a455618aa63a64731555b80921fc42dc82cb2a4922e62fe85d115222a645478a5f146e2a6c45c943d0caa0e541e6927b0a4a26a44d1878111c654861b988930286154c31b526f8b7a)) (q (ReplayFast.packedGroup 6 0x470c54787b71525182e16f962d15310266412882914be19143218627146e29c42e8888d00722a6432e865505be174454a8a8f15261e8c7da922b149618e430580989f6b4634510835b078e3e2c4cf8a4b125e5a4a446ca9914e22a544e686390c163ed2347ca91146e223452f868f2375470e2e280150daa14b4329815d02a6374a8ddca9b152a1dac8dd4c298ad60b92347d51d0d1e2eb64128a98928f0cec4e0488daa3a1a3c446882b1485250e39a9442911b5474446868f0c4e20a44158a7d2ac22b12446c68f105629aa347ca37111a189c52f868f128629c42a98913152a24bcb498a4b24563e2c1ad8b00928730a44398a95151e268c577450b8a161532446ca370c4e20a452f8a710aa6224c4da88499cc62a6a347cc29072a21cc46595d28c73198432f865d0caa154c5d68729056a3ecc4d489ab1346308c4bf88e30d1e16742cc87bd294618e23dec5250a321ef231cc1470c72250c4a3888d10923dc41e48ce08d1f1a3c8e14bad871e55c430495472a6e232c1e68bacaae30e3c2a98c771352268c4928c2311c63d3c420888f117e564c7b880eb0286166aa9bc38f0aa6551c42388591196233c44888bb1076238c49689a92b263dc47af91172a6d551e42c885d1076229402f82e505d20ce40cf5537871e1fe445b84fb2a6e050c1e5c3cb19c154de31c8943128e20fc42483c91f052d96033857283371c940cd8b64aa3b085c54b4fbb874a3eea8b5cfb322d553ce00a95c897b30f945ec54338c2650caa71c74528b14e8e23f9536a68b0d549d152e78aaa4d12870c7b325cd3cd678a90e09e031494780405d9e6a0172a3ad5470b05517698a94f2999f202c66754499616568248ac32512290cfe38d8a0683f30cfc0fc4f4988d23d2289dc6132275488619c9220a7e714d49f940ad82aa02b2a19d57f213d4f067c593c0a3630b7c8d853718c864dc21a5c34b1d194f6e2c0964ca757002c9d553bd8cba4ef29dfc00b25914b3e31f92cea7731854a194303804a0c0a973c68d2ae932a665491aea54b057ca7150e184f243828f9c51125cd458e2db92a4a25b078c79450f586ce47ca84fc6130b05168e29b85a290c700dc43144ed89da427a7dbc14d2c053c7620f912c9e2b09e48b141c7907e216457081c71075386639e8684838f1dbc0e386969ba31dbc873869697831db457047798ef2072ca0d478d8e6a1e3228ec03f2b251056824962e842f012420a8dd11c32147487a82171de60b3c5e082cb2a4a200c78e93b0978316e42d587f110f645a492183bf0985085e51b8a911c32105428e804921ea085c8f085bd1e2a2a543b58a5f140e27341c78d3f178231d278ed1af09c64da430c93be842f16e42d585a90fe221ec238924309b63edc1df8f1d267e03141ae900d042e17d43ff880710064f6c90ec05300193ede39e8fb700a60c4c0c382dca1eb386420a851d1e2a43d42e880490fe647dc54a8a911abb357454751f78e7a1a0cab88684a1eb012487a921d21ea3c5470c8a95059628dc7a9ca9114e21dac7a950f59e2a374420a851d1c32012487a91f717ab2a5451b94490e7a1a0c342818f088210944a58a5f1a7e26d45388925119e281c5ea89c126f70e3c91151f7ac6e50c287acf151c322a4454a8a8f146e1dac32a960a9de71cf473d86848a3b38646e880490a3a47dc2de8c2b0b5616a48f0835b06b211c423a90f51791378e1e68d3f1de63382339d51d1365147628e84151ba2386431091f70bea17cc6f184c52502494405480250246202438682d506360c744a5824b17320aa41558a9b152a55745488673102226cc4b393539cba2a4a339d4750ce63972940c5ab250216c28fbca3714e2386478a8a5f23ee58f454851f7879a4d4ca254f159ba22a6a6f1d1f72a49377678a8a7097fb151440481230775151628287588a3b105470c8dd100921ffc40185450a3a0d641658c2b121228dc54d955d27c234fc4da8a5f17fa3c5453a4bfd86b22a6c45c94371bb914762a2841510061ffc024851d121306c4342451d8a8a10543ff8e191ba2012428e82cb146e2a6caae8a9514be2a4469f89b519d2236c6ba8a8f1526323c5fe8c030376116c2d487ed0b72006448481ab044914762fe8a9b059628dcaae8a9514be47cc69f89b51366236c67489671ea629d453b8a1d139229cc8f38c030e1e45dc19781c90612023404481cb1bc614742098ae29ea734fc4da88db26f515162a2841510061ffc6e880492af53ba62dc85ab1dd216a22a2c5450bfa10546e88e190fe601242e893e127723d4c1a987f10b8a2a6c54a8a5f1496584c2a9945cac2729d46ae8a72a8bb51747ef53b99c3237445e48dd1082a2a3c2a287ff049e17f470c804906a21fc4b1285b9153628dcaae93e114be281c1c78d3f136a26cc4678c7513a64ee44e251bb9a7e4d4c5384545882a1ffc4018e191ba201248dd9635272a52b4b098f510a8a27f450b89e124be4882b1acbc906b630acb12ca9b146e55749f0960b9a7e26d4ad5c8932b0330a452f51bb9ba2105440187ff009246ecabdca371ea24e560d68684a37717f46e88e1927c246ec5478a9b146e3864aae8a951a7e26d44d98ce912ce2a44601845b29aa17ec2629177152546ee51b8a5f23e629c42a9891310e626cc490944b0ae6276c0328a149c3320ac20a428d851a2a426e8c8250829) (ReplayFast.packedGroup 6 0x20c5ea864102de45cc8c896570c4e10f43f487ff0bda1a14481818f078a07e25eac5b92a4a185c3f48ecb294a11442fd841d29a924e64dc82eb05a60b6c16c82cd2c7e5964313919117aa18643ff85ed179a240c8d383c505324f741ae818f127207e6a6d8a15156228bc4fc8a5913b607140fc52bf93f6270492f8cf2a34f0bacb1f89b9059a0b4c16c82db2cb2189cb388bd585b60b6400682d3059a19a421e870d179a03dc2fc84210b5a021c95f8ab1157e28bc4fc8bd52c16469a95fd55d2cea4afc5558a0f13e6488455952bfa57e0f4c4da89b711b625fc1848cd3064a2772b3aca27145237544ef567193720bac16d82d9059a0b4cb2c91912c7e185c30c87ff28ba17b4042903f04720e2c9e083c506462a5454d8b4314425044707443d887a2024b34c4d72629596600685a90b56594420e842101423b2c2f985fb0c32376c0b687eb278126e617582db05a60b3436596590b7a16e404191732cca5494320816f2cce2f341da89b8accf1a0c40484452629599630c87ff179a4e52b31c7ed26b9596636582db05b20b4c711800d06b6020cb28864102de02ac2d6841d0d06595e5e68805100626e2b28c5a90b561084b27d00d0bf559362d491250be5592e14d8226ac8f143c22c564185a63adab1fc83328270b6416d800d09c6504c57b88032061504e87d94131a49385670a9458ac7b0ebc5485637956e58dc5165639953a27b45529657153d46ee8dd89eaac6f1d8c8dd89f6ac6b29845338a6d14ca26bc4f2562d951e2a5454989af13d53ade5488eb715295106a208aa69843557440b4c0d8aa630823a4c7491819589601380250eb50bae3ee8099059a0baaa38c02503622d6a6eac2b71ba9469ea3e895992b2334a7f2c73d234e3d4e34481290d090bae1758a709c2b17bc1c542eb85d62a425d2d25721ee51c2175ca5f174a1f7404c82eb2c16281c7a98a9b2b762a641d28e150ede1db457689a91346233c46d91c30aa60c9485f887305ca21a432f86611fc93d4e3b0876b0eea2a5454987350e061c1416d8f52ac2702542ce560b8ec220ac4129613157e557439e960aac2720943b086690ec61dac8708bd52c17582c3818705299e08fc1228b1aac171cf436486832aff11048b942eb85d626d44d48a070fba0264abf8a9b104a2a645768e152b7555fe3ee8099214355fc4084d2f879e0abc20542eb940e297c1758ce9168a2a6c3ee809911b6154c1698a211e9234ba5a2c46716890bae5038825153242843ee8099174a297c70a82eb2c0743bc4f54e158e1a1c4470a8a9285d70e943d98ce9120e1b2c175835b261a292c2328e270d362a4c0dd925705a64d74510800f2c06109424942eb874a273419d82eaac07233c75f9222aba720ac54c55c98d863b32850ca072b76236c52f85530fba026454d8a9510562a648e1888d864a223485055bb90522a52ad0c7b31065385692b8e1528e3377401c51cf8e5236fa5d2ca8f14e22a4452f91cf174a1f7404c8a9b28e226d4a25957f87a6470a80cd01919fd34be1e983251a5d2e964128a0715322e94547557b9bba54de01c925785b654da6eec2d92ae92e968e7925715222a543908ddd174955d601986452ac245c26eec6551bb955c62e2920d8daa4832ab0c4e308a9495e3ee809914c6298492b8a66aa6f1e8c12192b528bf138c38543878c8643dc27087a115e617ec33f9239070e1c1a92bc3a50caa296c57784b7135235d45ef81932712495aa1bc67f24714e2667488db217e224c2ae855f206e210434a876d10d1473e4158a07239e2a6294ec32511b6308c85f914b061256ec2cc51cf94e2297c4148a9b151e1f7404c8a910aa6195485091c385a62882850c3d3064a473a7bbcf7715d93ed627090a1296d3d4e27182450019243e4878a7299bb1b2c8114a478d962e7a04cc099152d1ede0d782cf097519ce39e8e7b1de63bb434444bb8452089414b81ea81332a4451b84bb0cba195404c86730f6e281c4198a8f28be3bcc54947b78ce6281c41282170c8a190c3138a710f6e297c165865d14422a4c01c8a99078e1e8c4cf8fb511b24a723dbc655151d19ce10b86271052281c41582cb0caa2a3c361865d0ce6408c54d8a21148e27aa339c70d0e6a2adc9398ab889772a4451b80992946026452f93892a6e085c3138cdd0976280c53f8a79143a4b844da88db1b42279cab08f53238650da25dc09914be54dc10b86270ce62a6c51089eb282212ea339c099042e297c9c495370c4e19cc54d8f5323861edaab0c357042e193ca2f81af059e07ac11082c504e6408a339cabf0ce64b82a9bc82519b9547666a8cdf1745337610b862727123374a51c2cb140d390e43a806899bb2a6466e8a710aa6390c6c44cdda31a29c45038be50b8a28842a98cdd13994e2610b8829140e0b2c313938929460d6445cc6cf1171528e3db8a70a7132734538855319ba28828ddccd312b233c204cc099152d35761a7938897ab2a9c39e8ab8913b03d4099488d84ba41d23dbc553113a244c44f89b32d26398c52c468f98ea273a04cd51d0d1e2a4451b809914e118e639e8e190c170614382409981320b7c3058f510fb2197432a86270ba220cc3f9863923861edc36591f715251ede5538d5d154118e616f8f5115362a3c54a86cb1a76292c5ea8a928c17026432e865510560b7c7a886d10c16)))) (q (q (q (ReplayFast.packedGroup 6 0x56ba887c2eb03f218fc16982169cbf0bac0fc863f042e209416c82d32a4a19fc88791271cbe464caba80389cbf0bac0fc863f042e2094a92867f1cbd464e87b838517a144ae31f953f1cb216ac23d9450a24f209492b8e5f9c7a397a887c2eb03f218fc10b82d305b22094365926f1cb200648879127006e07acb31512780720fbc6e092350536464a887c2d9006a55d4aad4f3b94162854509928314113a8e8958a629cbf0b6416681b30d0a3bb458d4e3d8a221d6a5b3ca13145a27641948cf2882f16e4827428d857e075c11341f9851a085c313841703f22a4454d8e51136a236c1fed4dd146d07e620b81f907fa0bac14682170c4e1b445cf878f06ae16e45b38a9a9a33449c4d94b6794be00643db82cf0976063c5488a21151e19545b3441785960ff6175828d042e189c0fc83fd1056105c3c7942f295a3d4494289e1142e431c728478f8da249ba20bcd1915350ff614682170c4e07e41758e3d07fa397c3c7942f1c36105c54d478f8da21e3a72fc82b03f10ff6175828d042e07e41fe828d28610ff6320863d0da20d441fe87f09c7b0bac14681f90d8620ac3c7942f1c7a48ac8874e3d851a50bc175801b1d4616f491b478fa4de3a8c54c44179e76268a146c2cd05a638f40fc964f082e0a3436782db05b200342208eca882f0bac71e85b903f21b3c3f882d32c9e0d744158e5f05b2105c3c79170a19706645b5478f89c646443c790ca882f49042d5841728a112b62568a909c7b0b3454d81f91056471c71e964f05a64f2c5318a6513ca286c9108a00a797593c0fc882b1c7a0bac16996570b7a2a445108a07152619746144e3d83f238f441591c785a6346271ec1f910560bac71e964f05a64fb49e58627144227ac8e38a06a7970bac2de95250b5216ac33f912501424c242fd80f727954fb65358aa514ae10d49f656758e2e28326e4c00d01563722b27ca9b059a593ab38d2ab0ff1596638b8a8eaca353542fd4b67984e26d46ba8a8f16ce292ab27c2d32c9e07e2614c3a507a60c945dc8bc5119a244c61487faa27f2f1489f564f8da220ac175926f1a3157260dc84baa27f1fdc63b88c70e2e28225bacb752cde204a7ddc18f04453ade2d485ab2ca211d489f4e5faafe572272cc5a90b564494b274e3dab921cd4a678e3d265646442fd4d1994be2a6451089cd140e0f4c7dd4b759b96578a2d2c7570d0507e62d28e5f1d6e397c2d281f916ea3464a568abf0ce63962961c4c1097e141c2a64b7583f2169472f82170c4e58344da943119d24b0c5ba8832a58720cc77994c696eb3bb45ba94c69cbf16940fc82170c4e0bac72f85b917ca4b0c54d960d287326d49fdc8cf18eb28dc52f89cd140e0e3c63a52c38daa49ba72fc8330b4a07e410b862727f6397c51b8a9114be2a3c54a8a9b144227345258e63079a19541978d5f136a4b0cb2c8e9a9cbf0064a1c8e5f24631b2c1ab87b69cbf28dc54d8a21139a281c72f83cd2461596698088db214d50e636591f6a7f707e410b85a50c4e0bac2de835b1c4607b49fd82df153628dc5488a5f151e2a545108a4b1cc60f3432a92c3086a26d474d81c91aea19d4338872520dd4fee54d8a3715222a3c54a8a211496281c73183cd0caa4b0c6a689b51366357c22f88db11ca115a2d2c8330b4a50e291bc2cb01460d4c426c2d7283d169617585a50b7259622d2c35127f60bac0fc82170c8218f431396710b7a169400c92370d96213291bc03903ae48dc190567186a207e49fd82eb042e189c71193e1153655745489685136a33a434a845b0b5a028c426c01915362a445478a95109a2a4a9fdc2eb27f616e4b2c943983f250e2b2cc351209d4fee0fc943905d607e410b86410c7a0d44b2c83fd8b4a4fec19082d505ae0ff414f82a728be0032b2cc35105d607e4b2c82170c4e1fc45478a9b152a2a443b58655101e26d46ba8ce904161a5422d893d1295596610b863d05961cf48fb8e551dda0b542f58689163609d46f441f983f220cab2bcab714262abc4fb9221145958fe54a8a99152659ac503526984920e2a89fd00d127317ec93485f4842b2adc5098abd1d0627da0fcd63f03f20b6c10a8a9b05a63adc17585b9227e189c49c89b51aea508e5478a9314be508c54a513f85d616e416d95250c2e595c98a845b227d595e5108a912c832a4c1e9943aa27f16f42dc801929aa16c4055803302b60e2c16c82cd1bb223b40f5913eac1717cc29e86170aa10856b1f81f905d60854169960b0c4e190405585ad08b62a6c49c89b519d22a3c5488c031529582e2d59651201a02ac2fd85f5006a49a2428c85114cd50eea1d8cc0842b07e410a9640aa2b0c9419689dc8c4327ec5138a291d06277a10ac2cd2c7e07e454d86210429536e49c945d936a4f7646d904794420f4c82351a79012144c98a504797aa281a610d515141d2f561928308842b5574175835b18561b5416993e105b200345ea86270c82464449c89b312ce08543868db7100630845498085208e131437980dd0bf208ac10d820d070a0aa210ac35b087a18643ff85ed010a05b448182bb27ba085406e4c21aaba24e44d989670de22a4a5eac2d9001a16a42d5964d084211ec05080390c2e1ffca2e88030bf60aec1c2968e937306b43454939984259bc6108dcb2d0107e652f82eb05b60b6416982cd2c7e26e449c85bd0b72) (ReplayFast.packedGroup 6 0x2a844ea89f30c66294a64fcc9f14b51a3e3478a60a9df08fc39d8704a5074674b43526d801a138c4cb4d2981fe34a459542a785b20a9a7dace1d0be91c66510914b140d0a9e10b82a70d6e1c643c996630d4a17ec23e94828e330a9c4158719042e1adc5ab815b01fa3ed41e282cd29f617ec2fa82db098a17f400684210d4a2edc3b08a5f29862a6c4089283151e26d44d98553112619ac93654c38d6e1f0c3414fb5842e1adc7da82172b5a2d5a662c5350a623312153c719054e00dc01a94c29a5353bc69442a7854e20caad6c0fd2b592d5eb338bf716ae1a9aad6c5fb28ef138c8b842a78e32085c16c82a69f7756b431042a785b63eec16983850bea17ec30c960b001a1084a3b82a705461ab2b05d67d00193eee00694f5070a18642fd967d08420a9238cc71905b6085c35b8fbb0f265a443524fbb85b23eeaae8c0af2aff05c40b04fbb90560b6c10b86b71f760034a7a8c55084211542fd879501ee1a9c31282970a2214243eb54f58be617d407e9667084200327ddc2db1f7637cc00680f7175d3156415867f042e1adc35486a50f2a48d412480fd059a37c25b4c47725ad2ba623e8ae68e33085cabf871918aa2ba416d9437248253d47068b68a9eb085c38c8ae905b655fc9208c55286e3eec5b4c2d90cfe00349bc84230a06189489e836304912ba610b871918aa55fc57484810b5216e4b054ae98c2e38541698d2905b245cc574937916d253d41524c55965617d4574c2d305b24de4a6a47198e3200dc01a957f042e5a3c35e847718a214bcb4495d105b62ba40058b5118aa4b5a574d24115d15746b4485fd042e1c6401b80352d1e1af462887612c6e06ecb3184770c3258e40b682d316a217ec9e482db059a374c57484252d3229b453f8a2f13b6334464080912ba15a665108c8122455a5e3878a94ad270adc48a568f8e32085cb4482db2d1e5a4623e92b4ad1f55fcb058037006a45cc5cc92410845582e10b8037006a185c22c82d905b645ccade847d1732582ab44c719216245cab43cf1f14a142c601b8035173217ca7ddd0b1222200e238cc71910650a9635486a5054a1eba6e3c6bf03b21aa238ccfbb042e0b4c8b987190d7a2cfe23993be8e332cfc70a821722e60b6430c86171a5255fc7dd82cd010a0b4c00d84591b8e53d421084550bf600cc9e4816d0fd2035438c54f58ffe385421185ef120651de3d794809b8f2cfc70a82170ffe45ccabf8fbb29ea185c98a82cd2d1211546e386a70ec2214454a8a71140e51dc5494dc784720a5c6e3566d9e6e2a6a82acaa70cae4152891c3d31c1d2cfe10b8b3f0d7a448a59fcb3f1f7655fc00d8b2b042e0b4c2fa9123059a1fa407b93c90fd6021406c8719acda1c64b3bce4122251c6638c8a9aacdb21447209113152a29c4503947793d651dc5474fbb9f76085c35f966d1c2a45cc23996890d52076422a4e158c2e4c543ff861915ee08fc70a566d842e1afc891c5f30bea59b48b94b3f99f22cfc3a288089f77085c35f957f2cee17f430c87ff05b20b6c006967d2d121154b4381d905760d6c00c8fbb22455a263ff84210bde1a9448187aead0f085c35f845503b20aec110818f22472a3c52f8a7114962a4c2a9843522455a0654a8a8f0e1e2a4ab3ecaf71a4959de35f8b2b2ca217cc2fa966d884203f4b33c6a9246a1a92b28c48316a20032abfc2170d6255fc16982d905b600349bc86a90d4a59449df81d90a6a138c3d7557f9066085c358957f006e58dcb3196392cca17cab31c5350a621a92b1cc2d3231158de35385390d5155fe10b96370d6258e43ff957f2255595eb3296398bea03dc5e6968b0d0558de10b86b12c6e58e410b86b10c2e1ffc169912b2c9f1144a4993beac732cac2fa80f7179a1a14341966729264fe43545637842e1ac4b14d3ab2cca2cac00690f90ea6599aad7c97d1352334c69589f0928f32044a3547d8a6212e2602cc050fed33ae32e86f298672abc5628abd13ee28b455b8c3319d651f2ab0cd751c9d556e26b8512aa7f2ac455f8a2f142a27e41d282b7038a2452a3ccaaf158a28b44fb94792a2a54960e28e0ea0332abc5528abd142640644fb54dd941659b4554548785b23b2aa17d35d031607aa9f6c22b05514f2e5398a4d153a288caf689eca227444c54f4dcf9b9e204a96eca7d14d62a9452b8a1313ee521c4ec528584ee06e2941ca77140629cc5a58a7ca503002c7655237847e40f43844b13a2562c4c34145218a4228728e3c0290a0a2c6a487c90f14e944ae34382770d0530ceaae8c32a21f0c9485950b1a2e60e1e01980352ac10bae1ad8e22842f0bac0fc863f042e0e1c2dc953f1cbf11c48b94d6fac6e2af260fd44f2c722a821c3c1f910520bac0fc863f042e0b3417581f90c7e085c8878825224e471ca928e5f070e0b6c6b7923714422a3ca2785fd183e281c2de80ab1712116c8588a909adf397c17581f90c7e085c41291c7070e2a3c8878a21289e54942fe87e922560b3c60fc63f2a7e16ac22d847b010e58a41e29281183e282c6b78aaea50329ac6b78a00983f281c9408f3d183d4a065298a51064a4b7291bc63f24de02ac5c492810a7248862fd83851b81471e17581f90c7e085c4129127221e549472f803907de495c6e093e10ec20a84548913d0c4a140cb28845b0d2a256c1668bc52c7d449e01a8b2d1bba)) (q (ReplayFast.packedGroup 6 0x54b4a8a8ea6a37728a48148a0ea21f4cf43da90d300ae513c7d85029874a443a7d8ca21140e39f61d29119064a3ec23dac41d2abd12de25b87b51acb16fc36492b88f6b082c16c8e7d152220a43da88251aca2a52680c325074a1fc47769254896f12dc1058829104a55d42df944f1a0232fc9068c1f2052282ca6e93f113dd40a69f08621237640a260fd415183d46ee8dd89f1246628328ddc763237540a6a8a8aa1141e40a44f946219452288c3108763144d340616d85bf059a2a44a27938d084a2a3c56e924c896f209410584b710523404abac2d91cfb39f4aa5d2570072500e32187a11a694e260b6812725dd39f601a95749a0332fc2e1944f140e0e9473e8aa9144a340454e4e7d8b86513c65f8a071aca39f292ac5830b1217f402b92479f62446273ec3a514522a845598d01864a597c68089a6896f082c41482cd152a2a445388a21151e281c5778c810caa0e944d484b7271135965388a4b1526552cb1f4b01a7c2275453c8a5315422acc923965f1966269c21989a900c237fc4498859032632ea3dac2cd04171ed458080490b861fc41ad8829104a32fca9a820b2a3d1ed65808049105220943da85b516be501c80685f50bfa4ae454c85b50fe20c8c5af8087144228dc1e38d6524a91ed64128a990f6a500c4148e7ca8072c0402495129a2348fc97994028f6b20a454a8a9114e2288451b89cd149611941978ba30122236446e88df11b62f144af889f11e6420468887b51d0148d607880fb207a571416e4beb807248d4b254b01905220945f5820b153108ee11d82bb0551082e65f85c315222a545108a37140e2c04192835b05d61fc454786550e422bbc90d89a900ae35d41058588a2ff01c42c44cbf8b8645fc03d8359197e170c1ac8ad102521fc25f5c825153218fc40d8beb14e2288451b89cd17460f1c4cf88d8ad6f2a6473ed6b52d6516564d48bc51846165473e56b5952a1c8454753899bfe064c9c456b394e2288451b89cd174626961ca89a511b1544e2df92b8a31b1c445494beb904a20a4313863f0c862fac8beca71144228dc4e6963f1a9f3ee45d14beb97d6353c6b780192461353e00b918d0b7e1b2477b917d0c2215325f5cbeb1ade2a546a78a909adf16fc5f24beb97d6513c9f08d6f155d2fae54a951313a227bc53a8a3b144a2fac90b56a59352233cb528a06a183430450356b1ad5626a446796afa0be281ab56c93d1d520032b55d081223227f2b54cdbb0e155a9ea238a3a8fdf111c76587ef27195a961d282e2ac8745241c5546382e6162a8c6d64328c6463454856a38eaa04a2658c96308ca1f64651496388ca0714199809112c632c2b50c79f22b5554e3ce9552ad3f120cb33569996b23b2c0d9802908a15a26b3184212ccd530e10b968902514a0e2719258a4d31e7c3854fb5860e28a2347c217054e1a3c32283f12766209416c8e7581fa0fc43228033059a17d47da867f24d11a3e153882905a60b6c3474d71801600e424187a71ce91a3e15394c30c7e02c410b8d710d7a1afc00d86b10c8600e492b88250fd21fac166941f152a4b74b3b8a5f289e1a3ca0a8add25051a3e6f089a91aea233c941868f14114a0e64792832d23278c0cc89fe9ae30b6416d8d70a1b30d644c14df1999629c26edc1d91d9535c61538825054e530c31f96910162190c10b80390f4e0fbc00686a508421a9c15082cd03b2006c6f88ddb1ae137c66f885f89bb703dc6ed9639207e4362b48c2a72986190c10b80392d1f1e9c00684730d49530e16d94c305b25a3a56ecadd2c7d5a3e10b86b105b6085c153968700720a9c10b800d15d22094920568787de4acaa61c2d9298559c66bc8a4aac7303dc6ed816d01a935c62e48d70a9870a9c10b9477801a41545ab92b3007141563d2847d0d49377e78a87d69a1b236c5ea4c5598ce00e25a5cd0d101d10f62868458854f0b6410b82a7087a1adc5ee882b0c4e0b345a587891dea1a9c22d81bb18aa190416d800d09c63b7438185fd0e1a0b4c82a8a7f1e5e285456285991bbe4462856c3d31459415670e89b51366236c6118bc51c2a1fdc82a4e1d984e288270aca1d0a42166262ad47700712d2e10b843d059a20ac1538e1500660b6c0068b4b08423b7433f8e1d049241c25a5c217054e10f470a80fd02be0b4c41586b7059a2f7431386a50d5231543b081bb0bf2131477f94c31536203c4da89b311b62f1451090552ce250545038b4b152541569058a129c2b45c435b8bdd001259f25eec5370a761a9221ec2d9042e20cc16d9639054e189c16682d3087a00cc32080fd02be00345ee87af2d0e520435f86b10d7a116c2108edd0bfa185c98a9071045642b4536905515712f7670a8bdcad0f20cc16982a72c7210f4320821705b6003401986270f5e0a94353845b0842079476e96650c2e4c54838822b153642b66678a8f136a26cc6118967274642b454953a394f250642cc443d842e0a9c16d967d001a00e4329937927460d8c21e890307161ffcb439314887b085c16d85ed0be210f421196898a1e2552b43c4d70bf159f632993792ccd51de3cf824328ee1c2ab3cc29b052e1a9a150c29d05421a9ab1cc2a7042e00dcb3c85370a761a9435f9638ac1728243d5ca7314461eac4e755ad94fe285451787ab13b518ce3198a0e842b0854552551baa3629e2319ca672832) (ReplayFast.packedGroup 6 0x2094b51421584164ba43d387e90d4906de1058829036e0854358912b0d064bcc412858b0eb61414ac8520d9046055c49c85fb228f1084352510f8066208c0ab89390bf6002c2109480842b20a410a4801904a200287bc3ff135625fc4b58cd315262d344f6502d8f4a581a10ac215036e209468bc4b71003513c0fdd6b3153106de10582d9036e1ac47d382cd2256170c16d8ecb25e64a9c40d939d24ea19140ec8038836f20a410a8d1721ee082c3218645205a0b3416d820b05b206dc32284b725d21e9c00688250fd25a2435382a12cf206ec0fd8f970b1507ee3aa944f0bfa4bcc13d838d153220044d489ab1aea22d44bf8a93152a2a3c7278e4113d635f415b8d3d03f6123c4ff50f785b60b349c6502d903600e480cc1d901c1345e41484b7042a006480c82cd04160b6425b92a705b6345a10ac4b70416170c10a90b71c62191400d903f2301345e4128755004a06dcaa1968710461e9468b8038a033082cb4386bf10524d740ea82db001a406482a861529e94066a3b8eed87e2345e07e95d09a03281c3f7c3a5248d085625b820b0b8632fc7e190b7213e160c2c4944f003617f402b87ef2a56208c3b0821523762c06ad78d75194e25ec5e291192a591fbe9c49180896f082c16a84b70f360b5c169800d09c624d441492f3104a38aca0444b785aa12dc1a98351069a2c0416b87ee960312dc1058b011a02190ca498d169dd31fb4b294d17a5d21e9c7c84d018f6a0c443f586a896030d341a987ed1a2d12de10582d5096e006458086b105960b5c00684471d963a9c9a94b0184160b4c5808dbb27b634042bd8edd15e61fa46cdd4932ccd34067e187f103e65a8a580c20b096e0b4c00c8b011a02190c32287e91036363693c80389a03082c16a93350fd220944148755174a0b1c16583bd049a4a9a25bc20b0b863e9c25b424d849a522217cc2f924b1329e54987bb291e563c637cd3d13d52e960ed935c96030b5c165938c896f082c2e18cbf1f8642dc3f88825289e1d5409485830b1217f402b82d3096e27dc55b8aa51486284c32b8c6e896f27ac50383391dd90be65cc8cc5001908ee99a87a50d3e4dfc01c420b841608ec31f82f905aa3ba217cc23b0c7e082c16994068477082c4148825047616fc99d8d6505f22e941658b0106460d4c3f5933f096e109460f8af521ee13842fe83c512a633fc32185fb01be329a67fc9f7154a290c50982b703320e3c82c4ca7a41a0e943fd89a311c6305c51b4c1fa05a4b0a25bc20b16020d4c25b4b01841608ec6b282f905960b542df87f11b36191440d93891602345c21f894896032c0421f84b5001a01c406e4b019312160a17cc20b04764cec2df8829104a513c17c8353069a2c0421282d327b6161c2fe8953183e2abc4fb8aa5148644245094c1fa7c2254460f42f9905220943aa944f041608ec99d85bf0fe204a42c18d9b0c8619142f5803905a62c0465f82f9155e2af455b876320312c0610584b785ae08ec2df84b727190be6a2785bf0fe24cec3aa81290b0617f41ff89ab12fe0be44d48ce9119e35d416a827d0b124f841808cbf00e2307ca23800d1b1a103c211841508b6157c34a8699228e25dc67f8ca68477209411d8a988fdf1fbc006423b8476082c58082d705aa340440d8e390019340610582d705aa2e9487892628477082c5808ba51a021fb411d881b130e2624b294eeda436446451c93f113c108ee412820b069a0d4441487ed064608ec5d28d111dda1094aaf8dbb001238ac8d785fb25061d842fe80df12a6443c906d5cf12a22822887c24f0dc60e943fd89a9134635d446788e305c64984a238ce12b4a0f2411581771fd2512445f870d114a43bc926819e9ddb082c68bc2d727193406580820b05aa20944148d010c86206c2438d171c56252268bc93d12913406414820b16022e9411d8d010fe23bb41658d169ddb557c2bd91ae9a2f082c5d2823b254e009468b894a9a031b6c75380488477082c5d288290b860d4c3f886db0092190c322881f1036261c01c965303ae08ec9794ba587da2e92580c20b0596082c58082d5221e340441492331dda1fa43f68ea705ae3b2c878c44700193bb650383a521e20e9471187f11dda483419d9255867226f2919cb01221e3404024923322564a9a919c82904162c04680910f246615ec2f984c5152a281c8c69254a6a74a9c0d6822904e61a2a92acaed135625ac5498e5d152148ce0248a07074a1fc4878c32306a2483421293db0b0e17f4a9789a9120e2a4c919871121e22a42919ca7914a64f8c4ea8f9913e543c687889eaa41b160c2c491278bfa015c859510f85a6082a680c20b0b860d4c3f88eed0b06162403882d30092190c2f584871d563e6a580c829041620943aa8b010b860d4c3f881290b0616240388d011b370b4c0244d018c8617ac24382d52b712c0610582d30416209441484b7140e34041a88ea7289e366c2628a9115da26ac4b593531601366e41485f30bf6185402a8d9a96030e944ea833b16013a9e3218645103e00e40eb832105ae391a680d44f183e2bb44d4902113d512de165820b904a2a6410584b70c7e4cf472f820b096e18fc5af88251052449caa580870b6a3964b268cbf05b617f488782d905d6003422390d300ae03048dd8ea71552289450587111a013a9e75383a524be42ca753c9fb13ba))) (q (q (ReplayFast.packedGroup 6 0x1ad432186451ae21e9c6cd8483001a3e441688a9727fe264c5e2952f1531366e6398447152e31cc54c87df13262f143fb952f0e1a5412639d44f1223556454b48018c861914400803891fb46542c54801900212da42bcce1148520063d386430c8a35c400981b7286613b4ad98f910dc2168c006804f00aa518a2d1c009088e339c16e44ed8b461074210959120ed004eaba8012862b498c6c18a0c8027004c3c884ed062a43cc1f8968705a61aec01c88010a621ab4a1381e49003004c27683152aa243ca3d4cae9007113b618a80130c8619146b884ed25e617ac8b88791254a4ba411c82bd0f9a0aa409486a1084513b632286431ae245c40098827062a1aec3578791036e4a9497487d50f9a04a467382d30b16015c24a85f108421ab414e9189071646ec1c68e8d0fbe59ec9da8993142628245e28cb2892b108c2fc86a107120aa2009c1b700260b64a8b82db2d0e17d493a93928027004c16d81b70c8a190c6b88e67001a545c223858b0b06173403c883708732f344049669234d004e3218315036e1b84009949718e5004e3228643007206dc32286431ae2545c009800d01fe518c15dd1950b05004e0db83ef2a2e339c18a86e103b21e9c13e81ed1cce189c2e8840f2b66116c21085f9106e427c83b91a705a6173402b83890e1a02cc15482bb0eb213ac54b8ac9151e1f7c4c988cd132224b44cc8c3f12ce253c2b38a07276a44541d18a9306ce195c72787a910ba2184011885910ae23f44618911002610e4119849509da29e465d859889db14fc27686f6862b0c5492388011b35491e22391729b375a1caaf8dbb1b3520064008315862a5a1c923879110460fc401c905522e54d4eb3185f2a4c7360ca4d5247862a5a1c25b86130bea17cc07e966300710c560db86430c8a0b6468b83150f2200e4413881f1bbe0b4c76952338a961f5a769cce70b16015c8ae91891da646ee55a8aa30e2e2b028c4d09b1da72b243f18993119a3b4c8becaa5282a5732769d3ff132623347698a1321320b9a769ced3140d426e5158ac11422545426789a69bbf4bcc30885ed04720af42a58ddf0715345e3228643036e44ac343966729e206cc9748b5519ff07649ce4315896e0c5484f44b7836e20da18ac1b70b9a20dc3098ce70c26190c32282d9036e162c0388e67103600e400696890d4e469c0ec870d151e2a4c32b820b952e281c83989ea836f082c0db83150c7e35a218ac1b70b7e082c35e882526e6261441484b7062a1e6c35286a708e611dc188818b001a013c02985890b0e127c4c493b317ee054406a96b6862b12dc10581b7130a1af484d8cff0f4a40b497d8315104533fe84d81b7041616fc9b986bd104a20a4a2784b7130a345c21f93db12720a8467f80fb00724e243d3933525662fdc355849f01aa07ea67fc5bf0d7a26149b9944f1a2e4f6c21f89390542362c67f925905aa062c0a682cf0d52127c06a917ca13706dc10585bf26e61af44128829289e12dc4c286430c8a206c68b843f213600340c586a6a13716fc35e898526e6513c68b93db27120b5c84d4b9b93022e6c69e46778cee28e284dc6bd213626128b4c98113cd19de9308676a13700e4b3386a705a2014c24f81d9225e0d7268bc3230b7e160c2c485fd0c22015c2a684c322d25ac454c44b7836e16fc10586bd10520b64aba84b72d0e345c01a87a518a1345e6948cffa9d2160c308800d0a9a11cc25c44b784160b640db86bd0c86191401c836385b65a3a13dd3b70b0506de10581b70c7e16d45af933d090211fc412882904f60a843cd93b32692014c00683c507f60c6c5fb8b572b3e4e2405580e10d621faca60870d003603742fe805706c62af4516951519fd0d8e51095151a010a8643d84e71272009c928427b841618fc99e847f09020b64aba8d29001906de10584b7036e1e6caba82a10c86191413d803929260d8c75696a885431e6c9d9902d1952120c88f86a5284e0a8ca40427b836e55d4105879b0c8619144c48d710b165644027909a836f12dc10581b704f61ac41508d17088e3ba4816893929265a7c02a86a9006659448c44ee98c861914b4f4d17a2561a1c97982ef030e162c3dac04f05b90a8610586b105b2209416682db001a111c89586870d063b2c9798201242a162c868962500fd09ee4148d1704f606dc25b820b0fd60a843da955f0012002c9df835705b90a860db827b1a2e36ec10586430c8a524c1508ee89a2f09ec6dd81b704161fac68b96872abe366e82a84549a2f06dc13d87eb0416200632186451b350a8630987550252599a13dc829054206dc25b820b1002427c2c185890eaa4bcc68b8cbf06b601c41de82dd031a061c13d82c7006e00cc6b84d179002427c68b82a19052082c16c81b7096e0a84b438801213e160c2c4944f0bfa015c9198cbf06b607943f58a9923762ed458052339002160c2c480570bfa427ca2781b7064612dc91983571a022a62919c2cd06b920063f681b6854306dc25b87ed213e160c2c48057100232fc2f686450c8606dc191820b0fd6207c01c82a107160e34b1f89a9119e0b9450348018b1208541ab82db27190856178835c836f082c0db82150d623e9c223857b276e0154006818b2c6e524c3544215836e20a425b92330b8608544148800842b06dc6dd8829246615ec16c94e115e6524c10a52338fe2) (ReplayFast.packedGroup 6 0xa5c31f8013036e17be6738a970fbe2e344cc895f1a4e50a214bc1b718e64a9440d81b700264f8431f8297084a17bc400d44f152e1f7c4c98999129e257c9eb8671153a2a845268e27153d17be14b93b701ee3bfc8c78425036e004c95a931307124ba4221870d0eb209cc15481bb152e4f843ef89931332253c4af8671153a2a845888a9e852f06dc41b80130c7e190c24381b720ee427c16d85cd256a01e497484230be2135c481802a8027004c31f85ef2766200465482971312244435794e70af64d024c4c0130bde0a5c9b8863f104e4ecc4008ca90f3606dcaaf89890bfa185497986111be6152c3828f192886099c00680390fae0b441fa81510d760d7c8b18e4127b22a8c56089f5148256d45084989a9b24eca14bc0130bde200431f82970d3e24469d98af50bea53640ab8da316ad0a5e2f780130c7e4ecc4008ca92abe0a5a400c79b0c7e5a1c69a8eb08bdf004c31f8b4d0bde1e443578dc1187a4f7c5ab45ef969a004c31f8801131238e497986130bde2e54895887b0af616aa2f7c013169a20043d289890c7e38e430981b725e617f46d1869d259e16c42f7937724a606c4344870d122138e62f985f52a9a3b4c02a8e0b26f2583a400cb4d0026262434f8dc10c7e17cc2fa880129b2055c01c8da32cc526260db88370c2626225a6c0130c7e2d343c88dc11c7200cc9ef86bb0d4138e60098e39169a1e44839916705f318fc01b8481205a465c17c51679b822fdc30a863f0d5a11fc6ac8938a0e72d3471c80130f22370431f85f31b76536271ccb4d00261e4431f968705a62cb401c84810b6216a42db8d570156001c8b84d17954a284c83989f6973303ec49c4b4d8d3e2d345cc80130c7e17cc2fa8dbb1c16459c0aa8bb70b5611fc00685b70e7200a416792a6969b2e640098b4d0c7e4f7c68b90552abe067425b4d178c7e4f7c0db8039106e184c4004b9980262d3431f81b717321e94694951705b253d25ccc63f2d0e06dc59688370072184c9a94b4d836e545c009863f0be617d46dd8989169a1a74b0794c0969b18fc2c249898c7e17d42f9968704772cac07e80d397324ad2009c23b0f36034c00986152aaa1a7ca5b94931699004e11d801313124ecc654879b15ea53642418b4d9b461a924c4c23b0f36190c32289891a2e38e424193291b4613b6027858a81a708ec3cd801301a64ecc654955f052e4dc4241911f0d4a2fdc15186bb0f9a055c1fa8705247e08f40f24297a7661a7ca6c40d384761e6c00981b70c8619149748989052e457418c80d31dd10c663cd8e4909c6120c88f829d0f9a1c1214bc6430c8a35c411d879b13124ba400981b70632120c14b800909c649b42fc80271cb50c66a3f9666852f120c20e84ed213d08ee009829704762d343c8882327be1a9c18c9466969b2d3425b4b95acc6362c341962516252d365ca823b052e004c0db86130be62d34b318d8a98431e4441b4b959842184c5ca8791096d2e5661086130bfa06dc11d82970026208c9ef8b9528c64fc4a3383f305f200e2a33c823205a2d5a9f8c00905964fc2a31d567280f23f49ffce8f17554fc641183f7205a0a8c24186aa972b0a5c11d93df00264f545ca53df806a48329eac82327aa0fcc0ed80390a621aaa5cac2971046004c2fd805517294f568d383f698430a5c00985f31b765364411879100260a5c11d81b70be636ec6738c21106d2b6656c800c984317cc6dd85f5036e209c83b819d17fa015c0268035241a00a427387610016108416e8ad50b461c346108809071a4e6455a8abb0e1e2a8a9ccce8f16e1168e9ef85a31f1e329e55a8aa313ea3a0c50845a3932626644a7897f194d08ee11d86af0b461a7e30984b68b4708ec6d18297002606dc2f985f500aa5364705858b0b06208c34f8ed30b460032879cabd19a627da855ca7d174628b22d1c5cd0b46033c9bf4ed38016061c39c85050d11368e33d8128969b17d46738e0b01e2331a400c5f3006e00cc6c58e0a84770a5c00981b70476209c87987cd0252498ca6c46a1806a055c1fa89390bf6002c21090aa847706dca8b823a8b97513c5e289670b9651a46d18b4d27a9172e55e8ab722ee2a922c2d4d9104508ee0db8837036e0a5c2f98dbb19ce17d4009909f20ee5304a6c85cd009a033c5fe8035104600a411d85ca852f200414b86af1a2d0a5e4008827036e004c93188010c8a190c3c886a1007206dc41391a70026034c24186ab052e078c76984532272141c3eb40d380360024b4486a50d4e56442fc841d03c6161408093c919ce0d7c2e6811f01a51a864008827036e004c35092638bfa4176a69947291fb23345e283ff0fab519c55246a1a5d21a843ea913902511f5632186451ae21a8400681b7002623f4a3a46a1836e200441386bb0c8a004c004875d19ce1a84ab3475d82524edc3ae81008d4306dc40087df13222bf44c98bc50c8619146b8801319ce1aec0db88270f2219143ea881f1d1e1a847c886ad03760a748a983ff1b364e643fa83072cf632ccb4a4d9ba10228e44f0905d13f91a8600484210d4217e41548101004a092a400c1b71002345c6cd8c738bfa184c63951a78f4e456a68bc6430c8a35c468b84471dd1465650c897313c53a366cf8a209b3720040db86450c86004c77496672d121074ac89077106d200697481b7100217f4309801318e6)) (q (ReplayFast.packedGroup 6 0x1f944c9899913222334427895f15fa28b41e0854f031e2a9491181ad040a27dc20090648a9f284c19e8a5700262abc3f2899115fa26644af8993119a253c32e858f049e159c2e883c1031e0b9c8828cc925fe244c020886c878328b40098a13036e07a41e083c5040a452c64e82c10376021c8ef94e4878328b40098aaf0cba06dc6e087610f961a54a0d8cf108b606ec4fb85b10b5253940648220852f153c00980c3052e01240db823b0c260f044008911988a21f247bc2c1035608a243ed2f30bfa51c41ff48018476184c54c43c18bfa2d3416583c08a9f08ec309829707db17f49ec4297859a08ec1f6861325e617f414b8013036e07a406182db05a6153c3a58447034e00321f6c23b0c264bcc2fe829710020fb41668013036e07a4895854f9592153c3f14801802606dc0f480c305a60b3456488010fc5153e2a7887d115b2b243f1913f132521f69f0899115fa264c5648aaf14fa295c55b8a2d14262a943bb90bf08ca52446d2480190461d84895854f9332257c4c98bc50a9e2ffc7d58a7714a2407c54f454f955e29f452b8c1d156d0a5e0db95170477030c00985f30bea449414b823b2c9a16c42db805102aa00e480682d524e908ee11d854f018617cc6c5841f2b62252ca5445ef945a284c52183c70bdd153e11d80c329b2153a2f7c85710fa312a2a7c1b70a9e209c673801303d208ec60d80c30be613142fa8e0b0b16160c02b8f85019e35444008ac90fc6264c5e288cd07fe17bc7174801a7c24dfc41181bb0ec23d345eb87de8c4323345e2951911fa366c2f7c7f51221069e0d386848a9f0a5c00980c30be644942fa854f2c9a16c42db8155188240322a7c1b7052e030c2f98013047601242a78c1b2a9a362c20f80352a06208a2d1cbcd0056202413a86848a9f36ec2f7423b81860a5c2fa823b0be50a5e14b80c30be600dc6c580331c1610e63cc83ef10450a5e0db8837006e153c06185f31b1600cc2fa8013036e41dc84f8e0b02420134166807f0b6e033c066829708722f3400686890d06069436f429787de00cc01b93e10dae1f7c4cc895f1522208c3b08beb0d2a0b4c31085a32a364f2c47b870f27c5030e32180c30c22152c97985fd052e209c0db80130c7e19140f488ad0072295453d8ab515822ab43cc82bd1002119432e87d714820e5440f870d04da1ff41548d7f135122b614b8013036e07a432180c30c22152c97986150bfa209c9748799057a20043eb875729d52006321879907de377a061c0c3052e209c32286430c7e189c00981b703d2200401c8ac1148209f41ca8b8d115a4edc223844f01be152c64d870d0eae03d400682d50add2e3653d8a55171a339c212968290030a5c00981b703d2030c413863f1002306c9db8447089e191432180390c86152c64d870d0eae1a0407a800d059e2a642cb87e306463a3c0e982bf0441326e3cc87d7057a00ac07a95c69837162c2c195910b9a01e4589480181860a5c41381b70c7e189c0098c9b084a4edc06f8c1b100234d454e8a73149a2a7c51c8465072a1f7c4c98991178a23947e290810dca0dda69acd35155229dc5288a3d0fbe11944c989991322253c61f8afd125a3f142488b830a360b2c95e8e789a6b1c5c69a8b3b8fbe2cec9264d35a9fe28ea400c7df133226444af892d0596200260dca991526306c54e8a73149a282451c8465067a312c83f8993132223947e286e52b49326e6738a9915262a3c60dc7170b2e1f7a488cac922fa0b94b3a40c3852e209c32286430c7e189c00981b7018600e413e8c1b036e0a5c00981e90c7e0b6448888ac983729ec52a82cd171b2ab455191bb08ca2ad432e8ac11422133c57696831352268c2158d75184633a48108fc5233a31ec2cf86990eee05d42af91308187030c77f93b7231e2e3422392b4971b0b3407b82d3084a0a5c00981b703d2209c31f86450c86189c56487e3132626644c8894f178a257c496946d10022e342a5802b25d20af43eb870d17fe4934a124bffa0222aa25c6c4432569030e14b8013036e07a431f80c3115b162c2c185cd00f21692400d3e1155e29f452b8ab7154a28b42328db518362e0c4568bfe818718fc0db8ce7052e004c0f488270c8a190c313858b0b06015c2e680c300f2033c066880105a62b243f18993178a2e345138a23193627ea5c6cd35005634d42a58ac90fc626644af93e128da2e34713c2c1045209dc3eb4d3595921f8c4cc895f27c200a416c95c9171b4f2c47b8717231123de5548a7714a257b44f84801955e29f452b8ab7154a00e450987df08ca36d41f7833d13223f146d2892d0eee06ec5c18321166e28b214bc1b70c7e004c40085fd0c260a5c47b4b4da65a2b3a47bca97265a1f7a14bc2d9002618fc3218487052e20042f58eab22e1200625b81b7152e06dc31f8297100250cc2e68b4d276e113c22388f7059e3ef400680f5179923de0db863f052e2004a1985cd169a111c40d881f0c8a190c0098d35001a00e416a818b031a2b2415482ab171a0f043f183c7133226744af885311ed34d60db863f052e2004a1985cd169a31ce02a93b6969b339c2c58079198d200625b82971cce18fc0db82d91002244677f8447290920062c585830b9a01e4038843900190a5e0db8c73052e191431f8013036e244421293b713124f84400498980aa44a4b0c8e5a9223) (ReplayFast.packedGroup 6 0x2f643b082cb05ea4cdc404870d0fc6264c4b38a8f1526195c3784a9f836e20dc0098a9f089a067405c86130bea17cc6c58bfd006a00946ac4b2b8d6644aa591c531084224e254fc69f002602e44cdc5f5036e44ec41b455f89ae00321b2d00b10010676166869f0339083e3788b4928d1067605c8013165617d407b968b1df902e60db8a97036e545c0ce80b9096e004c2268bd8817312dc0ce8013089a162c7b285c11f0a17e431f86450c8606dc40f881b0172221c1b284e70012002c16e855f13362a7c974820f03ae1d8c32e81bb1d1e424254fca0d1a4e28f24cdca0f1a4e28fa1b2c7510c21083e226858b1eca17047c285f9009e331c1f68e47004a139c00582dd04960c8415483650432083c34348878d661a1c9568183153d02e654a8a930026067440f844d0a9608ac2c58f650b823e142fc864510360b6454f84c51645003ea26899b110e264c4668ac90d9a0884113818f001e28841738a03137e024405c4b239522281c4e68b430cba31f46fd86f88a970b6c2a54a9f8d664ab46ed931894ab3ef46db8d58833b06dc54b881b0339152e2c1858b0b823e14b21419d8d3e19143218039036e20dc0ce86450a9626249db454b836e004c2a5819d2866162cac882cb0e364cdc26287e713222bf45478a93146e2954b4b8a9e955710847324a9fa66e1f9c548899312ce397454a4a559432387c0dd8e8c94331b048ad4987956e195c55240c381862aba456c4730845152e0ce854b18e622b23d5ca232d2a1eaa456c1b70012190c2c5959109ce141430888368f1b2f146cd46119b5220222a5c19d0c8a004c2a58425087e4f6c9db800d0b0e396c894849b1b6e509c40493e12855152e00981b70b163bf40968db7101220da1f6c02708923bf20cec6450c8600e40db8837033a004c9028809262a0ecc1da844905b63c1215dc6c1044106763aa8db7059a0fbc3218013033a0aec273959885771124282913b0bf10676004843f1e0a44ec4814013836e004c54b40c39556282c51d95bf1539004e15d80c3002606dc0ce878b03d20fb42a588ad0e6a1e3476694711bf23cacaab923e8a9700d44a2861525e618446f98f190a961f5c13395f2915b067445680c30f160aec50c861525e637cc4c38f19006e138473643ed818606743c582bb07da208a4a2d1af0be617d426d80f11be6566a1f6c0c3033a1e2c00981b703d222b452a89450576209c0ab83ed0be9295639a878d1d8e1a1438287d7030a0afc48f4945928a030c0ce88ad0fbe264c5e2898726ca2bd24c3c19d115a004c0db81e90072030c3c582bb130e208a50cd1af2abe382a4c3cca90532557ca6c86150c2237cc9194945833a24464138a98915b030c15d854f8f16500ca2a88228a3706c4785419d8a9e146c06182bb0026012416784b70c2623040ce486da35e17d42428155171120067b585f48fcb29c480f8a8e8b2f32ec489454f8a3612dc00982bb0092030c30985f50be6067426d80f1118203ec0158af71012069c1c6827104ea36ec16a858b0b06062c564807f019a4ed411191448a37030c15d8bdb096e0e6630987452cfd0676309819d235e557c227917b1c310aee0db8a970fbe153c4c98bc50186189c31f86450a36209c15d842507321f944008597080228c443690808a9f18fc3138993178a030c322851b104e0aec21283990fca20042cb84010a9e21b638693e52761153e8408a350a9e0b2c50b480194ae29f42a782cb14591f960098a908b2f004c06181b70c7e146c41386430f1607a43f282bb084a10041cc848709c643ec4a285f90e1a037c16584f30fbe264c4a7924d154a28e42b48a2289e72abc51d856914490e6615d84250186146c00988270c7e159c2008a990ba21f7c2cb87df133230fc4c988cd178a29c451b8a072c5e3a4c648833d09e60e641308f728577030c321851b0f16004c0db81e90fca209c31f864519ce54dc15d47e58c2a4bcc30885eb1be6152c33bc70704ce1f5a15dc7df090e24f46a885970e1a4f9400682bb0b15157e5058d271475146e0db8a97036e20dc30981b70c7e004c31380c31036100428d8ce7084a157c6dd8a910fbe264c4a78677149a493438687028cef29c42a791cc8abf368c779451b8186100440d881f0c26190c31f8627002606dc28d84db0abe173484f81f3130e37a46d1812d0b45157e06181b70026189c31f86430c8a207c40d84010a36136c27186131522157c2128dbb1bd21cf46d18685071a567c0c7800d05ae1f9450c912113fd157e83b807100f22bdcac6451b8c26594c2e68a4b0c26564483b84251522121c3f28a7105aa0c043ef8991125a26644af8c3f132623944a780b30c26564483b84250bf2037c2328db518f612447e280870fb2157c28d869903760a3c190887f00aa00341a781450e061c2c4a2870d04560de433b47e5944229c42a7c7df132224b44cc895f187e11946da8b8318f612447e28045012e1f6428d94be8803495c97443c188ca0244651845d23a21f642af876d0d322c9c14bc3d115c908ee5158b2317464fd44fa40c3818608160db8a968187004c0618297047601241028613036e20dc4888a98852f0b34102c23b0c2617f49ec81b70476184c97985fd002612dc0f482d3040a22b416c82db001a111c8954205818608ec97980130c260a5c25b82d3036e2abc55b8a13067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4413800f000e190c3228039001245c40e985810af6004c3cc81b700a608e2200c1d9002a088a1edc6b903d108e6224802b057a113489780d729e612d424f84af06460d7c7c887d727c21c341b48d1704721f821b4ca1114822a8c556910913e909c60078c7303a508e63c6899283a7003c16881b70026003c0e980b90d8a190c32280390012001c41382390bfa185497991710eae1a2c0d68a971fa63e3a11cc0b900261b143cc8009000e0b6c2c580732b221d5c273868b0052152445481b283a702e400781d3000e00248b885fd0c7e209c00981b717ae0b5c0ee41d389da003e00981d3087e4d1c007423783621a2a0e9c00f123602e400981d30eae0f6a0eec4b714822b0453d8a2b13ae353c1ff41d3801e06860098369036e02e441382cd033b0b2c5478a97289a264c5e28a931532394c51b400f8c8a190c01c8013001e10fc22681b70172209c31f8799001a08e42fe861525e6160415e823703ba0b6481f819d06c2068447e88d9132651345208a7b080228aa0d0c2bd0da6074c0d0822083bb0fcc0ee82a88473003c9db80df002610fc00680b90f32113421281b7104e191431f823905b21d7463282d504e20cfe5208ac1237615ba138c5ef289a264c4c8894f178a239457e8bff07fe1a7c59d8d331cf21fd473f4239801e004c21f800d1dfe170416c9652833b170472280c381ae44bc00a835e801f191432180390c8602e400980c30d8a4ae460386870e9244ac2e0870d25e6162c7c291490bf2139c00581b30c864bcc2c58f850bf2139c0058057036e02e4413800f049609c40ce82391aa109c63cc83f3048108e656481d79bee0e5451b400f81720afc7c28057036e209c31f801307de0b4c1c58361053a003c0ce40c3802602e406185eb04e206dc0f4863f25e61854413903f04722a5c13882bd0bfa1e64a03833f07e6075c1208dd9046e09b4111800d0fae128c211433f8bfa0cfc25bd4d3289912c61a7801505190df6a79835f01ad0cfe2e0858900ae0df400a84bf1b22399211cc0b901864bcc15e85eb0bda17f43cc863f104e004c0db83ef05a608e48b98e4507160aa44568423071a3c540dd81e908b61f5c25084a3271a162406d8057064612c419f8a11158246ec4d344b1941242cc552433f9b4a2aa45578717067d10065d189d687db08846ec82a886fb18849ff433f9bee2aba138c8ad189a077c00640c38c86004c0db8efd07da162c01281210bf2139c00584210372030c2674241857e5a6a061c5f9098a162c02b80130b06170405c8799036e209c1f7854b05a608ac14a829d1cd6541c1b081e90442030c8dd909a818751344c988cd12ce45f454c8a930e2e1bda05cc01313361124061824101720cfc25b80070c262304138433f8186004c4cd8449017206dc3228241106e09c603a80130c263ef481a930502de227457b42418026266c21f9347018712dc12080c30c2601542fa4241836e20dc05c86430186191401c87a324ae18fc003899b002606dc309930504820cfc54b844d0c261094564944d0f56264c38688cd101204a41c68271140e12cc172805703e50cfe16b80c284e30d8454b8ac90f561c34404838d25d612ec8a2837d2ca90906009804f03e6126c25886a4818702e4061824128062952120c4b7036e004c4cd844d01860904224843f084a02e430985f5080203f4078800d02aa01240158af705aa20241c6827104ea062c19f8f8506c2161c11085b31c8241348a296552c020df63ef89931322233457e82e30d3e450c0cc89df174626f219fc0490c261704900833f0b56015ca3d8c1f16e200541be44018186184c2f985f5133609040098449087e113421280b9036e100401280f72772048c68888090e1a1bec2d98f9b0f5628445518aad1b0e19e23d5c7df132626444a78afd0d3e493453a89d11416289451d809124cd1a7e3d58a08880300ac1cc81008483004c224843f089a02e434f93b30f362bd49588b571fb64ca2061c1b70172266c2128013089a10fc24e82410802191432192e90f460034acf82d50e1a306c3ef8993129e2f14061924d141228e4552954f20fd306e5088a4115462b045569457249909060db863f002602e44cd843f093a19143218401183631047cd881b0c2610942268c1d0b0e10fc1208af72b9530768a48a8f152220243868c1c848310fc22684250afe12cc1b08241142229045518aad001a28acacf83c70e1a19e69e9894f2499090601c87df13222bf44c988cd129e2b240b7800d0482567c385870d0be204cc1c68679031e311c8a296550f562ceca2346798cf20b8c5044c41836e266c05c8013089a10fc24e842502521c345478a91183b2cec54b4c1b802602e421f86450c864ee457b881b2b95127632286430f364ca4974800d093a31925fed0ab14852f6639086551ad52f5e2e0917e93371a7c4cd4a55806a138492c499b94aa02e48d7899b1d524d1a4cdc01314aa266a5c6d47b2545295652a84b6969b009c01289970ebe138cae54b498d9a4cca19bd5d5066e26fa54fcac9140e28dc8cc8a9894ab02e40db861320ee1004ac884db099e246c57b8fbc899f2a5c51b8d27140d06765088ac1099e51ec4d340b9836e2a5c5a480b9033a2a7c0db8013089a112441b86130bea17cca9e8a54969312dc54f819d0172184c2f984c520ee004ca6c83691046) (q (ReplayFast.packedGroup 6 0x1ad43ef86890036264c4c8899d031e247c13788cd125a214c40f82a903c60d7c8c0892914be52d495f83c7131627aa0dbc837036e207c10c41b78f4e190c31f86451ae2469c0db86a529263b2a0dbc0130c8618fc3228d710f4e06dc77481e300120b7210cc6430c7e19146b887a7002608646d186b5198e009c012824b05920aa40f182dd0012015466142198c8618fc32287a700261b840ec81b6840b09b412541b78d5a120c21080090bf2569c89496188027206c1f78837040a004c0db42058ffe17b448141b78c7e003c31382d3152e2b24a8487e280270b6c321863f0c8a35c400991a70036003c2e3800d0d4a1a9cb4494930376078c2fc80b12c723904a4391130c662a5c72087df132626444a78afd193e2a3c64796912349004e41b82d91cce004c09493172ab645c20d0ca9701a71f7c4c9894f2845030e5248c8f14e502e66f88a5e80270b6c1f78805001e003405c8bcd00261b5c014890304e611642f8849481731c341f7800f0c7e189c07b85f907161314210822b053a1ab454b87df132626444b3892d2cba1bd49498a5f0aa616645a193e2802718fc00785c707de19145e6802b0dc21b5c2a2850f05a602c424a821904362a5ca0f87df1326248c52f8a4b151e10d4afa400f840a4bcc05c800f0f1618546f98f1926164ec410292f30172003c3c586151be63c6498585fd0342034c0db8013104e08dc11c800d152e208c0a883f524b6030c11dca992c625132061c5c100e2030a11cc00f036e004c05c83db034208143c592f30c2a37cc01c854709c219da11bc54f0171081600780d301721e2c4a281a115ea00e20d0c0130172003c23581a10c2a08ea0d0c0d30172003c3c592570066004c23591af0bea50d40d08e0b0b0e57bc11b41a1801e495c01980d30bea50d40098205034216cc2c341a1802606840db80b9104e034c2fa800f235e1e2cb1183db03ba495c2268425006650d406f846b0472161ca2682371326264407a894f15fa003434f93e50e1a493427941dd806600dc5ab93b28343003c92b80331c16034e32286430072003c05c81a101a6004c0db800f01720f6c1678d8503b908de6f9802b057a12aa0eec2cf24ae18fc009858b1d525ab4ac8968f1555034e00780b925d2034c0d0d2f30bd60c0a0cec7d1052a1c12069c1b7152e191400980b9001e067421f823902de209c06983bd046e207c22681b707b61e2c19f81a1093a003416a81dc867f004c05c800f08d608ee6f994ec84734c149dc8579001908de23587d1057a4f94015800d277205bc0d0419d8172003c0ce92f30bd60c0c97441dd86c20ef43ef8993178a233454f8057026617c438595d7053a1c341f68d9b2a31068607a8f7e833b034c0db84ce81a719143219537001f034c165800f01a6067400981a1059a06dc05c8827089a17f40ee800f01a6067400981a10b020b340db80b9104e15ec1ed82370f2255343cc87970bf621eca7c8e2d225e380c191849f2a324b3c43e89a911b62f9c8a187e10476290211bc00f01a60b34b03800f01a6067400981a1059a08dca7d8822846f10fc49c86151ab106860ce92f30c2a034c0db801301720f6c0d08757046d06860d080d283bb0df40ee41d3a89a2a5a0cec0d3001e17cc0ce8d8b006a00dc0e98f272b61067606980130e36003c2fa85f3036e02e41ed8827123608e43cc879727262c4c0ce4239801e16140e9c2cd01a7074c00980d3089a06dc05c882724c6034c009843f1296003c06985f31b16074ca5495b083a7034c00780b903a655343cc879708a9074e00980d3089a10940db80b9104e003c1ed934f067e17f430a858104e20da40e9837d10460f141f783ff0472212a1ffcc5100250da69a7801306d20fbc01c92a905b602c21b4d34f05b63704058433f801e5a2c0694239a89a264c4c8894f15fa582ca4c954881a706dc00980b907b608e4979912b01a608e42fe81b70172209c82e431583b64bea080c15701af2c8c2fd40d3801e034c0db80b900260f6c3a58c0681a7040400780b901ae08e430a82d306fa0b6c06987971dda00e2069c1b7002602e4007823905a60b6c06b810104e20d8497983db0072151c18a80d327190c5600b84bd08de4ad2069c5471c4e129c069853c81af003c0db801301720f6c2e0831501ae03f413885fb16461f2425c43159a5203fc19f85fa81af003c05c8013036e0f6c08085c106d20b4c30a85fd104e035a138c3f11045035e2e0816d0072151c26184b9002a116c23b827125520d7c02b80b101ad09c69f0827115921f8c4c98bc5119a45f418a8a13155e42644fb8b6b14590da62f985f501fa00e419fc54728f904060db80b9104e003c00983db006e00cc3cc82390bfa185497983692c46040400495831272037ca1a81d306fa0cfc3ab8b2b0d16063c0d68e412a325a94b17433f87fe0cfa1bec0130b663ada0e9c16d0b820df2080c36904721854019800f036e004c05c83db24b22c4c0db801301720f6c3cc82390066003c1b492590c2a040459186a52c4617f441381d3087202ac5c481dc87ff51344c98991178a2bf45c983ff17f910e62e0900283a7501c0e943698172003c21c427194222b048dd947b0fdd08e600783650025074e8dd8368801f003c16881b7002602e400781d304e20b5c003800922e217f4226863f104e07741388615207e) (ReplayFast.packedGroup 6 0xf1c13f921686972eb40b9427f933e23c20dac6bf2d4105ce007863f02e6004c92b80990fbe003c313863f0026495c0b98099036a174413f8a3713262f1416a9257153250f484085fd0e1a43ec4a4427f8dc609fc5388a3715220d8c23484670fbe264457e834a86c70d8c3f1837d8662288213fca5b14d628cc50d83952bb60cc45678f25132626444ce8bc511ca2bf449688531f060dc41b9830702f63d7c13f434ba57a28820dac827046e05cc1a58013036a0b2c007862724ae18fc04c837d14e20fcc00792570fbe26444968f17010e0c044ce88531326233413e8a91140e11a419e838f18ea2dc47f68d5d1ede46ac09c887e8697004c92b8a36836b0d2c31f8a71001e189c31f827d0026495c04c87df132224b40da8afd07b72a44510846908ce4af21a5c00f0c4e18fc009925706fa02620dad40f147628d450b85990b360cc404a8097206e19849814173836a2a5c009834b08b618fc313817306fb0d8c3ef434b8f46190c31f8ef51cd60c620b9c82722ba1e8c92b86430c7e003c5358a3313ca0e541a387e31bee26443868afd2b861c140b99369053a313424141b5836a20da164d081146506d654b87df046e004c007863f0f46495c313899115fa24b40da8a3f2746116c88f8f910376577451483311f6906d631f8a710026264449687a324ae191432186271f42116c88f8f912b6606ec14e92d50e0a1c2c012873d100a138c0da932906960b444c88afd1332213c4c988cd0592367c51189fb1302277a164c9e124c2419a0b9c7a3223e3e440dd8a1b2bb6047e19883068027004c414863f14e2047c31f800f02e6026452f82c90fbd07a64c88a912b0e2a4a0b9ca970c7e29c4166801302e618fc08f81e906fa3e3c3f18323159212c4753437d801e047c52f82c99326154c105ca9103a73f345494173952e003c31f811f0c4e542a08fc00f0c7e004c3cc86450c86189c0b986af18ce4574b3386a708b606ec0f1811f05925a3c16d820b03a60d8ca0e41d394d2280450d95db1f1e2bfc8a5411f8c7e004c0b986af0f321a9c0f1800f0c861914b33845b22ba189ca49837d0d0e0bbc08f8a5f06c6074a1bec6430c7e191400981730d5e599ca498c6722ba3b2a1b1c991125a3e8453841738026209c007863f02e60aea181c7df057f2f1c70d42bb952e1f7c154c99313222f1470d89872a1908165348a6514c2381c5354173859a004c31f8627001e05cc1ed8c672d1e0b6c10282d706c61e641548a8f057e0aec55a8a0d060627c215dc65705750afe53d8a030606279a15dc5530872244c9ff8a2a85530d8c5208a3d146a28e4747824b8cae4c0a102cc670f320afc0ec82390496100411182bb06c2128c1f98241040a1f5a125c7991bb2207c154420b9482503c51a89fd049616620b9c00f0c7e004c322817304160d8c41395671f1e29c44c989910aa62f1470d898710e5047e00d863f001e171c3228643230205b408f8127004e04ac9ab85f9297a39121b1ca691466298450089e506070e3c783420b904e0b4c1af83032cee4b7454786570e2e082a181c01b0b8e46040b6812706064d5a0b9c6bb234d004e009817306fa2a520b9c00f042e1e9c321863f0d623ab41b186a703c607640ef88251d96524c24f849b2d1e112c7d3805300aa013c1ae817301aa04ac312437d9526004c00782170c7e1a3c11b83ed0596189c1be90d9146e29c451085532a3a27321beca71151e195c1be8a4a87db1e9c31383ed0d7a28dc1ff927908a911664a781b688ab11541e38459140629cc4f3838f20b511661e385530872195c3538a092b1e06ec1c7891488ab288c4fd8b9b13bd10e61e395151b121f6c22d88e1186e1aaa1ffc7a720310fb64128add28450df62a9870f1c250d8e00782170f4e1a3c32286430c7e1ac41648ead1dd2524cb44868322562094b128e3d2b4d004e54b863f14e22a4c54a836300260b2cb398363046e189c51087df132224b47d085530b3626644af8a9116f655145884363952e2a4c31f8a7100260b3411b87df132224b431382cb0f4e3e8422d8afd0c8a190c1b196672b661ab46d181bb05a24ca441b842307ca135c7de9035179a19f41a583699d1a28da1b1c7df0aa6264c19fca8f0cae244a181c0531c890b26359966708e64d22009ca97152618fc5388013046e1f7c4c985531f9a2a4211bc00f14bd086615593ec8027004c007863f0c4e1e9c10c8237156a2aec5088a4114d20e3c1648aa3255a06ec0f181d9145627d41e39692859329ec2a987a70cae3f446c489f508b608e211bc2190f4e004c007863f0c8a190c31382370d664ab40dd81e303b2077cb338ac906be3e3cb47845b13222bf449688871c2a127c24d804f00a60c1c06c83c7296908de3ef8991046e50645598aa1052b195c43942378c4e1f7c3d3823714bd0866009829504322a5a15ec38d24450a5635982d906c5092e66b8c4a84332a5400786270c7e1f7c3d38013046e086211cc6c121ad08de4c8892d1326253c53881b70aa61b040ec859908b61aaa10cc7df1326253c3d38a651402298469e8a1913c906de5498a8f18de281a009c00f0c7e189c00981b72a1602620dbc013001e06dc0d088370bfa190c31f86451ae2003c3ff86190c2e40fc11b8219152d08de3d391a70d4e3b2c0f1964e8433003c31f86450ea61e9c2e386271b46))) (q (q (ReplayFast.packedGroup 6 0x3c84033899310b220ec0de886a87db0efc9df434b8d82329c19fc7df08b2264a151c7a500710a6600988230f4a209c028829905b200e407e91710bea17ec15d841f1006201c344826907150a660098051001e00e407e85f50bfa32ac14bd46f14bd0146009800f00a2085c34792b30f4e0a7c4148825052e0a640ee94430e161ac43f494370a0a1d7c2d585f5004a494214cc05100260a5c007821700661e9c34792b305460cfc01b82a10b561fa45ab4297802600cc0078051042e1e9c34792b305460cfc01b829703ba414c88f4297806e003c02882170f4e004c95982a300661a3c19f931f104a0fcc128c93903e3037c0f1c401146d014654b81f107de1e8c0f18a711b82250c3ef8993178a004c14b83ed03e21e8c1f781e314e237041288a9100920a640198037146e0d2c840870d27ca522c3eb84951efa25940288adf0be90d2e4c88afd1326253c3d18dc104a20124654829905460f14b118037145a2a94a8c865506620c240438b890b56121425384a104464d340c7911c84a307743e6944283e31f7c1f78297002607c43cc81e307da29c46e082992c460f1451b8993178a0a8c128899115fa0d2c472846b872a4d8a1a5c049006600dc516951906620c240438b890b560d2c24284a70b76089c11181af06c109463ef800f002600dc9f085d1040a2a440198993133226445e2895f15fa386c55b8a2d0662244c8a98309010e2e242d5845b069612142dd869513b21ddc0469300840b29ac5198a6514360e545678331132626447928df711ca2bf438e871f06e63d5c18441f1801e004c0f1829707da29c41f787991b820a8c1e29623006e00cc19f82a112722e2406f845b08f24abc1028a370fbe264c4cc8991133a2f144728c3f15fa214c70d8a4b145a2a9442b8987086a0cc41288c491226124c8a9817503e241ba200ca9914422a4c54787170ad10fbe41b83ed8802004c14b882708d60fbc25b83ed092912de00987a31b820f14b118033006e567c40185f5059e037c56487e11326239497e4401852e28da1dfc3bf2486100494a84b887db1e8c411829f07da510a24ac03325060032235ca950fbe2a4c01b803300260a5c1f784952c460b5c92c8d8b248613143b0830108d6012413e800f13262664466896712be12dc32e86970d2a116c5c485a90146173c25e801703da0b2c51b91771cba1be438a8231039a22ac451819f191512de4b388cd147645dc54e82cb0d0e3b3c5054495952a2a4c24a8acf2595125614b83ef08d626644af899312ce004c01b8049006612545488d0508b62c642628d8b096d0d2e004834a896f30ec72e449593222bf44cc895f1326259c0098037092a012401984b7099e3704151829915221d8c682845b16322e242d484c52b0602ac8bb80c70192089c8b744cf802600dc24a84b713222bf44cc895f1326259c02480330ec22a44682845b16322e242d484c52b0602ac8bb80c701922fac8b744b79332257c4c9894f006600dc51d84671a0a116c5c4958325a512c651b84af878e288224ac00f14c628ccaed8a1b06621f9c4cc899112be2bf4682830908b647ea235c3ef052e00cc01b8013001e4acc3d383f305460cfc1508939171216aca1a84790b9e034c9ce93491f6e467a233ca31191e28e21f7c1e314e10a5e00983ef08ce20dc169846b046e0b3441381e31592004cb439257006600dc5388a9514422a4c5a187e10cba34a44c989991322244c872895f15fa155caf3869508b62e24969808714960c24231829688d7004cb438a9085771ffc87c41e3952e0aec00781e30026125452f846b0f32588c5488a990947154c51b8a21159e0f1c4c98fcd133e2a4a24eca371926288224ac01307de119c235c1e3106d119e3cc882286332d6c0d6802a8577003c0f1858f006600dc00992b3106e5a1c3d382a3067e4c7c15d92b3054600dc0ee8c4d063108165358a3314360e541988acf040a267c4c941e3904e078c11b855308ce12542c7800f0132004c0248a370fbe264c4cc8991119a257c57e846b1de638647678a0688d72a442c7800f01322a5451b95f9152611ac6824495846e078c2c7800f08ce026413e80131016174424a87a32c460f6e2a987df132224b457e899912be2a4451b8a8f07b619542cc90a316f6470224ac00f0b1e078c23380990fbe26449a88a93046e154c007858f03c6119c04c87df1332257c4c88a9115fa34142c7800f013228dcafc846b85960f6a233ca97046e078c548925715261f7c2a98fcd13251156009882288730cc43f389991322257c57e8b4525791006921939686df1b34b2b425187221014128836e87ff3ebc41f839108090d8e1c8883e867f00241a586ac83c708dc2a9858f00264acc1f9829f05460f143d38827006e2a5c5108a9506621f8c4c98999132225fc57e892d0612025c0f1845b0b320d8c004931f067e2a4c38283eda5aa200cb04436380265a1c95982a303c60a7c3d3868d04fa00cc01b880b06964c7c241833f14322a4c4f58705056e1c343de87870f750d2e210925883c71e9c35640138c861914009803882e71ac4b334013802605cc0f1834a84ff09fc54a41e3801e085c41288290f46495c32286430c7e078c7c886a70d621af424182d709c64c2c5a695d72472569a1a5c34b0026495c0b98829146e2a540078217036a1e8c13fca2113d6) (ReplayFast.packedGroup 6 0x2a5407e89390bf62c8c15d84c52a9a2edc2d4917701422a3c59585ce80df2a5c138811d002610e4037811f106d12768408a36823f13843d08a550bf603d4738406f8026014408e811f00dd0f6e7d98d8122d501be08e800f087209c45388a5f00de2a4454c849d09461e2c54a406f823a09c421c806f00a21e6c41b86af0e6a182c342406f8026014408e806f023f10e49c7852080df1744405800f04e201bc08f42958ede0a5208fca7107b6297a037c43904e20474028801327661e6c01c83c51952496c0a8883709e63bd43538483037613dc08f87e3289a0c8c56581d500de375a08fc99115fa047c51044f795921f8c4c88afd0e3113ce3cd86b90d761f342418705223e12a60c481e4894b1e8441194a91952252a21cc11d08721e8400984e11f3912860c7937a887329c408e801304e2014421c84a1001e115433980491c32063c252873d23ee1a0c225842509524142252ca33264a2802250c11d002610e43ef899912be12843b0823709e6154c54786550d2a116c252894a89e7004c0288455152112860098051094111569c793b2887304740098271001e11543cd804908721cf43398e1923ee1a0c564842508961f8c4c9892314be3344254c5fd22f510e608e84550f3609c421c880b0ba20f6e1ed8a20894b46bc49e85fd1a8510e600787df1332257c3cd87611466286c5318a611d3e1a54234843888ab09c408e8051002608dc22a80490c7228842e8880b04e20f6e3ef899115fa0f6c5484455823a08dc009845500a209c41fb815124b632a41e28a2106621f8c4c88afd094a30dc35344a586621f8c4ce88531326248c84488270fe6174419887e31326248c4ce885313222bf42a98a37152a0da45d181bb139a1ab424184a509521b0406a89eb00ae25cc6658575072213da1edc4b107b60cc40e5830684e309c408e84f326e220da279c54507e213ca2a2c27100260474290d0d5104513b63d084ec84e3047413887a12af509c60098271023a13cc276c4e109d913ce028803889db2bcc67c8803047e1c1a25bc3ef13d5129e19593028803217442c884108020254804430381d60dda08ec11d152d0aa66108822823b29c408e87de83430cf4503411d846e154c0f481a1055204740288013094e12dc41b879110460f141fa803920aa0c0c2fe8a93146e0d244f58395068e1f8c6fb899d0e1a1c5c4298a8f080a4c641558dad0d490c0e3c8830307da0b2c7f744b78fbe264c5e291411c35129e0d08a988693208c1fa93d515e50aa6169811c840b28ccaed8204823b29c4510811d046e0cc41a48a92823b12dc00781a100a2004c08e8a950f22208c82082a90fbe264c5e294df0be90aa65218a2d06621f8c4c882a915fa30e4957411d8342129c54987df13222bf4009879110460f1408e92af099f06ec1668718823b1f7c4c985d1178a253c54c8a8f0e2e360c659919d0cae047472744b78342480a24ec49d1531129e0d0883689434e3c41141a183422a5a19fc8271529068654981a1001e297c3ef89931522197419f4495856a1c543dd44598f761ee48458fae869352bc54842958396479a0d0c827152a068454b424b871e0f241178f231d69068614a824b08b206841a4833d1d1e0fbc4df445985960a520d0c1a115250fbe8d681db07da4e145aa41a1801e092c14a81a1002601441f7813507ea0fcc411876114be281c3f1899d10a626644bf8993119a27ac15b8ec319a60acc27a8a37071e3c4c7f68847263610321f7c0390f4a208c1e283ed140e1f8c4ce885313d63ad451b43ed83b64e72125c29500a2004c1258349067a0fbc1fa83ed059628321f6c00f08b20b2c747803914120fb43ef935f13fd0fbe41187a500720b2c74783ef137d11661658a0087df076c9c2424b801e297c5388a9304962a3a1f6c1db27050a564138a95152e004c02881a1205a0a5401c83ed15920fbc56542b38e2a0acc3dd440190ca20ec04a911687db28840d08295002601448168039046e100425887e313222bf46cf830903760fb43b0845907de1f8c4ce8853133225fc4c9892314e22a4c19f89eb21120254331866512e6334c42083910e26217222cc7e3133a214c1f98a071d6a27aa200c1a1146d0fbe35a966520460fbc2fa43f38d6a59942fa80f1179a18442d143ef81e22f321f6c0510026208c9ce86a0877f3ad41438370852b2a5c0078a5f1526003c14a83310a4244d4511433fa1fe29c214ac7e3132229c4547855305290a664ff93d1086a28220d0c2d30026209c028800f05320f141f881a1103a00e498c8515067e0b3454b8a9514be2a4c5038ac91f1e2674429899912fe264c49183bf005a1da415787bb080a102c08a870d0e261c541c688090bfa20fc44b8a71190605a21dfcf8f13222bf44c98a71144227ac38c8553217e32740de8ae1122602547f1433f8d6a58a20d0c827152a2a5c166882705320fc40d0833f00a2004c00786c10072415423b836f077e30521a5c2d906960032069c00f104e034a1b7c1d52c6d0d2e00790b1087a1ea20d0c827001e068214cc01310461e94694829906960b6435982cd06de0034220948686970a6400988230f4a1d84413800f00a20a8c07e85f50bf60b3449c8b230bfa201c3ff840f0716093c11583ed0d820d2c655885115762acc5149419154227cc5078ac90fbe31e432b84370db2)) (q (ReplayFast.packedGroup 6 0x34c3588b95002617cc2fd867f1c7a03c4817802a81f7003c347902d042d034e0078049042e004c06980fb023e0a640078049042e004c06980fb023e1e44042876114421a3c51b81e3078e037c06b85fb171216a426280870fd2172c35488d903760c3a07dc0fb010a0124414800f042e004c920924502ae252c9c3847325ad055e02488290026003c0429245248203ec06980350d1e085c12886bd1052513c23984b90b8a07ea07dc221103a012441480d3006a0214007868f042e0144009924103e2055c2fe85f51dba03ec11dc4210905055e0078085002649043b0804901a600d4347821700a2093407d89390bf617d426284d70c4a04ac0b0809f0b922a542e5897b289e055c3548c0f03b608ea0abd44f0d7e43dc87940fb8eaa03ec07882cb05aa0ef400684230abe00ac0ab82a18d7e2b52126c04901a61d8400780850d1e513c10b80130d46035c165815506420d4c1a8895304772c0454c41f1810a0124007868f002608ec2fe81f10be908ee007806f80de297a110c04901a6004c08fc82307ea00d40078217221e4832069c00f00921a3c10b805101a6047c01c40d381a60214024800f0d1e085c028801310520fdc11086bd00720c54920924516d1088600780490d1e014406983f7103a20a40428217002649043d4823b0bfa17cc1108cc5253d08ee0078a5f009202144148a9514e22a642a99671151d08863aa800f0d1e17d42f98039001a134c07a802b04420b2c1de81568443003c34782170d7e0d220abc2c70499034e024800f042e014400982a310450216412804880df29c45498a8f052e154c32b8fde80932a5c0378013009202149688dc101a6055c18d8b8881a7004c037804901a602160378085009208846e08797106d0886009955105b213748b842058d5e1a92042c01300de012404282d305aa00d4028820516324dd466c420580de0124042815788f6252a08fc03505f10216024806f0026034c8c9808481a74b44a548dc0810b01240378013006a055c5c485a9010a16ec636408580de004c024808502ae16a45c4805105b2034c413811f018e032404e800d059a2b9c5648da30fc650bc4cc895f298d055e29c85312441034e24087a5275d02160248013010a13b425240858092004c4138035010a034c0ab8205098a1f7c4c98a9512ce2a4c54887630ad9081616b925882af0b4c069c04900de004c01a805101a64b441fb8dc081a70214024803500de004c06994a7023f003c2e78e5881a7012403780d30b7655aa042c04900de403c24087a517120c7c0378013009212045c4803500a240b463684810b522e2401a809d0b760d2a024c051002600e40428049023e0fd4290411f810a047c009805100de00e40248ddd0a4232a40ad8157171217d424293490bfa0ff411d411f810a004c028806f007201246ee800f27661e6c22a83c51952056c0a88157106e3d042d585fb0bea173c26d8625025e4d2427b919f0376434208ed34918e90126037801300a200e4024815b010a047c654811d171212141fe83f5001e10e2024c01300a201bc042811f023a012401c800f1b820aec1028e190ce647dc34183fd0882112c0c3894b22f6003491a8619014a55fa102c06f00a200e411080a917120a84009805100de021408f811d1b821d8401c822101522e2422d800f0fbe26644af82051326233415d848510da4da42fe82cb049e2a445038cad151e0fcc19e8f21033220e2110c085002601bc028811f007208845db808701424cdca26899115fa09c2110c0850026003c0378051023e00e4110847107fa10e69a4854528990ff605090868443047404282210fbd0aee37d8f948443003c037801313222bf4028811f009200e48f09125090a21b42e7800900161ffc40181eb2892061413382dd04420aa61fe8a9084430d54110420594c63004530411d80260144042811f00724ecc22a83c519524ac43ff880710064d2456487e31326267446688e510a6577a042c01300a201bc01c811d0576370415480490f5a1f0c04280a91712081425182a188e2252a102c06f0026014401c808501522e2422d82bb1b820aa43b08438810b01bc009805100720aec6e082a90f5a1f243e1811d0092021400785d1040a0a849678bb70b52553405081550b9e51342fa84bd132617f400b8bc5119a51ac3459023031e58bc5b342a1801e004c037805100720aec6e082a90f5a04743e180490ec212bc23882a1127216ac07d85bb001a51341678545932613ce4668c74895f116c21c84a398261a0a21cca9127c20fce5c787de855301bc009805100720aec04282a88577056c0ab80d717110216028806f1b82209c3d6808505334ddc5c4823785aa0b5c9bc408580a201bc6e08013104e1eb408e8039001e08dc15d82a112722e242d580df29f203ec078847926f2173c1678ac9010a1f8c8cf899311ca0fcc51b8299095e338215dc05100de370400988270f5a1d8408e8039001e11fc9678bb70b521314aa68087014205542fa85cf266e51343ff8b2b132626444b38afd146e32dc5138a2322ee28a2138ca2109620c2208fccf90e8a3d9a08ec0510026003ca29811d007203f473a800b127104760378051002600e407e85fb16462edc054801300a201bc01c80fd0bf62c8c5db80a1289a264c4b3805100de370400988270f5a1d840078a930072) (ReplayFast.packedGroup 6 0x49bc41285b50fe20d440f580a500322e7c4158515089e111c2ab8d970be22d7c2d6853700e606b40d2959480e7111c70c86851dfe2f343a985cb00e619442c2800c8be3568c4ab81a506de07540198e190f5e4e720f5c5b502521fc41a8926f03d6145422685c70aae365c2e7c57912ad155e10988032729145609491650426200c4dc41eb8b6a04a45cf926f03d60c762c4804f271907ae094926f0b6a2e7c3f8835103d62094415843f063a2dcc5af845b0c4e14549f091730be2109455f8aa715622ae487091a08a2b07ac5b98475104a2d7c22d85570ca200cc3d88449256e10fc2da85cf00ae45cc5af862703d62dcc22d85148b9f2c842c345578c4e20942da81f30b96015c77f94130a2b2a6cb0689b519d2155c87a8a910a2a28246a68a0e8aaf28fc51c8c031475145628a960d136a233c2e7431d8b6a04a43f88351173e49bc18e81f30c263b840ae8956863b04a493785b5173e1fc41a881eb087e20ac18e933d093e155c012861d1b2e568c4ab858580660b149a5455783d6112418e933d256e116c21f802b00a6021c41285b5001a01fc2c388032b3a0b649f08a9b2aba182a18ec087104a189c0ae80ab05b62a6ca2e960c83d716d42af85850b8d04a6412882b0b6a1b2c36a87eb0d7e07ac9a2809d01463b6c68185c70a6e38c484f903f0ca2341c1fd820d0641027604e821322ca365c03c80710056143c221800d05b2184204ec8250b6a155c2d685a9010e027405086270252536c54d4129804a2bdc18e8129213d0c760128af70ca214cca71831c8bdf17f48b245578052209422d91251fb6155c8b288030c42516454d93e12aba17bc40883d3144118860148fdb22ca200c892845b104a2a6c18e955d05ba002c242853716be021c9f0860bac0a26d446d8ce90d2a59bc5058bd514490c766c9959d001907ae35f86d50d96209441585b5063a45942af909f10060b3416581eb16be16b43138e4b08b6449438193e1153617c6aae85f08a2b276c4e889cf13aa270c87a8d4c83d70c748b282130d7e16d436a855f0fd606ac1658019059e0b3471886cb104a20ac0438c6d006605740f5933d043e116c74493e10a2a276c4e889c313a643d4a1d45158a2a557451b85ef1a7d17c672885ef936a33a4af84515957e2ac455c8f2d288a28ba18ec6bf0daa1b2c2e3858505961b5435f85c70d961614053831d267a3f6c013861b00fe365a18ec5b50d961b546dd85cb0d7e171c2c280a9084a1fac412882b0c4e392c32880370a2a0c742c3861b0426200c229824f15b6103c1698a9b0bde273c4ea8fd513a517beaae93e1152217bcb0f89b5136e33a44bf8a371496281c6f1805900c22a0454a8a9301ca109c0e345efac3e26d44678a37140e173e19d8ed0863b029c00c807f004e009422982c5001606e418e821e8b9707cc3098f968b8f16d47fd8b5e8b0b16d42b78579806a0574609933c8adf255c0558587001215b630d84528abf16249c6804b00122d7cb0e85ac814b455c5c08d69009602940f986510a5a14ec104935a8aaf170c8bf454f8e4647921e0cce91846236c1e0454b8ace170c8158c5288c7117c2318ae28a932a545488cfd1535151e9258a988a8b207c9c54521a0d6198c39744f785061cbc276c665122513761d2863489a729b49669634897b1084257d66309cd0ab62028407055a3042252c15d08a9128e239844109791156326800f0ca504f6007813c88a315542a98a6e8873243c53f40b1801202c21f2c07d06b2170c97880dc83f307e4358868707ca06a416882cb26924efc2108ae907fb17cc76e967c87e71554546434b8e7a47dc1a585390d3a1ec489295d686971c0c3828421224a533c35a86892692247a1a4ce51185a58ba18fc3a5056e43342024315874a0f4c63b8117135a233c46d885305c6431483a430f86760f4c79982f991b6045a170c81b103a0582163c00f0e16063473692bb006e00cc99342bb8b5216b4323864900a6003401c87a31c690a8e3d0879b09090a6681e8689036206a41238503005509feab79368827704ec09c830884a3198c489413794da49ac553411f801e20d207dcd75191d03c63d1962281a70b843f040858d6a408a028c1370216234a024c71d0e3e2172009cfcb1af9003e007801300a2012410b868f010a034c9d9879b195203c43588ead1bf2047c22a925b01f62bac72b93490b5611440c785bd0d061c3454c8a3721020936b528221928e281a08fc00f042e11dc08f40fb8092003c10b80d30f361a3c07d8829010a2a6413f8a3681f7003c024821701a61e6c0788ead0d1e004c9d98ca901f6120c02883f70d621a9c0dd83c5010a55c40ea800d25620b442fe867f1e621c143868a991442320418388d9178a5aaa078c0490026003c10b80d30f364ecc41480850d1e0144110904124b603c42fa85ab049a1fa435340f1801e012434780510026085c06993b30f3602144148221208203c435e86a70bea093633f94371e621c12110c45509c23834947955281e3021400780490026085c069879b0d1e4ecc654805101f6496c1fb848302a2447c35286bf0fd21faca40801b01b60624382870d03f5034e0098049001e085c41480850d1e034c3588b950be617ec078956483e30e5490b8157a1d61ff208fc00f042e1ac482a963701f62d6416b93f881e3003c0248217010a)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c0488cb119be0c2a26ec3d3064a137234fc62b19dd1576012823f25a909462ae82508d3b0d5c176467fa8c21fc233ec5890a1a365a33cc6270691169e2d3815d2ccd19de19c82b703320f4c6138cef136a41640de8d75119e224c1d083a31f920b9c32c8b0e82870bb41a68142814b0b2c1678c6d26f20292339c5b506b20f9403d906c8cd711e467b8f9f0a5e0a92326d2d91d0118fe75692c70d51182e11b91ac8a430d44711451f888e162c78a868889ef2f14491855521ba1fdc2b88263023213e442c8847004621e447f89710a3e182c03484f70a42244a305c0030cd610ea28fc9230aaa15c427c88f9086a10a439784f700d200fc48986e725cd13de491857109f23d3c27b883a89a3000c01f92e71fe6147c268460985a20b3c166800d088e0a647ae45cb9d5a11fc77c86b11cae060c100969880a301442e4c829153501d6012862280a30b341768357069a0d6403a827d0d6e01442e88a8f287a28dc4e689a90b92125e46d81fa80a3202c176834d0c861fcc1ac832300ea014424b943d1f5a288224bc80b0c861fcc7458e51136a26cc5e287fb172629c4305863e80a30bb41ab834d101601441ac85b50b950bb603a827d1f8620a4415849705da0b343044621845e0dc21b1c39306c5182654d8a9914be50f451b89a913460e5449288db1722238c30485d10c4229c4668829721b20b2c0fd4621924a0f3452f85b90c9a1f6469f8be106e20a2ca90460994be3a2c54085b90aaa1932176c82b105201d454c8a9b059a0bb224bcfc3105620a403a91ed0b6a0b2c54c8a71139a288416684971f7250f22e5ce8b1ca226d42c8c8db0a0f29c40fdca21139a2e8c51b41a3a28e598c8c14075859609f435b807506ae20a45cf882b03f649bc2da85b90a8e288400c868f034628dcae985070b22386c77a847f269116464d18b911c9a2a6a283c5470bfa189c2fa94d505a24de20fdc82b15321adc03a8b9f03f6170c13e8a8f1056151c3478829153656049a48a37072a151c2fe850724e61fe431389a9235e598444945078e1a1c5c87d8a9283f720a4415827d144227345388a9b07a62a64547849711b2236c47289b510221d8416681fb146e1c343fa871706e23e1c54944979e662a6a03ac8290bfa125c2c88fc306b21adc415827d14422a3c54d8a990c420f4c62f8d9722ca01d4212800d22ae319c89c84530052141c16185cb0fad164635b8497105609f42e185b505a22a645108a8f1536273453883d3059a0b3c79981fb146e317400688d90fea1c5c21088e506e22a4c1158b4e892f20a40a1c82b00a31adc13e8051243e163c3d98a9b13d627345108a5f151e2a6419783d30ce617443478a37072a1724304849711ce23cc4da83730b2239445f081430559125e51089cd065e236c483836904e2429c0e0808716de292c14b80110926125c871851715f11726510832f0b9249c493d89a90a4a236c85382910c6d19ce35b8a2107a62a6413e8a8f14be151c54085550b9226a44d18925172220443b08f410c9b297c14b85708b9350f43fb8d830e1a2a4c3c491110d4e12a4382405184fa01443478e8b1056151c2e48a71153627345108a5f21b2309c14b928d136917c66138a1c8b93014434784511d1629c454d8a2115020f4c66a8c23136a4402028c82b2b02014486c89eb14422a6472085f080a309f42e480b310562a6c538864313d6292c5108a9914be2a3c14b8a37072a0cb432688e711e626d41b88373080e58145f0828b00a119365108a37065a249446d8c23112615d41b491871d6642f432c803d0382210404b88688b931adc2e486208c8b3cbc00784508c7f45e451645599436296c536855914ba440c5bc881088a318fc2288a5a8c873cb487a95a88c6b3984562462587a6287a13ec2cf05964ec4312847f0d6e4ec4312841d0d061f0c957827d1441189635b82050c4a18d231fc4511b8518e687a83068c6b316c1024633872a1ff2312c7c3204509f60dd83010d6e002c20e847317421a0c4f581e50e8e1d5c196827d153220a431282cd06d1189654d83d302120cb45258a7111b2236c49188f3136a16446138be11b663a2c570891b107e297c2a991ca8c4318846078a210fe20d644e68a71012220a44158a99173e27ac19193490d4a17c4353841d08e606ec52585890022015c4404621981e28843f88359139a29c44148a9b07a60c8c3b08811136a182e46d8b268be32734538809115360f4c52f8d6311e626a44da8591184e2f846d98e8b0d1e28dca1e83950c120ab22e5c7610f12204454989b50e2e55822c2c6d1173d155e1d289a68693309c1e9831d9a1a26d2094c1290c4e2d7c043831d2c5e17f46cb8057208e2ef4b57431da7ba26a2094c5b50252015c2c385fd0691012e2da804b0b0e162428684530012107474380ab014b05742d4404b8b6a0294313933d16be012c9c6807f083a009c22940a5814a232c5c881eb9c3a2a6a052c0730b6a1fc41918057014904a672889b5119e0296b578a9880e716d441281290fe249bc5cf835103d6029403985570c36184c2da858517ba19440ae85ad08fe114c18e45858b6a4cf45af847f00a6114c9c6456f91de2e4447988db1ca23b9496f455780e604a493788250b6a1fc41a881eb014a2e7c8b28d970a2a10742298027009e01fa28ac5ad0b5205742b740738252) (ReplayFast.packedGroup 6 0x2d1e19c8314963f1b2c9d44a0fa49646e2506c601063d220e7a18603163e220a4ffc9ff24aa26fa4ffc33b068a277246aca910eab28844f58a9317762a521a5c7a12c2d0a6650789ff141102ae34f882b0e7a0bbc35880ab042e0a6441287e906961cf489287551ff21c0a1a5c5a90b5a057472586510a661c0a14cc0ab05de20ac16688250fd20d2c16585a90b5a0b448aa40ab85de1ac439e882b0b6a209405591650abe38c4166829881571ac422385c700a6003416a818d01561c24382803327e50bbe39e869f1c32235452085b50fe20bbc0c3958b22e607cc5064a418e7a1a0c70c91f7299e0b3464b48d58e7a1a0c70c8447088a107c8fb82cd14811a7e03986cb24de13cc34f898b003223545a6873d1c321a0c222841f1481262e0058009082e16e423883510b5216b40ae8dc891ab01cc52f807309e6085c4c588d510561b2c93784f30d3e00645a68a911526197454a89cd1686281c032833b0aea10943438683031e1c345a788d112be25ac37884c50846116c660878c91ab20ac03986cb24de13cc10b8019169a2a44549865d03da19a4490892b168e235454a89cd15022d0c503833b169e063c342870d179a33ac378825302ee067c4528109099221725a7ccf3140d2d361659230947f28846408c75177a0da234fc073105613cc365926f22e6252c2898a9518ea281c51088cb12c61e32289c6cb24de48c41ab869e89e701cc27982db0a2600349d581d516ed144e2798825059a01cc365854924de20ac005847f0d4a2be41698dc7169a28fc39e844518d2471c2894b4d969a1ebc01a8d5689e71b2c937807310562d3c3548ead1b8e46b45a881bb15f200648fb8adf169a364c00693ad26b213ca5a7cb4f0d9612046a4926f08f20064415893d06a21d84039847f16b206bc51b8c751442232c5c8882515e22a6a5a7c47900e61b2c23f8b59035e4eac006926f0376076c41282db09e713cc46c8a21190241d454d4b4d9d0a2c325a2c2cb05a24de49644b338fd24b22591c4cb2621270e1e389c296432a142aa8a628a2b16a42d6851502ba255c2c44b19a59a29b2589cb0f0cae060451e4b118bf217d42998d9309cd2c3e7a38a0887e70fcc5364b0194ea18ac5424a839fea2a0a57fc30714412be62dc86bd08f22bac29d85a695eb16e435e84791066206c3f885af26ee4d64050835c95e71c3c669897d1aea19a437181ed036d27fe4ff8c8f14011d26362874895cf28dc1e6962c94930b3c524407786aa01da571c0910dcd2b7e1ab81af010a08a413981af20d12b7629685a88a5f16e43648cf708f23be429792c29593002cb1d4ac785522ccca634aab888a1a2254fc8c50bc129be9d396631e39295e0d78085179a201403b42c385861f5a52ac7531211294e24c93ce949f14ec22a4a49859a0b44a5282468f6f1b2c3db8e230d0e12cc00c4a418e124e9c48f93150a9237a251fc6b123ee386439e82cd262a1a0c40494cf0a92325a51dc6bf24dd28e63588b1294530d3c9be4a1980164cba50bc735106528363418685274e247c4fecf1d0a6a1c124f9c2d9017b491c76540bbaa1e1fc2036c0bb017a00f403649e1ac6e1aa49979493250123a647487f6938740cc18349b99352268c46d8b91103256b24d2c7050a6a1c224cfc7050e161414272499b9d32309a36ac3a5237d12262408bdd267900562e280150daa507c6e98009247600d424492c293171554540496594a6295c526825b149d15261668549140d1a7e20b80188a93297c2fe868f0c3e20ac412869f150215542a48627131627340328a9b12ca2a524c5ca9b152a0d6c2de8e23216e2a3c548876b0caa224c4da881107a63b64510454994be1a3c54085550c3e209434f882b13160d6c2de8e23216e2a3c54886551d3215224c5ca5f0d1e2a042aa861f104a2a6c4158a950bfa2734032896585a628844b189210ae51a7e1668a0705a6297c347861f104a114441585fd06ce3a2c5408a21152a29c454d8349064a1a7c4b183d32316309c04b809502fa232c4d98f1111f23fcc2f080e908363a724b1c3d317222bf4408914b0ec21dac0dd80e11521254e35891cd03da236c18082cd0551251632f8ed4927b4d740198bea927311345a4414f829e04ca494c473097310fc25c45a78b5a169c2d440a585a2029248dd68d0071241e5ee9666814b029448349158f36214488f489d8a0a4adc44e490f8d4a56f41524907859e5282481c15f1b2923f601c96892089215e2ad885691832b0c4eb8a89145629ec454c62b0ab634da451c99313222f145c887f725f229f244ec6fb0d4918e64d28638912f076c35d8ffc8c7b29a43008a888b2727ec4fe859310e504965e884e10c7a17cc092879d1c1a24d4a5b8af72471221e35d81e49103191c3248479047200e243ed591279a17e243dc7611c21164e5c88afd1c9a164c759486d80124e32435c18303c9215e3158c2522012146798870a9097005476c80a319c6054c91d47fda5e650223f7c6cd180d1f464278c3f19b6380424947b99f8e27a23d8c10702de04ca3d6c50f0b051eae03e8af68f33160c2c3850f158d1e364128a9a8ebb16d423c86bd1ad214b629692c28eab1cf4657474b8d6a1aa238dc1931dc6244a38bc27305891be63a195d88dcf440c3158eba8db3156c3158d3a8da7189c72646b992c61f6420146a1838a)) (q (ReplayFast.packedGroup 6 0x154007821700df1a74419405580fe02043ff806f017e0edc02a81ab06ae0bfc168936080ab015403f882b001e0a9c27940c3859e2d1202ac06f0102185c30c87ff105601fc10b800f054e1ac43a98683034e599400b805517ba030c152852f083a318a02ac00f00aa1074afb82a480ab12bc00680550bf5030e3278bdd161a0a94353841d1296079205fcb67001e01fc1538a3700de003c415807f054e2a541e694390a9901be04087ff00de01fc10b82cf03160b449a480fb087a02fc2de93790b5217ac21140bf905601fc10b80810ffe01bc07d82cb001e062c15380bf026e030c26940fb8d622952061c00f14e2154c54982dd034a2a8205fc07f00de003c153882b042e062c05f82cb14ae04dc52f8a710aa607e2037c081031618643ff85fd105601fc10b800f054e030c308806f0d621d4c3418c63083a0a945ee95f6818702040c5882b00fe085c346800f054e50c40f68a3b0d7e599409b800f15262a5432190bb136a35d414c80c308ce28ca061c643144242ec4da88db229626cc47288cf1aea297c1c780c324460dc40d28286817f003c03f82a706b60d64a1840ad8b5640fc06a4081810201fc10b800f031603ec16a80ad00360b5c35f81db001a0a84b1b842107f902b607d82cb01f601fc10b82d5001e0a9c16b80ad017e17cc5ee83fc817f20ac13980be815b03ec03f821705aa0b5c0068081031618441a9800f054e530c57487e9283e12942fa8fb7015918461a982170b7a28ec05184e78596006c42640fb8102062c03f8217001e0a9c07d8a3b09ce1ac490f8d9316b2061cb4c44e7801e01fc15380811056062c5498a9505bb508c321894d172242ec54d40fb8102062c415807f001e0a9c32180fb026e0b74a0c854d136a35d452f855314ee030e2a980c285bb20ac03f8081031603ec00782a7026e07e65498a8f034b190c54a86571d32153209bcab90c8a04da07dc081105601fc10b80fb06b6003c1538a57034a0b7402a85f904e62c4209bc137157d03ee0078081031620ac03f8217054e07e407d86b1146e3d4456492c905a24d24210847d07f903ee54784d30c862a542a684e7282e26d407d89f083f3003c040818b00fe20ac55c8abf0c8a07e409bcaa7026e4f1a0fcc00f054e52b410b86b103f22b24a6792c90be614dca49418b80fe085c00782a721b255c4a18408181020b440c5454da1762a4a279cae71535139e5268a51135e278a0c5c081031601542fc436f86a242da0c5c00f00fe0a9c0c58081001220ac10b82730e72139c2988bc90d7e1aac0ed882b00fe085c00782a717921afc35581bb147d09ce28286108317020403f8217001e0a9c16b82d100aa17e42fa8b111dfe009c51c408180fe020400782a72b4e01fc10b82730d620204279836f031658da1b7c82b00fe085c040827309e6002c1b78017004e1ac42a6867919ee061c5ac4679810217cc04086539dba1152279c6b1001a3b742f9890717ba11fc22a436f80fe085c35884f31dba17cc5ee8454834b1ac400593a9034a0dbc0ea8b511692038424f87af2cf2088a139c82b010209cc6db8809024617e213bc0271b6e3ef2139c08100fe003c15395a6810320ac007807f042e09cc05f84d70102202415393491b5109ce040807f042e1ac435f82731f7a135c9a34081905601fc10b800f0a0a02fc35f86b10eb236dc3f5808104e720ac03f800f054e2f2205fc0bf228e12ba07fc47f0d4902fe29a87af0e7200ccb44407f9056003c309807f017e427c8b290770b861fa42df9591098a19e4404870d01fe2f343a9807d254e189c3278b0d03462a6caae96851c0a26ca07fc61300fe02fc83b95910cf22024282909f0b8620ac1398f850ca603fa139c82b017e427c2df85c3003201fc3f486130cf2202483b95910a0a1d6413b87ed04e608a475482cf059621f45634679817e427c2e1807f20ee1fa4415880501ea1a2c17a86132b223e1407f8da90ca7410ca5e40f5825a09d417e83ba817f01fc309882b27b64edc0f98d970b861fa43f685bf0ca6113c05f81230b4502fe0078613276e02fc223801901be4f6c4048bcd0d0203d417f800d140e0b540c5822529ae28dcaae8de28ca701fc9ed81f30b7e184c9db882b1b763b744c485f2817f184c223844f265e168c0c595e480ff2a4c03f93e6813b02441a4407f859a184c007809d0b6a170c05f907710023e1432790430ca64ac416d807f229200941c582d9049103fe03f91492c3102fe04e85bf16ce184c21293b701ee243c6dd85f30c4e3f54547409d96ce184c166882b001e160c0f98425276e03dc07e8f8502da243c07f809d05a602fc0398dd31b7617cc3139685136a33a47ea93ee817f51043878fbb20360f4c9268c0b251102761668b670c26160c9db80f7121e281c3b2809d1d062a3a04ec1f3059a184c2c193b71f0a02fc060808716ce03f407b816d121e03fc50382d3105646040398c2b013a277c33c940c81ff184c2c193b701ee243c07e816d03e60b347c280ff16ce1d9416c94e1001a189c21f9313083a0b4c38689070fd61afc00d80db010e2da44ee8af314112da66ea834913bd2d9e0078a9a921f113c5e6931690fb00340079077121e108443e4b5b838a2d5e3b5912296ab1a344ee8a151e8a2d3e1e9952493d30c04346925f07a651e470783a5134207148f8860113d1) (ReplayFast.packedGroup 6 0x2fc15192e4862b51e454a953f062a27ec4ef906114490c56a8a831516aa282a18acaed203a0e944d180871b9e2e44313881116be10420b1ca9502c651e418a8a15151a27e45178a6d064e283218ad479062a287c4fd89df1436497c5064315aa2a120c7a2876b13de105418a4483aa2a30bc20a89e916a9058e0b183f3a15a2b120b1c0bf02c60a8e151966e817f02fc4fd42a38ed60f4c87789de82c72ac450a8a8d13f228bc1f98a6d0c0240a41e890ef079e499402f876d1df5014e0b1873d07fa014c068903d02121cd438682a287eb155452f42a38a8e2a6454a8a07152228844f58a5f05461fdc19383a51cfa0c7c3b6876f1352302402f83d1124a06440ca842c877b281c4e680651a010c4e74285a882c703440b186c905aa3b2c220894882c7058c39e83fd00a6187c068903d062616f43f682d305ae0ef41fa431380a603441fe873d0e6a1c3454a8547140e2a644f582a30fee0ce43b089a9063e308c1e2908d2a01058e39e83fd00a6034439a870d06260d4c54c8a950a8e2a0450389eb14be1fdc1d28a0f056e0ce44d6805710a64f040b1840c8627014c189873d07fa151c068870d14e22a645039119135224948d98a5e86271cf41fe80530c3e034481e82d305aa0ef416b800d06263b2c36487eb05420fd604187b100660fd405481e6862719ec20e87f1062616b2029c48300a6034416a82d7001a111c3f48eca8907014c81e82d51c620b5c87842a3952a580c50340539aca0ff481e873f090616d471885c7088e014c00682bb031a4adc151870a89071cd439e903d01a2127c2e1807900361c3426080d501ba4f243f589f3077a120c09989a92a6a17f4b55951e898340f4068849f095f170c03c92ee893f29c45108a4b140e2a444f586a1139910f649782c7978a52c206ac0790b860352068c2cd059610f43a0903d093e0d5c91881af0f6e388c98686cb0a26034406380cd05fe48543438123299e0b1c170c7a30f420b8401c449f8e7a0b341658735093e2a52252ca3714422734a8e8a70893f288451b8a991522409c4f54489a32a28c2241c8db0551119e315930e887b1cf450b4415a786298a208c76b16010b06b5082c087fb1cf40078a1685f3138c22387fc85bb154c6a342db85ba0b6c34742dd801e1cf439a882c85b740f407b874125e60b462fc84e322e50b0601c879d18a10aae49a8914854f0b9c2ba84111ec10a86051835309cd0a6603c86150b0d09ee00d8673217109ce6dd8e2b22721c0a137c2f9229508de1968199022f045c1d28dfe844f0bbc02a4225854e12248b9847f0b4d0876005847f0c7d082635e8bf9104a2bd2103c6bd08f221ec5fc41ff8b7a08dc56b41f980e620ca0f1c5bf017506e65488f39153506ae0279620834f16d42c2406f9b9601bc660407f87a63dda037c62708b64cf2027c055001e01bc03f8101009e16fc00c85b500aa003c0d587ed0d7e069c41941ab809e01fc08081bb03b6281c02a8a990442288402a800f0356236446d8bc5074a081c3fc83d32cb208720d5c30b20ea152a0d3c227044a286416081b8817f0f4c50a404f809e1d8403f86bf216e0d44191916d020201540078a9910661e4c9b681ab03f202fc35481e3265d02fe00781bb017e189c0ac81ff034e17f413d4207942a18d457641ff93462e4440789db14fe165451741a78fee1fec463863524ee505205fc1d5034e02fc2fd94a52719069e07e81a68357013c35f8055001e42dc41987c90356082435184c083571afc03f804f00aa003c41987c912522be43e5936d020245b435481ab017e00349c6849f269506ae35f807f009e015400790b710661f24494936d06a2040454c876122da189c0ac827b0bfa45cc32189b92c5d013e03f90b706a20c8c8b686bf03561a9c35281bb03aa081c239800d001e015454c8833009e12643eb870d05b638bc32189a911b62bfa027c00d009e16220d5c07f03f240640d541f9a16e0d448b681010d7e003c02541ab80fe1afc85b835100aa45b4080800f153220cc19186a70d4a075410381ab006a120c0f1d49310d906ae007803917ba598c23e800d1b5a0b6c3869139293a16242fe80572c5e155c4d18a15161e164c50141018b860d6c85b407f842e01fc1ad8983042e1afc080901917f606ac10b86bf00722f7400782a7042e01fc09b869d00aa28ec0f180df03f217d20d5c00f042e01fc0d586bf054e015409b869d1536069c3138e5113662f1470d8a21130e290ca988e9a83f317f45498a8f0cae2a64ac08414834f00d405f8d9315b1040603f8217001e0a9c02a8761026e1e549b68101034d06ae2de80a12219069e54d8d192c35040635f800f03b628a456a8da70201062e57c8bf880ff04dc10b818b035601fc575935b0c824db203fc00f054e085c03f818b034a190c02a801903f20aac0d383231532386c4d68853218107e600c81ab00fe085c0c581a50d7e089c191800f054e190c02a8a9b1532386c5108bc50fda2ee20d5c00f054e085c03f818b034a190c02a81aa834f003c153821700fe062c0d286430d7e01540d38225035706ec54c8e1b1352236c38c41a7826e085c0ff87cb01c1069635f8351082e0b5400c900718d609bc0dc418b80aa003c1538a8f1532386c4d48a930cae56aa09bc05501f7003c41940bf801200d45cc408195da0e944a38d1480ff))) (q (q (ReplayFast.packedGroup 6 0xc164d48c23144227341978091049b166c8478d628403060cb36800f14e2156c54041f7acda20943b0806d1e7a060c10086991e6e1914b36800f152a151c54c8a931496297c4f587111a5635dc15b89a91356109414b88b512fe35f434386a7091e063c0fb420194961d840368f3d2cda20940f88699152a2a6454989cd13d61c44100869d135659ac50382cd093908064f58a8f2ae6528a0f8c3530c69060e4b68a991e7a01b43b080ff03e208044199173177e003c2a386a71cae060c0c78c2b1df20064410824d26925a62126c3ed15be0932100c06d03e22efcb36800f104a151ca278e3b00da07c45df87f10b72508a0f8c1f11e7a01b43b08201060a172c3534305930e25b400781f11e7a1d84a278305062e508c4408aea862f25b44c3800f03e20804a278305036e2a52182c5471c75080679e806d0ec203fc9a441f180da261c4a88f3d0ec203fc35286a703e22d7c3248e85225a07649a4835c83e33cf4036876101fe45cc51b86a7037625b454a8323010e0c5c0f895a303aa27ac51082b7078e0c1446d88f31d022a620f8c5b5130e3cf4036876101fe45cc51b8f9f0d4e25b4007895115262a546cb85890bfa143431184532c4a1a140c78201091227644e089bd0e2207c2244ca990e220e5431989a9135a22d442984d30911261e4b6883292a325444b6c8252cd9254654c835b0ec23cf40ff8a93064601b407f8a950e2228844f582b70c9a45cc51b4885acd62a4a21acbf119b501b6b36882500da003cb36406d95263cf435886bf152a01b454c843393d62a3cab98a0680db3cf4358896d0d7e006c3b387691532292c547865700da27341f28547052e2542036c6bf13d61ac45478a8105be10cc30086070c0a01b4a9491da80db00441a289a91aea2214036919c886700441a282b70cae25446c18433086a26a44d68d75110a214c8ce901700db065c423883f10f22b840b2806c87cb0d641f249838596157a4b6ca950d7a2d0a4b0ca252cde08da10ec6b10439255e5108a9b2cda2bc24a6c6b10d0525269a480c309c611fca6184228f2b1e5441949478f121c120d2c60b034922de4728bc5072a22dc2ec837692532bec63d490f8fe603ea33cc5890a3f111c9a4451d8a3e0bfa261c06b0002147225fc44d0d9216fc26184bf0a5619e2483cecb0d0e1a0c0c187c31a91147e28f9348836318741098bcd03624d2447ec4470d11231e7a8868f146d22be34e89b690db202c436488392ae4d0c229858890fb0f4c7d68aec90f704b41c5426d84da0e2a436ca0b13f654545aa484d941627744fd951516b5212e2d78aa88baf259c2eb8e5c90031dbc5e041dfa4ba26fc19989fa82e7278440080370066077cb4f8173100b107476548019d7a27823ffc1c513851a6635f8bfa8bdf253c5e286710fee10942f744b98ab618b4047859a851f11c425c41a78d320a3c34a404b8da2069c3c7804a8ffb181c6f647d18ab6425a3dbc6bb03b61aaa3d8c5b5267204a23d7c8291ea11e561a682ec8f27180427b4481890202a462a808287cb01ec2e183e520ad0cd619a9290800f1e4c0aa80068f2758440aa81028ecb1ad409e475986563e4a39fc63123d11ce61d290dc8e4b019450741a5859606920b6c69d135503661e881650815027e1a689850202170c03d801b01b20f94687809f02d91b562e191f485df0bbc4f04653929646bc2718bdd0ca51a8e35891f683171af40c5469d868a004442787d11d8207f2150c5bd05411a063648c068cf7111c4a546798a16301a2d7c76b0b5d16161a8867e825316d4415878f0b0a088409446358b861fc2310c6cb0d091846349830a8b5f0ce45a745a78e4a065c78f45958b722f9400b86bd08f22b722c9c3d71ac115be3b9896c89ef248c27b90da869f0d3c2dd884a8aaf017c1734553915e073a2a5c5b32571144e37a86f70ed21d9c68f43d9908220f443483d90c4113ce0ae8cb489cf39742e987f689a707f44f542ad868a0ab2260cf131e01127e180856e84df0c94137408185be0202107c6e3041d018e03188828577003c15d448390164b82218c00b11f9104616f939887e71a34b2f431f86720c7a155c79b05550f060058b1e85370cec36a419d853606720a1c69d02850ef6692917281f31e6c38140f3a70e252a006c0f3001903b6076800c814f03e40064083814e0032038c07100190136026800c807700ec00640098012020a082c0090209040e0048102820f002408340af801202ba003c00702050c5623a85bb0b5d0b5e2aa85ff08623502078c0370066115407840978c5a025c78b42a38e1a1cf41fe80d100a607e41518a5f0a8e11443658a990fee26a449288cf05ae02cc9868571084a1a1c0c78a71140e2a445259225074a354a16bc451166a15ca151c1f900a61b2c06883fd0e7a1c3454c82a30a8e49bc54c82d30fee4fec4d442a380a61b2c937870d0e7a0ff406881f914be08842a383bc83f3014c36580d107fa1cfc39a82a305ae49bc2da855f0a42111c2e381f920c60aea16bc053242a014c18a82d30d96034439e870d05aa0b5c00684470d0e063c5038a99139a28dc717833b12c22db218ac0530546034439e87350e1a2a541108a0715322a445108a4b139a29c457683c113510a8e365951280a71cd439e80531065058e0298a9b0e7a014c386873507fa03440b1831507e6) (ReplayFast.packedGroup 6 0x31dc576870d11ca0f3481d822b0a1a0fb433492ab082a305c08884fb1f06023c2e88f72811f2f1463b8aed0e1a23941e6903b045614341f686692556251c60b808f0cd2233416f83670f725a9c2ec8e94811f14341b3808f0da21ec2047c50d0da22f1463b8aed0e1a23941e6903b04560fb433492ab128e305c08884fb1f06202c7458a711cc626d46118ce90b2e07c499d8a91149611948ea8655034e167c6af89cb011e216a2cbc3ed178a31dc47283cd182e044457684fb20763e0c466839b0dee0c8c5b6914f10b205dc2cb46f79cc626d446d83670c6a07ea20acbc50736159c86e8a81128e085a1f6c50d0f662f1463b88e5079a305c0888aed09f61c347c188cd07361fcc1f68b6d05ca21840c7896f0e5e1b8c9558f090dee159c2b582172966105237bcbc515da14343d988e5079a3e0c63b84fb182e0444430896f0e5e40ec3748023128218365e28c7711ca0f3460b811115da13ec48985d90c190fb62868bc515da1c3463b82df06460ce437b83ed13ca27fc4f685c31ad90fb65e28c7715da1c3428686f706760c9419187b311ca0f3460b811109f640ec7c1839b0fe61b443aa83ed0c6a286a1f6cc2b2ae218d4530854707da085a3aac9c110c2271c4e7852112de21647b6872f04623f843748cbb11251bde19d83250fe6159c37b89cd0a8e2a3c51082172456182c1f6d1ad07da253420e8eae8def0ce44f5450d978a31dc47283cd182e044457684fb20763e0c466839b0a1a00fc430885d10b2229c461887711162a5457786f705c60cec03592a10ad603ac016817f12251bde0bb819f18ee04441e682df06ce07b4b0a966b1d6a3fa4477802d0ee62e4407585d51029143617282e9067205dc54a886115de1432375c5d9122519e63368fe68cd71b4465f801911ed193e2fe8c888c9b10743524649a9c23bfc2fc46459dba11542f946258d0644ac3ad45cb8d6604f22d1c65b10e51436453819e852726744298be7055e439c1e48769045e0a4a209c65710c221744618841082645dc37b8769046513f669f8b4103f91386038858889a7002c0c141b39ea6003c0d988330c2607cc07a880884ff003c0c3958b03e620ca0d9c5b50d02170c00c8f53274e136c270827f001e20cc3f687e90c2639ec8bd85a31012193c4a58187210a009438281b30ec224f40dd8a9b0442190c7078a2088cf203c2338810892f46dc3c083d512b9096e21c8a83160218ac12d8a8a818b1b2402980c488cf119c312444b9bfa296a159c185006e3c7206cc08b106503163428683123e112c220818281171b2454d849709a613f4296808b056648ac062886d13d6031454a922b0916143406c884b144d031671286c90189143671283231402286c1e985af040e298a159ce2505a60d72153c9b5136e33a44bf93bd0566216a045ca9b0d92125c269852d1e6e114474585cb13fe143454089eb14be27345388a07166a44dc37385ff0c0626d40458925119e308c15345cb89a61b2424b852d09162a5454989eb14be0364503452d9c321cf448f868313fa1c22286ca8114be27345388a07226e2c7464144fd892e50c2269c8c7092f1b2416684971de6015224bd34905961b24166962b002e125c2dc847115b9125e2288e8b0949122670c873d274e1a0c78e844b088200dc0c28182862f0b2c59f9348862b161c2c1807915ee4c4a182c6b114810a96212824d9d922782100c4251f1107de03d867883eb16d499e85ad02ba220a0c1c7050e1214d427240d980aa0362062c4790cd60a940628bdd062903660f680b3153601b45408a4b0aaa48ac15b83390eaa288454883d31c1e204410381bd136a26ec7458a71119e3c6c42983491e22102ca1680951605032e364844d177e032c869406d80da060c538406d81b208040fa8f3d152a01b4b3680f3001e1d84ab889cd1502156c5498a21065e02440fb8a071ade492c695824d135107de540855b062e2a4a06cc9eb04022a540fa81831e7a1d8415b83052cda036486c8a071526288492f95730e2219345478a37255a123c16c81e481b308043f98f3d03ea12240fb944f0b7e005c1828e412cda003c54a82b71526288454089cd151e1da43b3855b0cae125c3028607112623cc4d480d9230a1fe224bca95040207d4036800f0ec22a4c5108a81139a34ac2ad80911352236c6118b27078a208c313852d08b61682126cc2304991226182966d001e080454a81831e7a3cdc03687610c8a492c244848f152628844e683171a56024450389a9059e308c0f28e20891f00dc01984552d0d1226410849713510c1679e81f500da1d843528473129508064b68a9883ef16fc9b941f5830629c4b36882515321d8454a8f3d2cda003c0fb806d104a08041828a9314421c4418b8a0706b218d42a38a5f0fee35dc4d48425052e22d43438ba1031e1a9c4f581bb056e0cb40fa43178e221d8444289a91356224c46d8c2312d6199437586ed217e1a94289845b2c250c16b368825153259b40078a8103ee2a54b3682010ec201b479e8a4b060a22145038019152628844e687690ece0c5c4978933126e25fc61f88e10912134c27e8a8f19660ea41d3848e89fb2b7c34e89ea89a71c4426485410c0a13f494d8d7d084a2a3c5d089ea891f0244197901510b1122622d86a4862f328c25c845b10ca3ab45478cb31b060ea41d3860510b1)) (q (ReplayFast.packedGroup 6 0xd1c3f043df80360f921edc5c31db6341c0a99388875b10fc2c1439b904a03621bbc735128d0bbe70c82ef14aa1cf434193a709121404a6782131f790bbe7f28e7a84ff1cf470c882b104a0ddc296891f05de2c2c13f80d906090dde39e86831c320b347798a6e85df1cf470c852d123e1c14585879f05de252c43542ef8e7a1a0c354849b05dd0c0e21f858885f311fc35685a909e616b2174c805277d095e0208341175505de1fe85cb180d0506979864481d703ac303860510c103ae3fd87f707521cac4304081828620ca035c4e31dba10c202cd247129a1a1c386818f0101011e4a584210f861074691404187b22a6c5e2921107361fec27d804104c2000447283cd2076305c0bb811110c2211c42c896f127e011c4898ee70c19011e130866d0dd21cba020c8cd07360ba4171800111ca2f1490887fb09f6046c02c8669008201ac4239151112221e4023834312261ba41b88377028200fc1ed80ea808f00045e2839b0ff6484427d88cd05d20164334811b00d6454402083d9011e239456180471456244c1ee8256808f0f640478ac300022f141cd87fb242213ec46682e900b219a408d806b22a22164020804705c623941e683392076305ca5989f5046200fc556922d0d8e20ec079860b081e4cba12bc6e9207501ae4668c9111ca2f147c183d9011e0f34561404180b223341cd82e9178a1fec08d921105c6023c47283670ad60104181824f0e3e095c7c1837702821764075888f10ee01ac1a18329156a29a45448a2b05f2252a181c0410ad6046c27d884710f23faa02cc8cd07360ba45e287fb02360b8c02c856b00823fac5e2839b0ff6484427d83d911ca21d443c888b108e33ec12b8f83154e0ddc1f085d901d50166466839b05d22f143fd811b242213ec171808f12260c0c1a18059154641ac9f4430392262f1490892ab0dc623341cd82e90ff6046c27d804705c600041ec808f11ca0b7c1d68aa3154e4544aa782571f063a3c44b8377153a00fc330865f10862114448887911860c0c1edd0dd00d50eb65e2839b0ff6046c90884fb11ca33ec141884710c2224443c88c30986564c30083ec808f0004466808f19222aea000c08f11ca23345e2839b24221fec6f083ab09f600042b380470c0e0eb417182e9108e218443c88c309860d0c54b43ad808e23945e2839b07b237841d587fb242213ec3038861118618842ec88a705be244c33c81ed1ea1011e0008567178a0e6c3fd921109f60eac4668047075a0d04af043ad808e0f7c5e292110e420e6c3fd83ab1bc2239422e404786ce0b7c5e2808f07b24844386872107361fec000856709f60eac4668a89154653343b28685031e474c1744001978a023c00083d914d20f6c45d888b075a2b0c20c839b0ff6484447288cd2362011c174856b00be0fb4489830306e5000620c8bc507b2484439083ab073637843fd88e507be000453691b108bb011c08895a50c4205dc86788be808f2f14908872107361fec27d83ab1bc22394423886108ba224445388c31226067c31080470b2d00061ef8bc524221c841cd87fb09f60eac6f088e5119a0eb41ed8861111622ec453862107da0b941a0819f0002165e0bb94aa87db2f141d6839b0ff64844472856b00be244c075814107d90f7e5e2839b07b21fcc3d987fb0bfa484427d870d0756378447288cd05be0d9c17182e90686046c4238861112221e446184c30ad6017c48983ed06065324546949f21f6252a181c3df07c205fc18143eda076305c1f6817e88332f141cd808f07b21fec90884fb0756378447288cd0ba24374303863d14da211c430885d10f2230c8d8841905c60ba41a184c288332f141cd87fb0c0e484427d88e50832165a310c39b06e656941448fe88b2f1174489450d8caa29ca20cc5d91dc605dcad243d9978a0e6c3fd83d9151e484427d870d119a12e4303850d16da063c130885d08322a548a88f0915223f3445b849384623b8a20cc39b178a12e43fd921109f6181c466850d16da098442e887710c2230c17287f3001e151c1ec8a8f0ace023c54b870d11ca378454984c3200a2cbc212844f088e11340c18a4b0fc208ac4cc8377187e176484b845d1ec6004420c84928a1b023c19e8a968973003c54043d9801e2a040478bc5073648443fd8cfb09f62a5c303885d119a0e6c19e8c91229e1c6a047c08f07b22f1490888292d691176130936b0cf1069e22e8bc50fe6069a1ecc3d908bb003c047c08f15350f66540850d0b2e23343f98f7b0a8e16d42df85c3144229c44e68a4b0ab60ca44898b6d031e0f64548865d0d422a4c4f582a30c410f662ad8913119a0ca45b68179031e0e6c80280910a1a16fc2da866911ca1a343588687088e4cbc0dd830b11be227c88b84b908ba0f6433345978a1a2f141cd87f305be48443fd870d0a8e170c33d8b2f0d061b2c4ff450d8a1a2f141cd808f15361fec2fe87f3001e151c7ae894a8a1b23345e2850d0fe20c8c9088b6d0e1a063c342450d811e23944668bc507361b0c3658b6724221c3454a8de10a1a497c172450d8ff62a4c3f985470bfa3d741b380570b1a113c0c1822b09620dc220ac18f2449077e16f81df13be0ca44de43ed805a03aa0d3c5471a35023e4728bc515da0f3463b870d2076305c115850d07da19a49558415128e023c53182170caa1bac52e408f978a) (ReplayFast.packedGroup 6 0x138c50380df1cda1d846f142378da2483c99d8019001e2a6c54982371522441c4d9826d8082528a11bc3510da209b4635405985a61fcc00788330d1e0ef4510873b15221adc0288a07046e483c02c804e846f281c3f988330d6e2a6c4f58237248e241a11bc3d3046e2a3a39dc00f153628841e987f310661a3c1de8a930c4e1dd488389b31eb62a3c36182cd1442281c2ef90c70c6a0d6c4f543bd8c4e2f6c39d83bc8bbf26d42a9c8db05b50ff64228552841f0e5454786570ad2177c10741b387fa06ca3d5cdbd0c651e5e54a89eb12b2531a269c2a906b607ea242ca4b0fca2a4223dd2b7090a14e4381434188f6371211ec61b0426184c11e84d282ab0d040aa4765a29a2a520aac199174d05360a6815501b51d8e39090ec8eb709cc8b245c7a2ca171c6cb47558b6a459471886228cef209474543c1a58a2042068c0d10e8222743cd8d49059a214217fc6cb07820d5c0d78a470cee0064066845d05fe4d2466e868704f21114068875a8e9f1b2c04e81f90e5f491c341471b8b6a0e943fd888515da17f438685831b2e3d742278183031a562a37bd22b0b7a148400d83db05411bae863826f10221ba60dd8761255d1a8640595a08cf30b4c51b4677835e1b2c1ab8adf059612ea339cec515c1199e29984548cbf108c8b945f7806e00cc22a433386662c922e7c6270bee3a2a2e3c5cf0b8d008e01188fe8af315e42e34649963607de2e181f68c8b21844b787328c2b0c0c1ef45eba0e21942065c073105612fc065801686bf1b341af451d8c8e4aa2284c0370f2e0b0a03ac02900e9135e1aa93a089872e8c46e897f1cdd10d633980a58b6a02921f5c8032bfe2bda1e1ce41152a292c74689cd13d6004421a43879d4a0dca1afc80309850b6e4e68a711442024482340cb819612fa108c44d0a2214241088f6884db1f2c34c424983aa286209ec1af22da0d5c5d0857f0a3903d607a8688823f30f49b68d8c81af01e409940c982ba31b2060c2cd019245cc00580fd0182184c02a8edd0bea192426b811f04924c543a78808818303248b9800b027a03f401982db0182189c16980d704da26cc5e2835f0c92160a1afc5fd292909b60078a9b2bc62dd4667880f03560e1a06bd1730016032407e80330182003c16d835f05a6189c54d813d006a16fc2e18a9901ae3b742fe857b04da108c4d184871722013c667880f070f079435b8bb481af03248b980350bd6362c2c58249004a47d2060c03301fa032416d835f001e2a6c09e9173006a17d42fd80d70bfa18546c582d301822a64955826d13460e1c2e1817102c20f146178eef0ec201b435b86a4870f4aac2c480571f61030605785c3018219fc4198fc32c790d7e8c880d726790b6e0078830819345cc1c384e31dba4bcc11f945904f241c2060c0c901821622136d2ab0fed04f68b9813d05b6057e58590fb047e4bca09ec4470016057c09e80fd059a09b4124923e84db44ac3b2826c8493002c01992f304923b742c5907109ae4c541e1415f81fa00cc16c815f25e648fc76e92470b1645cc26b84e300560924096907082bf491c16c80fd02be0b3489586cb04db04c4344827904d9057e0078a9b01fa0f140af83eb0bea44ac2fe86130d621b0c36592992aaa30cc77789a3167904f607e815f247e491c895813d02be03f491f835f248e44ac3b2858907d617d4166815b02a21914595919f0af62cac2e64645976e18f623f917286bf03f41f5815f0bea48fc166857d0b0244ac09e86b30c7a1d9400d835f2a5518f607e85f50c2a47d48b9460b8e3e1c7442c401595363a2c24189b518461144538859b010e224ca808a951536005406c886d0b961954305401586b60052310cb2510711836501855b140914362868a748c1711445808a630cee27ba2e5ca9d13da16bc504425584aa2a720efc1df0b9627144e789bd08ca195458245cb8122172c32a87db12262384497830b27fa07144f145cb93da1a84526459794fa1374501456b94ea2a1457189d084b710e4315825b150d0c360488333061907ce3098fbd0f5607ca03fc07f1e7514b64da8ce918464ff480f89ce8a4b1194606451f9406279c53e8b4714390b065048a2313da2d1c5524255941627bc4b08aae81371b041604007800e16b2022c8e515e239341ee8eb320f63e4c292809b0062011402188c3122636e41bc82551ea913ce1b88379021e3dc2181d3490b8201ec181445d86b23e9c358827d15be2e8481181af14ae0b3406694cf0a1e4b6c22e8833122a1d6a267c5b31861130e7b481ad0425091654a89eb2822336a053c245047e029c07784d90055126e95b89968913119c347961a873337649428704813b027435f879b0d4e07540da839888bb1a1c20e8b58813b1e6c34c809d14410e663cd86a70d4a003c736889d256e1c140148f30861f3a149cf409d836a1afc1669173140e027454d800f0f36415454086a501fe209401c845b084229c454c83f101f2156c9d9870d0c4e24c4576409d859a281c8b986bf013a29c451d80ff08fe27343b086a9065206ec891409d861e0274540830107a6309c4da88db18461afc6f3845b099e1aa204ec68f02020b3416989cd140e0274510430f8b1e202c3138e8b0d1e04045ed82cd05a627341cc8a0714420c3c54c44318ec62e2a20cc1b10a3e162a006c00d00550fb6903894a87c3))))) (q (q (q (ReplayFast.packedGroup 6 0x14c538924b03ee27341a28a810c5218b43038605003a23cc7458829152a0adc39487f510b2101443283c923b5014e0238a7100a6292c5408e8b10522a5400e89a9013e06ac4f58c77140e3efc314862d0ab623cc31387f70ff634ac39483a905962a4c42388591442065c44d8865065a2a44697840302d1014e0238a811d1620a454a801d1352027c0d589eb18ee281c5388fbf0c5218b4313962b00a61fdc3fd8d2b139a248439483a905962a4c57e88591442065c43292e3079e0c3204fcd55151d014e00e89a90d921fdc3868c070d063de452f401f9e1e292a00ec0471d1620a454a81ab13d6189c085876110460f14029831f140e08dc0238e8b10522a540d589eb1502083c313810b0ec2208c1e28053063e281c04f819714e218a43168a910ede219444a8801124a0adc00e8157003e2f0c47882ad0812273408981f70171055e00e82b7107e06fc3938156803b0adc00e872902ae06fa029c0471d16083c04f81ab0c4e065c029810b0ec21c141158823078a2a0453886290c5a20a454a8a910ede219444a880113d60adc2ea86050c0e20fc1d381bf11e22f1447283ab06ea07768ed8a06837f1014204834502d1042e5388627008e3a2c0d5820f013e065c5488053150218a43168ce913d620a454a82b70216492c30286070d02292c232869b0386219442c83a7239d065e358879b276607747568d491bf24adc38189350e164cc495d934f03c9042e08581ab13d6065c19691cc832f042c0238a71041e3a2c67488db035627ac4148a95056e065c11b94f70809065e54086290c5a3a2c4f58627078a4ecc54881972399042e0238a8114e218a4316820f0dc633a446d81ab13d63a2c4148a95056e202c3138a07074a0ce418f8c77078a26ac4d189ad276625fc47188531522334c20687290e4e06fc0cb8a2102160f2433c410b90ca217c018885911d6230c085959307cd065e67883cf172e21a204fca71008e3a2c31381ab13d620a454a8a8f0e42027c3fb89ab12fe334c3b08823078a0adc4d688531346238c129819707520454204832d021628849a78373146d099645e8ae084a706ac4f580471d1620a454a8a8f0e42027c3fb89ab12fe334c3b08d7d041e35d43f984eb0a8213c4525924d1522126c8f74197808e2a043168e8b10522a545478721035627ac04f87f7135625fc6be82b70f7a334c1298a5f2412150c48b891910ca20fc14583a7032e0992129c0471d16189c0d589eb10522a545478721013e1fdc4d5897f19a61d8441183c51afa0adc3de9573140e35d42b3823711f61d8c245834500360f944e6409f835627ac0238e8b10522a545479573140e189c2fe924b04a61d8441183c5046e1d8c191832d068a28844e6809f00f618d41f285c30db612d42c64253808e06ac4f58e8b10522a54ab98a070e420e7c8ed420f808e3a2c4148a95035627ac540806d15261c441078a8f19a6195c4bd8bc512ce475c3fb420f9526011c745882900da236c0d589eb15021c44107924b14e21814303825321de281a129c1f7139a06ac4f58345008e2a04314862d15261c4415b8e8b105201b46df83a705962164510886501224022107ca93035627ac15b80471d1620a40368d2b250e26aa0d5c04715023a2c41481ab1522083c54786cb14e2156c54a8253140e06bc1278a930cba224c143c71112d226a42734253808e3a2c4148a8114e22a54314862d041e2a3c12988e71352221439c83ab18ee297c2ea86050c0e1d3c42c8a3710ca0f2460b4253874a06ac5488a71008e2a042ad820f151e1b2c49288cf04a628849118893031e19741278a9284a7011c7458829150229c454a81ab1522156c1078a8f0d96094c54988850cba4122129c2a30d06109433d924b19a2297a127c2a30d09083e0d58a91008e2a0474588290caa083c54a8a0715de26a4538855b1125083e0d58a91008e2a04745882914e2156c54a820f046f0e548ed420f8e42195482487f8827b06bc09e41ab8356189c0238e8b00b2288404e8a93105201b454087f3046e06bc10742378356189c0238e8b00b2288404e8a93105201b454087f3027a083ea27820f23b504f635f8b9f15be1a1c09e84b305fd06ae31380471d160164510809d152620a403686bf0d1a07b454a8a070e220e9444289a91356233c46d896b064a489482f81ab22ee1bc437a82870cc61994129830b033e00f494b41ab831e2a4c0238e8b105201b454087f30996174c26685db0cae199454786870d0a5894287802b049e067c450883b007a4052063c05f1611016635f882906a24cd40ed836f01e62e9400c80c70d32207419040478fe6003c4198a9b00b228dc0238a21046e1b441468051140e023c46c89b3241635ec0dd87611ffa4e740d58a92851b1fcc0078833046e1b440238059146e2a6c10b920f051a281c04788d905b50a3611b87f3001e20cc3688217241e011c02c8a370c4e0d5c6b7866b00324bcc918828d059e46bc91f955f2b82382a146c00f15362a4c95581ab24fd08de02c8a37008e28840078a9b0fe620cc4f58f5100a22a446d088d9178a23941e6862708d5011e02c8a37008e003c070c2cb1ea1011e00787f310661b4411b8217112e076c02780e1008e1aa211bc3510fe6003c41986d11536016451b83cd241e4cec00c828d046e0b5451b800f1536189c4a582cb175e) (q (ReplayFast.packedGroup 6 0x159cb1582cb1442050c007924b027a005c0cb852f0232058c5384197827a034403180fb0d920b2c0b682a312122924341416d952a2a4c03687110f2d04f60a1800f0ace492c03180fb0d920b2c510962b01a22a543f98a47035e04f42dc8c57049e058e8c68162828703447e040fb8ace018c07d86bd042e2a042aa8a8f1522492c0a140fb951e159c07d821715222a0492585550287034454a86550e42499207dc0d1152a2a3c39080630ace03ec925814318ae17144e6816d180a281a0b6c0d1152a2a3c390856701f6492c03181430b72315c2e291cd02c7273400991eb21bd050e06887f310662a3c0688a9500c6050c60780f3140e55cc4f54143951e159c07d924b150215540688a950e42018c08c8a930cae499208cc09d032d03ee48780d180c6159c06880fb0316085a07dc06301a216e436788290fe603ec2c289eb19ea0d345038353166a273499f85671502492c2aa8739135224944678577053610940c7819920722a3c3e7868a81f7159c03186cf01a220a407d8a070286085c9258cf506ae27ac548921f139a2a6c51083d3066623645e2836e81f7018c36780d110522a6c51083d319ea0c8c16f84dd04de2cd4ab88207282103462e4856701a2085c92580630d9e03ec0d588b92ae228841ac89eb168e281a07dc0d10ace085c9258a8100262734938872503b903462e480d11502159cac0801314e21ecc4058143140e1c9407d40d18ace004c007868f1536050c51b8163140d02067e790b480c7159c0318a0702322a5406889cd166a20a454d816d0d1e02020b6c567141e2a02068c06302322a5441480b30ace1fcc54d816d0b7a03445108585054103460318a0707a60c94614826f022e21f412e866d15222a3c0318119152a281c06880b310522a6c0b686f7147628844f583d30dd505b60318119140e159c53880132b0203ec3478a3702c7069c9fb40fb874a159c540924b141e430c3c98b4b00be0f5c1e983d5125e3d2c43f910281a3018c08c8a951052273450385670aca1a3c3928a80810332e451b40638fe60204031827d152a034407d40638ace085c54080d1152a20a40408567042e2a040688a9b05962a543618a9102c600642b389cd042e2a042aa924b0cd2292c510923128220cbc4f5801100c605b446c907482db0f4c2aa8923178a472c3fb87fb04c652cc8a841638ace085c9258a810166487c17f84f7125d02062b38081042e2a44540924b151e292c2aa8d66810302040078a8101a256ea040c5670fe6020208cc7b30fe6281c0b18a8f15de26a46ba81191065058e3d987f302c60a3407dc0fb1501058e50383a50f66159c10b8a9115021554201816d0e722a6c4d488cf11b6308c17f85bd0dee0bac51088d524be058c4f582a516490bfe0099500854b281c2de86f7096245cc59894cf083a575c189428d88062a6c0688a070e7226a46ba8119119e24940b686010ba20a344f5831f054a1bdc10e917309610a9635882a524f90a36358926f07de49f451084251d7e489208cc7b31496159c54794232ae631fc4f5809d15210346300855514960f9c0b687b30fe6100c54d86010aaa1744525856705fe27ac1468a710026046454886b106de26a44d5892512fe15c4212894d0e1a03440368cd2823318042aa8c7b0a4a24bc5e289130ff619841d38118851b487c4a9837482db1ecc2018a9b0c02155452589cd061a0a346bc89eb151e0eac0b694110786476a0b6c2cd0d6205b4a1e44038fe61a821f3cd79151d04662aa8923178a23e48e585710ff634ac214811910ba2164420890d09a10ef652586d914e10eae3d98fc105960c32146c00f150215542b3924b149635e454787f30f660eac54b82ff05190eae54085550ace492c6bc8a8f0fbe35044c984251c522f145038d5b0fed0dd64d4836f859a50f2186c9cd001e2a042b3828d8e4a281a145c12702e1094e7d78404849b1ac434e42398ec21a920e0c4370bfe33420a5c9b311f226d449286030ae604342f1405b8aaa00441978063047206fc0e0805b0c621cfc0b2808d029626ea0e0c62f0ee214fc74d84fd0cda344a0dfc7730382383a02dc55515c22194434854f12022d8432c8f3f08da016c0df42398c56446a11bc5bf209d083e358857b059609320dfc9050ae906ae2e291c4832f003c3cd86a70d4a11dc239899f02af0a74254411388f220a499e93810eba206c11c8016817b16d4007870d289e02f43d087a300723a142bc933d22ca157c8928075059e0b3412340bda89e1c34007875b017a042e2818702817b09cc3aa40b9817209cc2bc834a8173003c3aa91650052140c91c87032bae1e84742803901422d7a04fd603179d014e005847d275d011e56587e2803f107c341401d85b21ac405e40138c4e011c7458a81105206ac4f58a95056e00744be89a900a6492c53886050c0e18b4314809f151e55cc3908cd30026281c3fc876109160e9c1658859144209ec720882310ca07044e683c5061a2fc400f409f813e011c540805314e218a431686070c0a00744d488f3035627ac7458829152a0adc50383a506720eac202885910ca0f3c1e486791441027e0238a8100a629c4314862d2496181c30285fd003a26a40d589eb1d1620a454a82b703ee27341a2809f0ff20e9c1658859144221940e083cf061a23744278ef7003d027e0d589eb008e) (ReplayFast.packedGroup 6 0x51940d285871052049c0d3c64b02c106962bf8133034e208c54d81a5296103ee8b982c70dfe3aac11f8423088600ac21f8425048601fc01c870d07120b340ca82d905a20b4c510882b104a0aec2e78a9b0c96087ca32801902c2049c2c387ed0fd203ec9df8a950b96120c4da8d75184619c492687d92bf5087e2e1831480ff01fc3869173058e08fc0ca82d31442087c20e85370b16208c2fe821315362a640098854843f0b1c37f917305a23aac211843f0886087c3f983e704e5087e54c882b104a192ca68407f858e1bfc1c49173059a0b641688a81048608fc169805700fe20ac41282bb0e7a2bdc3a182c50b9e192c54d839900f2087c211853d087e154210fca2108b611bc20e847d0032160c84e84830fda26d410f8c231bce0dea03fc2c70dfe1c348b982cd032a0b441698a2115320f5c7158e690cbe208c23e8a9b0546096c03f43d79532015c3868a8114420f9c29b83d71046165c53f43e790521f3c325853c87af116c29b8823153610f46f3437b940629d453989e70a1a432a085c5831c66144408542d1848608fc06092f300720e2482142c7858e517c8b942c785a20b1c0ca82cd22e61c2c20f85830b8647d47c2887a85a3065489e837b0e0a2bdc31142c785a20b1c1bdc5110a061c1a163c19505a244f416342d18b0e162c2df92472d510b1e015917325aa53bc71586230b1506561c282d105a645cc1c1819507f60f9c385842109be4cf4a2a8650832b0e0c1bd82cd05a22a041e28195104a3a2c54d8813136623e416384030bfa200c38484c507ae1782201c82515360b4c40989b511b63bac06b82da858f05449c485c302dd06561c182cd05a20b4c54c81950e161c243b083e70e1a0fc454d8467058e26ca0caca9922e60b3416883c505a6288420f84df28aa2a6c0ca85830b1217f402b84c5150240a4501860d0c562a7c880419585a62a6c54c85c3002606521f7c5b50cf90f9e1a590c885a3030400782d321920b44979930b22e50f5e2ad8a7080df4f849558a8f152601bc54843d5874a281a037c5ef00dd0eb654c83ab80c6297a1ceca95151e281c5498e8313d50dd62c186d50b150dbe674848484bb084c12e407180e2161a1b2c33d20f90cde1d182e48667452c0dd911e85e74d241798aaa863f1f643378c34861b021c65b42ff90120e349da42fb867a20ec4508859033e0e8c5d942bb90060aea175c80905771c1411f8212854b32ec450428d8e3e0e746fb40d386620234069400180022eaa13ec53b25321942137d29f08fa1ab20a4c27d285905160a281491e2d09761d6825c84332674429899115fa264c47283c7043101c618a807084330e546cf8e8106e206ec10c41ef874a07bc1374183a2ea060a053c027089e162c8fa958a801b090c11f80a700721354431800c84fb211c44d4261811a2192101c3d115c105de4bb830682831efc3dd826109ea20fa076c991125a26644bf8f4b236a36ac5c540778d66301c03b87350e7a4ae42df882d0d66301c03b8735257216fc0bb827d12721e6c44e8cff028245cc736407781da45cc359844d04fa01dc3438473051a080c3a540ed84fa11345d089390d66301c595807723e603b4914414184fa1acc226868708e60a3410186aa81db03cc3da40778d66301c13e8757257216fc2268ba10e8e3fdc49c85c10a962cac386915d057603cc152845b08ee11cc25e94652b1203b48b98141245217f409580770f22192c4608161066e1f8c1e288a280ef4abc0dd82eb078a2e3403b8afe85d705843138b8d14420baca9380771b3d0bae18588df113e167c538407791b223845e2899d2d5601da15dc27d0d6611343438c07040a1d2c3e28e08854b4db498c42a18c4e3a2c979836485370b54765427d8d660c5c13e428d889a1acc60384a3115a14a4285427d8d66113434381871d9509762c1858708925652127d0fb22e508ee7a5876915c10826411870507061c1438194cb031a4494223921d0b6107fe5df85b50abe162417d868683f31b449074077958228b48fc89d8804706bc5e6903500ed000e001802283d7072c1e7830682772674429899115fa0f4409d840683bb0d1c0e28bb0837b51442d841ab8f463a120d3c153207e12bc0b74197899217fc2f0404593222bf45c88993244e06f4022417395361fcc031867f0b0a0c8c52f8173032e189c00985ab0b8e021c2fe8d731441065e03183a514be07ac4da89b3119e2f1463b85fd0b0e015c17241738fe6161454d82df02e6004c0478a37032e17f463b81a58aa626a20cbcd090b0506562ef881282e72a6c3f98585106604a44c59172811f2a6c3f982df06ce3d44047858513663942037c95b136601ba0b1c44f088e113400781f908f60aea0a1cad322e504f626e80570b0d0466b31823a807b00f4184410d8d6205ca07dc3990e061c5c11440d1940629ccab989e68047008c21d406783fe069201fc03f021a03a2031c0d11f8204f450380fb00c6159c0078a8100ce4c3439289cc80cf04f4503806301f6034454a89eb00ce2a44062940b1525031600780c480cf018c07d86c90286288408c80671525050e0078a81027a281c03180fb0d92159c0d58b35141d019e0688a950e2227ac0078a810aaa159c925813d140e018c19382091cfa0e9418f801300ce30241e783d111d20654591413d80c603ec36480d1152a))) (q (q (ReplayFast.packedGroup 6 0x214c4da88db119e0f4c50382db0e32488c192801506b606ec0c784050d7e4922058c68f08a22a041698a2106ce00fc503409d904a4f1403f804d0d1e114454082d314420d9c54d803f864a309c1a4899b19de26d44d9817d119e23e42f185e1008604fc20d8841111e00fc19b80e880ff0134347867680130b6439e804d22e6002404e8037016100268b9840f009a1a3c41282d30e7a2c5c166882b0df61bf403f85eb0012042c23f8aeb2c8e108a004c2d3009a1a3c41582cd104a45cc207807f0dfa1bec3b08a811536200c16c8b1715ee1d0c39e80d109121e7c4da8039184603bc1c581510266002407d845b021d03ee211964712aa55c4964407f806a14ec29c879d00fe034204ec73d05b2013404e824322e602c641282cd10561a3c16980fb021611fc058410b95022a6c5108ef114be2a3c548855507a619547ec40fb881e2a6c54080d1144202c422d8a7107a6215a068ce8b08a22a6c5108015090608844da88db18462a4453890750b363d2459b409d809a1a3c540882515360b4c510880315ee2c5c16c82cd1056267c2f5870b098a108404e838b01be53542288e8b0bd223e44d98c26813b1a3c1698a21070a02740198151120604cc004801501635204352409d94422fdc356807f002a05bc004813280ff16a42d885bd18d901368b9809d032a0e240588709083e013489e8f80809b02741c480b10e12107c26c84c502be0b3406f83751502013403f87610bfa188c4128a9b1d161794462880e8163065404e8389016244f457b85110e1a013403f8761153217f400986231a162d9a058c2cd013a02c42c5858302421b52058c70d087e111c0588af71be60b34026807f15321d84419879b02ba52c2058c07f0df602741c482cd009a1d840ca82d32062034407785c30696035a04ec07f032a45cc166809d0dfa0e2c13c8f15162e02c422184470f861d7a058c58b0b0604b436a409d832a45cc04e80fb021616242c580b1024d042e221810b0055049e2df815f15022a64026801300fe1d842bd862309b2197c22d8539090e1e6c54d880f136a308c087cde714e103ee16c819500fe45cc0af8a81013a0b34207804d0ec20b4c510805723ea170c07d8a990026049c0a1823f0e0200ac27584430cbe160c58d845b0bfa043c3c5879b152a40a45048bd91415043e22d8761153628842ad8a99101e26d44d98d0b1696308c44988f904c650542d085e30cb602540878b0682870e2c3848b63083e160a093c04d14e103ee18a80b1900e084c11f838a813b065403f9173009a0b4c04e812d025e01e4093838b049e2024a3282430e0202c421f844705c22a64009876114422a6c3258161261200e43ce880f0ad610e429689648163065403f804d0cbe38c429c85bf090e00e43cd81a6813b065403f9173013a107c380913d0b150276012807f22e60b3402682d314421c24aeb82d1150202c42df85c3003203ec41280f90f161e8454c848700263aac6ec8a95058a1fb43f48229013903ee02682d300fe02c42e1870905a20b343b080d795363a2c2ef880e8163065403f91730e120b44aeb8025009a38c42c38143087e17f4109812b01620b843258161261200e43ce8e3681630b3454c8a81009a01fc3b082d3010e02c4057803501ae03e43c58a9501f605761b789a881f7493ca5840d78ec2035c3f880dd0f8e006c35f8e5481af2a6c1ad86e70a3d013603f82d301ae01348b985b51c62009c21f8447083e10740fa95d70b5a16a414c8313014214ec328404da2e60b6406b80fb00560fbc026807f0ec20b4c22184d9059a459432f83411636575c96091f50bfa084c22d847f007202845af862703562a6c13e880f0f1e26d467482c118020952026c04d09b24caa07dc0d70b6a03ec2c1810ba2e6107ca2c40fb832a16d406b8007076608fc01491731616188a003c23f071645cca2c8b0b0842001a06bc5b500fe06541698a2101aa1bf437d8f35059a45cc1c580d100562bdc6f9903d1532035c2fe80fb0cbe1624238847f00ae3e1405c90291e7503ee2da841d0b5217b403a40d78b6a160c20e85a9035620ca068c025227a1e6203fc2d305b20b1c11f8243059a45cc03f85b501a21c3406a802b1c6210fc223841d0b5a16a418981f502ba2a6c03c83970bfa084c2128a9904e61e3ca58891b04aa26a4160865528b5035628887ac81a31c0c56d84d91c6200aa03fc2c707120dfc8b982cd032a0b641688243047e0b4c03f870315b62c6c26c842109be0e6401580391c6216fc2e1946505d62a6400980d10c96058409581270b1503465408a9900320b4c51088290fda1fa41628a9504521a9404ec0d1140e156c0ef8a9080ff0b1c1c49173032a0b4412182d300fe00e406a841d013a209415d8af70c96162c10f81272a4502768b980d5083a0b1c121807f00720e24166819505b20b4411f82d301f6162c2c185bf0b86121ca3291f505160584013864b1052027406b875e81f745cc06a841d058e090c03f803907120b340ca82d905a208fc1698511021600ac2df85c30256121ca3281610c9620a404e923901af1fa417440d5858e090c03f80390dfe1c341c4837f22e60b340ca82d1047e0b4c7558423087e110c01580fb153209cc06b85fd0256004c06a946502c220a432540d5944207e400d80d502ba208c42a8a9a81af06940b580d6834b) (ReplayFast.packedGroup 6 0x26ac4d18ce912fe238c6e68d05092a0dcc22f8ea48117004c5d6404f801216d402782a302c638c42c48689030e18243da404f90521b6c4128bbf0172085404e401d975a07b41808009146e00744e6827b0552012e503804111b100760e281ed001228dc18080b310520f0a00ac5bf01b10026060801500122a4a00ac01d00c62a6400a804b0cd2013a00eca5f002b012c00e801500120b4c05380d70116596c2e4408b81ae007405381f910562a6400982d3144220a454d82cd0115035e00480a701820b4c51080d708ca20a4b208a9a81af029c06b85c9014e00744158a9900260024025866925560b4c51083d31496373c6b783d481af029c004804b0cd203041698829075d029e00e8a710096002409b8a810ab6030454a80a700da00546c782d314420d9c1668a93140e224c4898871247a25a44be88d912b60a042348ceb092a42fc6e680b184ca08ca053ca95009619a4004944f018200743878a77014e1e32025c0151522012c54d8829003a29c40258a9b001e2a0406b8825151e002405880dd152a156c5258465247a2a4a06ec6cb0b7e3bdc49d844d042238ca058c04b153620940588a9881af012c06aca9b01a3297c0318bac80970074538804b01830054548404b85a62884004804b15320154540801507a620aca2589b30ab6074a053c2cd140e002402a8a810ab6007400a82d314420f4c415944b136a236c4058e8b2296072494e404b85a628841e9804b136a26cc4dd88cf11b6308c5e28853014e03040688a0718ee0c941d290c72296489412c81ef0bfa2d740e4888d033e04f41528f6c81a3012c4da88db1846029c0608009255635941698009014e4aac00a804b136a236c61180c103ee006491882d3009626d46748015001212b2060c0092556018c1698a2107a6202c00e80150d1e298c228844b111a2804af48009002a3a8c347801d05a658ac2ac40a7809626cc037cbc515da4f12025c01505a60074004801316e9007600e882b1532029c004804b002a20a40378a9a803b012c004806d003a0b341ce40b1802a0024169816c803b4f140538073153216d400a801d03f220a40b9401d8096002409b806d014e01cc54c82d314420b7c00a92ab0b6a4f84a588325074a26ac00e89a712d6015c1f785890b0e188c09580b1013a114c937835b083a037454985a90626083410d86f31036207c9f640b19a12029e52f80091526005454880631532012c027c82505a62884004868f1502155400a93e11536244c4d98c988097029c025804f10560eb2027c68f1502005400482d3009d029e025869f075901fe415839a809f0fd446a404b801216d48b9800b088e3d74718858900ae013c0fb92151d961b24361801b00fe012c02a8bcd104a1fac3448a9b014e05341fd8130814f00541698009152a21340058a2102063e940988087078a0c74944407f80520354324404ba42a07dc2fe8a990c46003c0258a9a809f16d48b984470b1238c416691f4809700541698a21205221b200ec2d3153616d4510887d140d00560278015059a012c00e404f809e20ac54c82cd00960b4c5108a8f140e27ac0cc832710522a6c1e98116809f002403682cd00960e72026c0131a4229c2025c2cd009a013c03f818b002a1afc2da82d31066012c7fb8225248e38ca03fc015009e013454c810105a60884004882902260b6403f92ab296226a44678a07013a015c82f409d8b6a0fbc2c48453083a07d2045ca0324262722027c04d002a0024045800f0182013c419924722ba1ea48b9408b81160b4c51080150202013454c800915024aaca5880a7037626a461180130d7e29c42ad86a908b602742d040a780120b4c5108a99255652c44d4822111b60c2c04ed5eb14e1022e540801502020b4c51086bf00ee092403f8829153629c445489cc80ff013435f801502020024923894d0c4a1444053404d802a0404169800910560154039806d104a035a00aca5f00c62a644128a5f00c62a6441582d314422a6c004806d07a620444da8a5f00c62a6441582cd152a35d400a800905a606dc045810d043a45ca00ac2d314422a6c0048a5f00c62a64415806d059a1a3c5408555009a1a7c2448e8b136a26cc05888db002a17fc3018a711526281c823809509da0e8478d8b06809b297c0318a9905a62884004882b00da0b341e98811136a35d446d9423208e55c40438b6f05b500fe1219111113a49a2004c0091532018c0268a5e8013013403f882515360b4c04e82d9001220ac068810b1012152407d89b522e600fc88880ee807f1a3c41582cd11b62a6c1698a2106ce21b4540803f241615544d08b20821700248b9931509b2347207dc483101e44443b0917303ca4dba068c78d05b201fc00482cd105601341698a21152a281c06888090a9227ac2d78a91222245cc077c1e508fe2ccc17c40d185a62884026868f15020f4c1668a07064a18c4317882b152a297c1c6931509d6034440889b51376233c4298f1104a503461da80d0813b0024166804d0d1e2a041698a210bfa20241c683b5262a20942758a9b07a6027440880d18ec20dfc96a409d87a626d44dd88cf11b6214c52f8a07208e4864301832504b20524203407f80120b34415804d0d1e0b4c510807f013a17f4404838d104a2a6c1e98c27152a26ec42980152a2a101415b89ea802b2a6c5108c271376)) (q (ReplayFast.packedGroup 6 0x18c1ca8a5f0b6a2efc2908b9f064628842588a07008223644788bb9192a2a6c0078829152a1c6c4d488cf05ca013605a9266809701740598009146e0164026882b1532018c0098a5f009608dc035882900322d3454d8a071cc601044d9404b809a20ac54c805914e2002451b835106ae012c269406b951e01344158a9900c6297c0098009146e0e545388059152208dc4148a4b153611941e68dcf1cc649c442b872b0e5a26cc7b988e502220dca026ca7100b22a44026806b001e2a042ad8bad14e2002451b80630026297c99d8a4b18f609b4497406b906601640048a3715360f34a2589b519d23bc402687dd00d62a0404c805503664cec242406b80b2002451b8a9b079a512c4da88cf009a2a545488a7100ba02cc36c8a4b26760b2c63a404d80b229c402e80b3001212c40fd88db136a0134a258a9a809b0174059800914e207ec46f889f1442003c540804d1759016603588251532004c0358a71001e2a042ad805d01660024252805910361a62035ca7100ba02cc0048a37153601ac54c80131cc626d44d988db008207ec3ca8a0680d729c454d8009146e0f3435f805d016620ac54a806b00aa153454089b511b607ec42b845b15a901ae5388a9b001228dc1e686bf00ba02cc03580f301360fe40fd946511b626d48808d3f1cc62a043b082390c4e1a9c23981d52b8205842fa812b02e101ae0da882b14e22a6c35f805d0166002451b8019049201fc0fd88db136a01ac69f407f8d7e0d445d2406b80121d8411c81191cd901760048a37139a023c4158a9500ba55c403f8a7101721afc4128a9b079a01ac4da91011a7e398c2a68a810ec208e431381191f3901ae04789cd00ba55c405c810101b60a5c547807f14e2209454d8009146e0f34ac08a5f0d7e20ac6ba892511b6308ca118cd10aea06d42fe811b01ba194c0359349265e06ec38c406b801201aa06eca9b001228dc1e686bf15023a2c42b8f6f08b62b543548a2103763a6c905906b1c85036e03f808f139a017405c88251536002451b83cd2ae20404ac08a5f10562a5433486a308ba0154549854d140e2a0474589b51366052c1c78913119e3c6c47288f906e219940cb822d2a8d02e603f8a71011e273402e9571149620ac0048a37152220942328a9b079a3bc4a25943b136a2a4c67484850d9648548fb407f80ba023c41589cd001228dc51d80730d3e2a4410b8a5f104a2a3c5408a9b0caa15547788e991a7d0176047882500ba0024a18405d8172023c4158a9513d60adc4e68009146e0d6403f90d90036037454d83cd00ba16f41658fa714422a3c19681bf135e2a4c4a48a8101de236c138808701b63e940a985aa81df23cc4da811508162f8439f88d280bb002451b80dd15360f34047882b139a01fc86c8359017227ac54a8a712b02017418286b100aa0b3c540885708b60b2c31f405d949634e41e682df14be0adc5478297135e2a4c0778a8102162484493892b1722238c2d18b2912fe164c69f856f0b4e00c442f876115c2230c44886f9046a40d48ff865909e603ec02e410b95020adc3f98cd10aea17f408d810b1cc6189cab4410b936a26dc6ba897f0b4e183c07dc5410f8103be880862b136a052c6ba89251846169c0e0857510ba3dbc8cd40dd904a023a03fc08f104a02e44e6808f01ba01fc10b8a81152227ac4158a95001228dc54d876b1a7e0ef44da8953243d0376047882b152a2a444128ff08173273430a80b881b32a443c680a7814e3d6205cc08f001228dc4128f50811f27340048a371532018c52f85c3017227ac06c808f11e22a4406e8a07067203bc510835323da3e9c54a89b1151d03be4f58009146e485c3d78a9481bb43641ef40b9939a2a640318a5f0b86002451b835b242a07e4080867f151e2a5454895290e4226a46ba924d084a2b440318a5f2ae2292c90a8a8f0e4204045488009146e54a44d48d75249a10ac32a915917be268c471800f15020d6c503819b03263a946708569096255e45388edb01461512047c9cd1532018c52f85c30d1a002451b80d911b20aa41a981f10596281c06e8a4b00360f6c009808f105202e454a40dd939a1b3c7c58433152903664e6806314be170c0048a37178a0104503835907ca07dc3f8801b151e1b3ca948a94817329c4232868d001e2a042ad8a07001228dc54c8063008248f452f88d911e224bc54985a1010e02e490a8a8f0caa4124a9440b9801228dc4f582a91d6a0d4c07883c503cd022e5388a911496281c0458465001e2a042ad8009146e166405c892e81af163c548804f144201d404f8a94817301045d6409f803603441ed8825140e002451b8a990b6a157c2128075013e058c05c409f801228dc036918d013d03061ca8bac80eb20ac54c806314be0304165882900ea2882060c0090f5e28da05cca9113d62e7454740a78ed63ae203ac301001228dc03a80a71c8101d60048a3715360c0403a80a784f63d4203ac009146e16d41ee8bb9178a0c042e385fd10562a64004943c809f0c040538a71001e00242da8829009e01cc05c85c700ea030404e9239025e1604311855f0a060b3c12340c18b6a1b2c0b181fe817301cc90a80b8814f00745388a4b104a20a4036800f15020c040048a3715320e5454989eb152a029c2fe91650b8e109490a83f3151d029e3888395078e1eac31985411352) (ReplayFast.packedGroup 6 0x2a3c70782b1080e18e43bf81650e560ab200ec009146e012c4158a9900c6297c009882915360f3400a805d01661adc00e8a0706ba01044d9804d102e189c630933d09022d7a026c6b70ec203fc4a5401d9056014454c401390562a64009801d136a20a40048849146d0076538882b1532018c52f8009146e005402e804b13d60d1405988cf11b607ec1a68a0713022db4547818f0d8619ec34340158096002451b804d003a2a6c02a8a71002a2a544158a991ea2018c009805114be016c5484015802a2a3c00e8a9b00aa29c40048a37079a017402589eb068a1ecc15b80730ade2f842c9944b15c2219403388f312fa3d6408a83ff140e153c6be854114961af418b406780aa002451b8a71009627ac00a8a8f00ba02cc0334073809600544f58009146e2a3c02a8a7100ba02cc4da8067919e236c4c094a303f5005600e8a9b00aa29c40048a37079a017402589eb068a19a400a8a9100ce2a54778944b056e26d44db89bb19d225fc4298cd30f7e10142058115234613d41ca81650c8a19747c682a680cf0054548801d15360154538804d001228dc4158a9900c6004c52f805b9cc6078c4da8a4b184631ea00ac01d0096002451b8015152a0bb47a840159f4e1ac400e8a9b001228dc1e6804b13d601743d98833002a09fc52588af0a990156004805d009627ac05980551c4a292c02d8fa90d62297c0318a9910562a5434e88d1018631d202dc04b13d6017402a8e251496004400e8a9b068a002451b8a9100b62a5477880a71a7e281c4da88b50596091202ac009146e007454d83cd00ba012c4f58345151e0154548849700b62a5477882b71a7e26d44db89bb19d225fc4298c0319a61efc20581150a9e145c0b2886480b720ac03a85b9017501565478009146e007454d83cd00ba012c4f5834500aa281c1c7819920b20adc54a882b0d6e2a645df83aa80ab2a3c0048a37003a2a6c1e6804b13d6017405982ed0b2a2a541658a21078626bc0dd8a93009e16d404e82f92c89013e4f58a8f001228dc1e689af1526292c3468a5f052e252402a401d80ba012c4f58345001228dc4148825152a2a641ca801d00b62a3a00ec0d1009e2efc02589eb0d62389454880d7003a4732027c0d100ba012c4f583450166002451b8a71009e20a44c28a951496004403381bb19b622cc4588afd03f620941368a9880d71ac416589e080cf0174538804f00d60344033845b00e61ac4354407381a2013c4148a9500960174538806b00ce116c88f806d1526002451b8a8f073a1c3c16584c3144101ae043809114420c8494f894b0f4a09ba033ca7100ba2614525804d009627ac1a280b3001228dc2ce892f126624dc4668c3f111223847cc8daf03f6109402b82cb140e16242c58981041e2a3a027ca7101a2012c4f5805d1522013c49d8a4b0d722884165808a809f2a440048a37009a017402589eb068a2a3c32a8bd3140e1ffc8e6404d809a2a443ec805d009627ac1a28009146e013c54a82b700ce2a6c1e68ef11a7e26d44db89bb19d225fc42986950d2e334c3df84050816070c28b84f506c605945704067809a2a4402589eb009e2a540048a37001e2a042ad855514e2297c5df882515320e547508a210596281c04f95730d922a3a02cca95001228dc549806d26cd013e414882b1532018c52f804d1522012c4f5805d001228dc7a881e3149601d453886b9239901360258009146e013417687ae809b012c4f58a9500ba0d140048a37009a1ac4547804f00b22a641ca805baae61d8c50382cb0961016635e804b00ba02cc0048a370fd220947a882cb26920f0c0dd82f914e256042ad8a810c26138cb29405580b62a02027ca95001228dc549806d0e1e0e7c6698a9912f22e4469f878c809b012c4f58a95056e01740048a370fe20134549806d009e2a641ca9420809f2a4c0048a37104a015454d8a81079a34fc4d7855b136e2a3c34e8c58809b012c02e80b3001228dc0278a21009a06ec35386a90ec21e6c54d8f511a7e4d244da847f0b21013e02587f1009e2a644198063001e2a0452f855b0b6a29c2027c009146e2094070404d952a017402589eb068a02cc0048a3706020f1c6cf88db11e63ad450383170785012e02e80b3001228dc025858f00b201340278a9b079a01ac52f8063153220ac20b8a95003201cc35f806714420cbc047807f0aaa2a0402a81b5024a4d7401c81bb026a41d46768080811f017402580b300b2013c54d804d00d6297c0318a99082e01cc0338a21065e002451b86bf003220ac1e68a8f0cae2a4c0da935d037641d470788d90ec2233407f811c80ff012c02c804f15360174059804d00d6297c0318a99082e01cc0338a21065e002451b86bf003220ac4e18913037626cc9ae81b512ad01ce52f8063153220ac0048a37151e2a4410b8ef10caa2a0469f85551d3101ae03985b50cfd013e412804d00b22a3c025858f00ba02cc0048a371532018c1ca8a5f0b6a2efc11b90b70da22a4405e804f0caa1fe451089a91aea19c42128982809b013454c806b10161e32035c05d01660d5c004804b009a2a640398c75119620ac54a8a0706a228844b18a9a809b0d44025800900c6297c026882902522a6a026c009146e0d5c503804111e223641a88a2106460164547805d152a1c8464a804d24350166025805d001228dc34f86cb1532)))) (q (q (q (ReplayFast.packedGroup 6 0x17e454040fb8be62a0207bc5f5150103cea418a8081d7579454040e18c322a0206ec0f71501036e07e8a8081b3184c54040d78c2e2a0206ac641150103462718a808197136c54040c9865641ea008c3030021014e3638318806f00dc02940c586aa295a060c32520bd02f62d9828e81771e4495740b98c364002055c7411211029e6d88082814b1074529409f8bf62a02004c009171902760048ce6813700249c8409980125232047c0092351022e00489f48107002455a408180120d8203fc009145501d60048aba80e70024418406f80122b02036c0090b9901ae0048a7a80c70024508405d8012275a020c0090dbd00fe0048aac8073002436b400f80121b82006c03f007200340078a81002e29c42ad8a8f15221954899403980720b3400480390082005c01f8827001a1ecc5c68a99175600245c68a211522003c5408bc52962233440586e300c61fec3038605151e281c396914f00b9018e5e2800f1502202c37183a5282a0ea41d395cf0e560176075885d12ea1f844c88afd1332257c48981eb1dc607246e68da50a461e1202cc067175500e63d9800d104e00fc01c801700b207b40078a81151e1f7c4c98991133a2f1457e88531522244424e872d146e12c451080eb072a0cc4464840503d60ae202cc2cb1532019c4c98c4b140d010601c878b269e0104742403980ba1e2c01c90790f16209c01f803900b2018c1658009152e2a6451b89eb04ae281a031c0092a322a5c56587e1146e0864510405980720174a214039801200fc006878b1d0a208c02c80630072056c0358f030db901ae3c5805900ba003c03592b7005213fc161406b8f1601743814063801200fc02e800d0f1611d4298852b0dba1c1c3eb82670a1101663c58e8510460164031945500ba1e2c38194ef00d5018e3c58e851046018c3c58823063616c2035c5290a1101663c5803f00ba209c00687d327d60162031c90307ed016600486dd1d0a208c1e2800f1e0616a448180870b7616cc0b780390a8e187c29e84df01065844ad183f7002e016455789f703ba28b202cc4df09aa53f41c68058807f01743c5800f00c647f4888806b165a3a14794803f269e221c88f406b80d6018c3c58e6b08e645ca035c05d0f16018c8fe911101f2068c35d8fd7223e0b4c0f2406380ba03e43c58705104e003400780631e620a740c48029256e3bd435d81e5002e1f7c4c982cb119a1f54033ca3707b2281a031c00900ba03e4413800d223e43442108a9700c61f7c4c988cd26922a3c51b89eb04be281a031ca43154a27dc3ef8993119a26049a48a1280bb0024413870d00ba2a5c54c8c450939017600b870d104e2a643ef806f1325016e6f28a70807f00fc61e803880ab196432d8400809f22ec41d8fe92209003602a804f04861e2c39a8703001a0fc401c84df22e5003602a804f0f161cd48fe8703001a016c76686890d8e0b34098405b8f161cd4381800f1e3a14cc5f740598266060a02ac78b0e6a1c0c007804f00aa061434480591e561b1c35780170fbe264457e894b055101563c5804f00aa0a7c41140598e6a1a141598ecc80ab01543c587350e06013c00785330bee3c74a624051965a47f412180391d0a014202ac78b009e015441183830f16015441189430e6a1c0c02781850d0a1a2478686c50412533a02ac7350f16005c381804f001e3a143238243033a0a7478e92af00aa1b147664055a5161f5c36387df13222bf402a82df131d015650382cb0551014626f85310379013e39a9540809b4aaca58404b801220da020c24307d2090200ec5c12571005e0048a96802b002441a4013801220ba008d349188611c40648b728013002451b805d0166012c4f5801500262a540088a71002e0d3451081fb11b623cc90b8a99104a005400b834d1442004c54a8009146e012c4f5805d0166004453881fb11b623cc90b8a99136a237c44f809109622a6c7268af10a9a512c74587610df21fb43f581f30472560465240178096002451b8f51001228dc503838f002a012c02e80b306ba00440098a9513d60d1400b801d0082013425f831100d501363588a5f1216109414d4041809627ac02e8013152a0044538801d0012003c540855b0166005c548808b097e031463a8a932b0e232a00eca07151e55cc5d64011801228dc00e8a07009627ac0098a9500222a440538a9b002a0174059835d013e010454c957300b2031454740418022012c00e8013152a27ac0048a3701b2281a008c01500960174059801d06ba0c0450389eb00262a5415b8345001228dc346804d15360f347ac88f311e223d445a88cf11ca01044bf898118ea338454c8a8f01961ac41138a4b01562a0400881fd152601b40718cdb0322050412581d0809b0054025805d0166007470b835c803b002451b8015069a288402589eb00262a5400e8a9b009a2a440608ea0809b0174059804b002e10d406a801d801228dc00a834d144212c402589eb00262a5402e8345009a007402881bb00aa34fc4da89b711b60c240438b6f149609340274055952a27ac1a28761040e35240274051809601744f5834500262a545108009146e013425880b3040e0f0a026ca9128222d5a00ec05d01660292009c01500ba012c4f58345001228dc4158a9900c60e5452f801310522a6c1e6801d152201d47a8834d14423594a08891d093e) (ReplayFast.packedGroup 6 0x14d4b03407d9752057a022d13714e100e607e8eff01ed00d600a8bf3101100a6097812b0b05006e00b815b0052084c0d880350036209c01c807b0596057400787e713222bf41668369055206ec3cd86a680730b2c01c815b0052005c0d8801b104e1f9c4c88afd0c3a05c400c803504261d1406c82cd26920414022836904e206ec04382e125aa4dbc476826902da0aa2022c06d015e16241708ada8073005c0ad80290362006c41387e713222bf400c803504261d1411e857d2b0a0b2c166808f05ee1454178847f007212ec154401b8052084c01a81b10c36187406c801702b60054069807b0596057400d82cd00fa4e6c2db8453008a028405640338fce26445c8803281a70b2c01480350c3a05c400a821301b2005c0ad82cd2692011408283f91536288451b91d90fce189c4c8816115fa021c1384045a61239c496a84df2b2d00d601481b1002e056c0228827006a034c0cb939a81a700a40d880d9002e056c5498a71151e156c9484035859600a402288270362186c06c801702b60b349a4809d0fce26644af814d2d0205ac2128034813b1f9c4c88afd0a0d023e00b815b0fce264457e82cd0a0d011601481b10426036400b815b011e02cc03d82cb02ba02742c782cd153628844f58a37008a1f7a04ec7e713222e44166864302be2ae45538a2f14fe27e42ad8334811f0b2c01481b10c36023c04e857b0316114a04ec08f0052186c06c801702b60b349a480d3006b052c08580350a66355a04cca9b03722654510408f82b6005c01480d9059a01f63f189911722190c019c15f153500a6047802900fa0b2c019407da74a02740478de910121c3400b8029084a06146f48809227210746dd82cd055500ce25c8eeb00fa37a40be82cd0322162c20e814f26aa00cc0b781070265023e16580291012209c0b28277002e056c1668195274a1f9c4c88afd0332109489c8099083a1454510857f023a023c40d830d0b61066638687e71332257c2c5819902d705ac0a6419989720b3cac2814b0a0a042ca54900e832b00a44138165002e056c0ca4197884a05320cac14d084a02720b5ca9314962a545488d05091a10c20afd10114e100a60af8029101200545f9807d03221f0c3e6870d002e02740b584250309064603685868317107428a41899536190c5478a93146e288432b944d23b2265489989930c6218bc2ee877d11ca0de4249886881a71f8c4c989991322257c5c88afd030e28bc4ed8a59148a2ae45588d9f01a61de408981c91f9a3b8c43441878372586a0afc0170052202400a870d02be1d343e687c3084a114c07f8185951e2cec5484029805200520c1c6af0fce264457e82a882bf057c2c5417d90123bac89c807d0b1503d681a83b10ea2113c07a858a82e7032c097416d80724274111414fa01a053c636408f8b16143c89c841d0056023c96d416b80f6162c326913882cb06c420c82cd00fa2f347de8809089e03d2014c74703623ef420c8809004e00a417e8e7682c74c2497b415b8596056a0afc07d17e600520aec3b709ad056e1be801682a719543b68b8682a30f3c101414d95261d94547411d951e4f843f38993129e5a0433840f38056084c2c3812d1011026e21f88ac812336ec2c5408381fa55dc07d407591ca3b5c30285630bb22174420823106f101be06e806b1ce603ca035c0d10e0501761f1878103960f0201fc2430f461c1200ecdcd0d2e1a540e584628027032c07d4001802e004c000835f245211343668687031e2b3402b8ba7140d004e366844d159a068400e86cd089a2b34031833b00b9000601f8001002500fe366844d1599000625c8077029a0074503806f02a200fc03580010ab629dc53c811d0fc2264c2eb8c8480d701dc5484001807e054403b814d140e0074037806b14420b4c9908ab3000228f2035d32114ee274c3f080911322425c8528afd0c2100fe03b814d140e007403784b9010600fc03a805d00d619742ad809b05a601fc0488fcd112624bc1438e90813701dc0a6806b0ab600fc041865d0135054603b814d140e007403784b902a2156c0a98083007e017432e832914420b4c04dd0490135054e50383432baa27444e989d505a619743888a37209248420a8c06b0686272200ec6cd003901be25c806f14fa2adc55789d90ab60d0c990414d8d9a152a0a5c47f0845047e357811e8293198c33280c68287239c4da837306e2039407186e5045e216440c862f10c90506681961d1db504f635a91ad0d0610744a541038972187430d880722e600dc47e844728aa042c48f838b1a46040c0ac8822823702143578f0901761e4434181a903ca081408d96790fae126476340b1851202c209bc4470d0504c638a871310b104be07d957d01f904ae77f8d8b2c9203da094ceff0a0236ecaa680f71f7a12ac0918d98824f17045f641259dc62172090c37106f20d8c0728ae0823b047453c411b8f4a0814295811a823b29dc3888a7c8237021435794710a11002e0ab81e50e0a1c2c00587430a66040208cc0b90b660b6498a825d0e8a0baa08bcc710bd1045632e90e72775044e32e8777170d04462aa904921b9022e565807f065a022a087c7bb09ea1efa02ac7d900a904363348b12802316cc00840378f4a00da012c025246d04162e881048207174408141078ba2041a085c5d109d104062e884e481fb)) (q (ReplayFast.packedGroup 6 0x2e00b8035003600440d080330fc6264c25c8a8f14e201543f18991125a12e4538855b0b32116c247807b008a0b4c3cd911f191a002a02aca910caa3e8a022d1732766026c26f9454806b00d400b40398e4632f201ac0110342006c3f08991125a2bf44c98033140e12e45478a711496156c7488de512522e0c141845b08c22a448e184b90ab6025489a883d1526054419940338022068400d87e1132212e45478a710ab600cc548865510e500ce008801b140e2a3c0d088270fc2264c25c8a710ab60a0c314862d119a2a541b2862712ce0d9c01983c501624ecc4118a930ec22d4a019c01b151e004416984b914e2156c31381a10fc2264457e8719037644d454993b322e6447c23e945480372a6c00b8011003600cc01c8035008a068405740458342189c6b48a8f146e281c0418a910caa1f844c988e51226177467040398022068401987e313222e4401c8035802206843f18993006626445c888e501b2004401a8083102500d63138a07146e03dc1e6940480672a6c00b8011034200cc5d4862700a900ce00d8033017216cc00881a11ad21f844cc895f006a005439b80f30aba1f1c3e480bd22e500d65489633152500ce022801b0022036405b8035012216cc43380330b0d024600d80110342026404840358b82049c2c3931500f200d205bc0d9002a1cdc40480d32629026606c80110c4e03dc06e803507664c5422482a080372a6c00d80168053076c05b401b8022026400d81a1005202ba05fc2d507d900a60d08a8f146e281c041838f0fc2264c4c8899d11ca2e444298373215e101c07385dd050a3cfc489401b802e00440d0801b013203640148627015d02de9b7894a815f477451b40999536005c04c80150e6e033400d8011034202bc2db80b717ea1d848fe82bb00e102de2db86270c5e18c476c80b7151e281c5108a910fc2195402e899313223b7c439886903263b8a057c0110342026400a87370fc626445c880af101e1d8417580db262902be00881a10fc6264457e8b911326026400a87b30dc603343178631139a0b4c044ca07208e288404483d30192482c05787828133026400b40b78c7a16a204cc099002202fa04cc0110342033400d86270fc2264457e82d3208e026404391de813327340d08a4b0fc2264457e8b91133230fc50386310c5e189c00a9047144202643d98087019202dc2d8845b09dd02660d087e1132623345038a8f222a264457e8b91152602648238a210d1a032490580891dae05541fe40cd9536005c00d801101b200a431380bf834202463f18991172201561698e1c8053015407b80fb0b6e00a200dca9b002e006c05f801103421f8c4c88b910073020c0af401b8072006c54d403981b202fc00a80110e6e202404883bb1b3209ac13a807d0b16160c03680cd019e2c543e382292861006e00b80bf01b2006c0368015002206843f189931322253c5c880df0b1610946dd803901f605643138455149e587c72888130a6e1edcab18f51021a498433a40df8022068406c801b0afe01e45f980d905fe281a05fca9b002e02fc06c804580220b4c0d08ba902be01144068e1c817f005400880bf0e6e202498a8017153606843f189911722034c022876101b745cc26c870281a7032c07e806f80de036c98440bf802e2a6c05f82d3002206843f189911722057c022880d2bc65a7432b87d10be102fe0698035017e162c1c08038817f034c01a838d0022015c06f8dbb01f6189c16981a1017d037e0d080de817f1f8c4c988cd23920b9405f40dfa76a281a069c0dd0072162c2c1807900d902b633d858a812304b4091858b1b7603f203ecdbb0e1101567ba80fa80673e1401c40299f0a0242008c2cb00220ec42588011206a186c01493a514e2056c008838d002e40d430d80f50066209c1d884b909d6156c3f3899d10a610144c8892d15fa264c4728a8f146e2a5451082b5027644cc1b980e300a901ee5478043a26a2a4a019c2cb002240d430d8029002e4e941d8815b0c86010c00a80330e86186c06580fb01fa0564983404380220ec432190350c3600a400b93a501ea056c021807d154e29fc55c855b2269010e00890350c3600a400b807b01ea0ec40ad80150086162c3a6812901f6189c3f186432a7500a61658028810757f454d40438c36006c0b985868053004481a83b1002e056c0418011076200a4413815b002e0e3481a861b01ea010c25884eb14422a54027c7e7133a214c4c88afd132623944a786e3080a101c15782b5149627345478a3706d2059c65b885901120dc40bd804e808700a441384b9002240d430d80f50762005c0ad804301722a4c547850714e2195c7d188d8808712e4275838d09621f9c4ce885313222bf44c988e5129e101454a82b514962a3c5108a37029a5a042158177070d00a601480150f661b8c00883b1071a005c0ad80ad1536190ca268993132226744728b9115fa214c7288be106d2288451b863121ce3acc6dc8783008602be4a28ae4815b00a400a8011206a0ec430d838d002e056c06580fb01fa056406f8163045656dc3f1409d84560482041c0b9013900a600883b1206a186c07a801702b6062400883b1206a186c07a80150e9a0ee400d82f50b1604a4041401b8052161a008c01b06060042050c1010e150046165801b002e056c16680110139023e25c810b0a66) (ReplayFast.packedGroup 6 0x51c4c88afd05a6411a030c58f15260b3451b82cb14422654198877b0efa18dc0a38eb311c226743ef405595262a3c00095812269004e06b8012809f1cf43828703123e533c7c440238ea20b2c01189de808b15543018b648087155489a404197222bf439f8039a0f61e0a01acb9115fa586c374830680630e3c2604029948a0bbc70c84a11429009e66981ce804b145c28c82dc800f0514003840a803b13e427d8cd080370cc46cf40118aaa3a5a003c62d02723512000c0170022281c0d08007004a007422680011f12063c0144001800e004400d84b9140e009400e8827000201dc0d08a3715262a441c784112642015c2ad84cf14e1007600380310e7a006c00680250022281c25c81a1146e292c54a838f0fc22dc44c989991322267446688e512be2bf442982e3001e063c47e8027152225144a584b106d2288412c8457007a1db4310801c804f001c0c7873d11fa006c0068a950022009450381a10cd21a344a5802680630094008801b0062281c25c81a1146e292c5488a93071e1f8432e89931332267448988cd11ca25144af88530ac632440078113022a2b8441e81752bce0cfa018c01b00620cfc0128a370022001c3468a07034219a43f089931322267446688e515fa214c648818f004e23f44a540318022281c0128a37071e001c34681a10cd21d4c3a38213152a1f845b889931322267402b88cd11ca2bf44298c91015a009e51b838f09620efc1b440258022006c0d08007004a009c41380770e7a1fbc2268f89031e1f844cc884f05a62a544f5941120cd009e003801b104e00940008077152a2a445a18a9313d6197484991c2804b006c00881a1000e009c0188827140e00d4012804113e500d639e8034804b1cf425c82130c3608fc012956d134a111c08040318022001c0d0801b004e2a445038a4b104e2a543f0899912be25fc4c9896706ce2d0c54995e7092a109c32e8d0508be00c401c8041298e04dc4a5403985b219a40f68035042606b447e803b12960bec0e48a2080631c345e686f3021252e48124027804e45cc018844711fa1e6c01bcd31245d00c650382d322e6111c17f8d310205009e401873d179a1d4425c82d322e6111c01b8f5d0b16042c03c814b00d9006e018801b002a009c54d8011000e068451b838f03021f843638993132223345c882e32c4e063c70c40318072006c00a87b3004e00440d08a9b15221f844c98991133a2f9c4668b9115fa214c7ff873f237a00c446480430dc60b4c510808907a654cc07782590571010e5488a9b152632648e140398036001c00a87470022068406c803590124c5422782fe804f00440d08007002a0dac0c7801b004e00a69918a36804f001c35787470e5d006e0088a06801f03941e54007800e005a005c3c91fb9001e0038a8e800b05e441c8005107a0adc4b888010f76043c3994007801e0c0400580110342001c00d8a070972009c371800d0fc22674429899912be264c47288cd146e2a4454a8365071e26046488655128a374497681930ac63b8c41e88bf1156564c0e680e510022df2013c56727c2281c25c8a3715262a443f08993133223344b389451226257c64885630326209c0028045152a0534b4088ff0916404c72e400f800e004400581a10036281c25c800f0dc61f844c98991119a239457e8a3714422a442588369071e32440f5865506e24bb40e48fe91dc622fa007c0070022002c0d0801b140e12e42b393e1146e2a4c51084b1071e2dc489087e10326264c4c8899d11ca244c76b8afd10a633842b1883b04e232540718875016a235a005ca8f0036002c00881a1000e003c70b87e313262334078879b140e12e4013855b017e28d4a889168804f1e6c0068a07097228dc54a838f0fc23c1c4c9899913d623344728283122630fc0ed8bfb06ca196488f86c1149600a422d8fd725361c2c7529400801f002c00880070036364c013800f243a562c25c855b0fb200340d08a07146e29c451084b1152a0e3c5c087e1006a292c4c9804f129e00e2013c00b0022001c00d8d930d1a0684503800f00761f844c98991133a2bf44298026806b434c2b68396804f233451b83690506244c1c7898121ce19641fe400f8f3612e40c6942725aa1c2c01385310201002e00880070036002c70b8035001e2a3a01ac8270035003e3468a07097206843f1807b0ac615844c988cd13222bf451b8a9306d22a544c0838f052643a41fe400b951e29c400d84b90ab6010a003c0170036002c00385b3001e046440d8e5f0b51003e05c851d0972042c8b9843f08e2197a003ca8f001e00440d0800b0036209c01a80070fc226644af8044800f16dc16c83eb00e2084c30e8807047e001c03e94550682138201ac2d300690116b40816a806b006c41380110342003c5038a4b0fc2264c4c88afd1332257c25c8a95119a253c1b28a21139a2a4414a865502a6251401c8913006a0f440468c9c806b158c32a8869038e3b8c0309114806700cc1e88147193900ce437863a801f2a3c169800b0036209c019879b22e62cb423f80ff26de003c0ec8e85062616dc6ab40338022006c50381a1104e002c01985b7061e1e9c3f08993129e2a540db81d926de45ca019ca4b2cc212e41b38a950fc2264c4a780390fc2264c466836512ce2a4c0a69681139a244c8d285630326104c1d1806116e1))) (q (q (ReplayFast.packedGroup 6 0x2bf44cc897f003e017c7908b710bfa17fc1c683a110122164386908310c9008e008800b0012000439e879b01f23be4a678d31009d007e420883b10d204c48414011802e2a3c02a800b0342002450384b90aaa0044899401b928a43f4489401385221e1a008c7e313262334491801106ca0a0c32c80c7063e0b9a005c0170596000400484b900aa004c005800d0e7a0b3417787df1326264457e8999187e23942aa801f14422a4451b84b105522a5400d81af0d9a072c4898f8914961a4c21294cf05ae1244384853f0139007e3cd80f9010a1c140ab911f08424d22005c7df0016002425c80550aaa07a2005c00b00aa007c00980271246264c0118012804f0b3400484b90aaa15c421293490296023c3a8850305e62022005c00b001212e402a85551526288454883312641008e3f1944d159e011c1a380230109002e0048a21066229c4549868d097201542aa801f0fc6264c4c8899d12462bf442982cd146e12c41b4882721122a5476b896711f22394276891300160e4401380e701ca3a941b68c710e26144a013c5e70dde0de200fc009097217f402a85550bfe2a4c51083310fc6264c4cc8991133a25fc57e8853003e4c84548401f801228841988827152a1a341668a3709620da400484b91dae239419884ed1226002c1c6839106c6202475288ab0e1a0de411786ed004d004e1658a8f059a004c000801f14be002400684b90aaa2a545108a3709620cc43ef8d4118f244cc4c98991133a10dc21786550cb6239457e8853003600f4005906b07260e4442c401f859a0024009800d0dc612e400085fd14be155430185ff152a288451b84b106621f7c8998993133226444ce86550cb61964472897f15fa214c00d800b071a0e444048ea510b21c341bc88bb210608d2009c009008612e2005c00b12e60dcc07383fc8013005c54d801f0002005439b8013001200a401581a10fc626445c88993119a248c52f8a070e7e155402280310ae210943418d2d0d8a1b1c5488a4b13d63ffc8de82d70ce500c64c88b9113262394004803100c2204a018c029140e004c00485d505a628dc0418ce0805706843f18993119a248c52f8a07151e1554141804500563c842b88365209500ae50381a10fc626445c8899311ca19e41e68ce10baa398a014c2cb0013005c54d8029003e004c00a86e30f66000400487e31326264452f855515fa2e440048a21140e0f4c905881112261a440204029802e476c00a801f00523064045836703060bba014c013002a007c000801715360df437187b314be2a3c51085550fc60f4c4c98991122619540204013803e0054018801305a61cdc4a5806b01a24e9c3e38e188027007c01880150e6e000401a802b0052018c0048a9b00fe28dc1c781810d8e36748fb8e190d061d240c781ad0882014c17180eb1196004c5c886d28053000400a801f0e6e00c401a802b146e3d443638e191b3a06b48fb868308821d2402980eb0026189c02e8a2f00522ce43ef405d8342477201dc789255d00ae39b82ef0d8a392406594cf1f7a146c01540318062005a01ac015003e1cdc01a801f002a1cdc037803b00ba510c5f1405da62a0e2c11f802b101100ee39b806f013e03448b94031953600c400a801f05a628dc39b87df13222e4469f876100d6252a01ac0d701a5004e00980f7005703840154031953600d4000803103421f8c4c88afd1722297c5478a211522281c32a83d3237a1d6425390b4806b00c40d087e31326239400a801f0e6e1e24382822b006a190c51b8b85140d00d600f80150e6e1e240359172806300c4166800114be190c5478a2115220cc43ef865500ba26449818b9115fa3e4c85a4031802a007c39b878900d64d2200fc01715361f7c0368083146e2a4c00f8001006200d452f8555002a1d1c4c98991124623345c896271a7e1cfc0af836b0d5e34b43b090a9031e10945fd86a71df203fc43a8c910ae215d44f581bb03c2292c01d860316fe01a2036c2d3006b0054018806d1536190c01a8187136a2f9c3f18071014d00d651083310fc600d44c8406d95262a6c00f806d13262334491800114be01c42aa801500621d1c1b58d2d031e0b3421285710bfa202451082bd140d01b63f182cd0341007e549806d003e197402a803115221f6400a874706d634b4165818f084a06843f18993124623342b885fd10120e341718a0680db2a6c00f8055002a00c43a380711a5a1094036807b0fc651340d080c5011501ee32187d9002a1d1c4c98991124623945c885712c3617f43768a3710120e341b8406d802a0b340d087e31326248c4668a070fb21d1c1b58d2d031e10941718ccd0ae1007e54d806d0062005403d807d059606843f1899117220b4cb0f86272862005401887470d8e252c3418445003e014c07080fa80fb047c4a580d501522f2a03dc05500f606849818a7080f70b2c036ca9b00da01c65108a9106622ea464c406d80aa00c400a87470d5e000451083d306621f8c4c9899117222bf470e881117c21df40368a07094e1d6431b406d810a244c06195808063005c0188a9a80ab000452f4031806201548e4806185a6020a02aca2117d23872018c031008700045498a8f0086297a018c0550002297c54980610342281c3f18993132223344728b9100da28dc04180311a7d01b64c88b912142163c3bd877d0c6e) (ReplayFast.packedGroup 6 0x30c001402383ae000400580050042004c3578ac9001a1c343f18993132223945c88afd0022190c0118a45157229b4517828d072a1c7418483731eae2f143984023800234b404286af10221d8496492af014a45840f24021802a075c000801300161abc38681372691007e393871d1565007607c879b0e0a00840ab8fd7223d006627d86010fea29945368a3316321c7c0a1400d8d5e007c1bb8f310075002e00c801d002200343d986e315361f844c88b9115fa004c3468a21001628da010c00105961c149a4815726dd00160098005004601dc01084b9004a1f8c4c98bc5104218045328a33287e299a012c00109721acc3cd80ab1bf24ab43528f3108ee11cc0504023800a00763f08993178a0072010c0050029007ea38800080371f8c4c98923178a15c48f1400f8c020b22002c0010026003c25c800d0022006c002870d02364aaa00dc00f001a004c03b8018800b00143f140138036004a00eca37152a54a4547401b800e003c0068011001e12e43f08993146e352c5e28607152612c4105849d0e3e01d200cc2bf0fc100164c98bc500090046165800080130b7c000c001002500163fb860114bd000600081a1002d000600b800f002200043c880bb040a06ec22d8005000e1f8c4c8892d15fa264c25c806705a6288418383c51046189c02d400580021f8c4c9800700221abc007879101fe45cc0334001801e003425c80010fc6264c538855b04150006003800f140e12e43d980010fc6264c0048a5e8003003c503800d0972159c019800115261f8c4c989991322257c57e8a91178a2884a5887fd0c161c7438f80310ef2006c0e48dcd06161ddc13040018002004400780330102281c363800500321f8c4c988cd00ce288416c8415097500160088a070b660e940134001801e003425c801d0052001401280010042007c32e81c507c242544cc89910aaa257c57e8023005638fa002c0b3001e281c00684b90f6600d400283a5005e00b4531402f8cba00ba01ac029003a02cc0078a07001a12e42b38a93152200c67c78993178a2334a5887fd144201247e6887711ae0302014c007152202cc0078a07001a12e43d98029000a19741d2802f8222297a016c555005900160028a64805300443638a070052113c02980790c9e0e5a00ec00f140e003425c801105a6028c01880350002008400e801f071e19741f0909516e2155402b80230b6e133c0174035801e00ce16980588063028c007800d05a6281c25c834f0fc6264c46680671522000400e865d071e0b948af8057004616dc017ce87028100b63008ce5000900ae185845b010e313a004c9230012436a014c5b71c621692013cc31224e3d92008c011002d00060008ab6804b00045164023800229aa010c001155d007e00089f6803b0004521401b919a3f346f581248023000400887b30095004e000804a8023004454a800f190e003402640118002003c4888abc801f0004039400b87ba3e4c01c400980ca1e4a003c001153100163f187931325000e2aa8df48003005c00488270006002c0048a07067a004425c80010026297c5488a950fc615544c98999133a248c46688e511f225fc4298045003e2a4c39e801d2266251400d8005026a003c1a58a37269e1c0c01f8e850ccd001644c8661107620f400484b90aaa002c503833d002219a43f98801000e3fb400282e2800f002c50383a1000e216457082af021d007e00484b90002297c2aa800b263a281a009c00300160024503833d002212e40008a5f15222a5451087e30aaa264c4cc8991133a44cc9908923119a23944bf8afd125a214c549804503d61cf400e8013026a0f4404b800f06960c245388a370e061c1404680511399007600484b90aaa00440058a070aae017c0c782010ae9004e00484b90016281c4a288f90aaa0cf499080110cd21fcc00d889910d2001c7f69121000b05a46508004800f223c00880090016281c25c838d071e0e846f480e910ba17f426385e68007002441380030026001c54940138022002c00480010e7a1e6c009813d01f22634a674007801200440058a07067a1f8c4c8892d133a214c02a8003152a385c5388007097226644bf801f0039001e25c910b000e273415b84b6803f155449680250c523d2c26585271d86116c8d689ea803b1f8c4c98555122619941288923008a26644bf8967003a008438984c90bfe422c790842d25ea144a00ec7e3132224b44cc897f132623344918faf003a155c02f818f0aea0b9421283a10d1220fc386823b08b1007641e883b047604c43dd40138022002c004873d0f3600dc7c44003801212e40058a07067a1f8c4c9892300aa01142aa899115fa2334008868d0cd2202c3f98a21152a000c549802314e242fc00e87e313222bf44cc897f1326248c076801308b1007600e8645074237ba001c0090016281c25c833d0fc6264c4918055008a15544ce8853132224b457e88f9119a202c2768003005a00bc1e8809700660c2412c813f0126045a001ca9500aa002425c85550016281c19e87e3132613b476b8913124601144cc897f11f2233400f84cb0ece12540018f210bc220ec09891b48007002425c800b140e01142aa80110cd217f42ff81492a8e21742ba82e7071a229442080031012067c29f870d1af9007e004800b140e12e419e87e313263b5c49180451322)) (q (ReplayFast.packedGroup 2 0x21400e9539003e52ec1e387e1072a352c7928993132226745e288e515fa214c7c1837106e60c1c2ec90e710e6216445d817e801b004c005800303ae0024000870d2946046a001c0150042008c3f18993178a000c00787f680070004009800b00421abc00680230fc62f9c38680851a5a109400880190036) (ReplayFast.packedGroup 1 0xb8003059a0002001c01106fa001c0eb80090002003400980030972002c002870d2946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h105 h112 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3184 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,Z4052,Z979,Z979⟩,(R u32 Z1589 32),Z2335⟩,⟨⟨(R Z469 u66 66),Z3432,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1116 7),(R (R Z4132 u48 48) u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2586⟩,⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R u70 Z1938 70),Z2742⟩,⟨⟨(R Z814 u25 25),Z3830,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u89 Z1460 89),Z2161,Z2824⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,(R (R Z4069 u48 48) u112 112),Z999,Z999⟩,(R u65 Z1679 65),(R Z2378 u112 112)⟩,⟨⟨Z507,Z3488,Z507,Z507⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,Z2630⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2764⟩,⟨⟨Z872,Z3868,Z872,Z872⟩,(R u32 Z1492 32),(R Z2196 u59 59),Z2846⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z4087,Z1043,Z1043⟩,Z1722,Z2421⟩,⟨⟨Z556,Z3522,Z556,Z556⟩,⟨Z1202,Z4165,Z1202,Z1202⟩,Z1850,Z2683⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,Z2023,Z2786⟩,⟨⟨Z903,Z4017,Z903,Z903⟩,(R Z1531 u96 96),Z2264,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,(R u57 Z2503 57)⟩,⟨⟨Z586,Z3579,Z586,Z586⟩,Z1286,Z1892,Z2699⟩,⟨⟨Z735,Z3791,Z735,Z735⟩,(R Z1424 u96 96),(R u57 Z2081 57),Z2806⟩,⟨⟨Z939,Z4034,Z939,Z939⟩,Z1550,(R Z2297 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3209 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4056,Z985,Z985⟩,(R (R u32 Z1611 32) u64 64),Z2346⟩,⟨⟨Z477,Z3439,Z477,Z477⟩,⟨(R u7 Z1124 7),Z4137,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1798 u67 67),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,(R (R Z1345 u25 25) u59 59),(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3839,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u89 Z1471 89),(R (R Z2167 u105 105) u122 122),Z2833⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3295 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,Z1695,Z2393⟩,⟨⟨Z519,Z3498,Z519,Z519⟩,⟨Z1158,Z4153,Z1158,Z1158⟩,Z1835,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,(R u71 Z1988 71),Z2768⟩,⟨⟨Z880,Z3876,Z880,Z880⟩,(R u32 Z1497 32),(R (R Z2217 u105 105) u123 123),Z2853⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3328,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R Z1053 u69 69),Z4103,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,Z2427⟩,⟨⟨Z563,Z3550,Z563,Z563⟩,(R (R Z1215 u72 72) u96 96),Z1860,Z2687⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1394 32),Z2049,Z2791⟩,⟨⟨Z913,Z4022,Z913,Z913⟩,(R u32 Z1536 32),(R Z2271 u112 112),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3385,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1089 70),Z4120,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2541⟩,⟨⟨(R Z601 u5 5),Z3596,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1294 u25 25) u58 58),(R Z1902 u69 69),Z2707⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3805,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1430,Z2122,Z2810⟩,⟨⟨(R Z948 u67 67),Z4039,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1571,(R Z2302 u61 61),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3233 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z991,Z4060,Z991,Z991⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨(R u7 Z1130 7),(R (R Z4141 u48 48) u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1820 u44 44) u52 52),Z2607⟩,⟨⟨(R u6 Z642 6),Z3670,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u89 Z1350 89),(R u70 Z1951 70),Z2755⟩,⟨⟨Z847,Z3858,Z847,Z847⟩,(R u32 Z1483 32),Z2181,Z2837⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,Z1704,Z2398⟩,⟨⟨(R Z526 u67 67),Z3508,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u32 Z1174 32),Z4157,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1839,Z2675⟩,⟨⟨(R u70 Z679 70),Z3719,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1382 32),(R u71 Z1997 71),Z2777⟩,⟨⟨Z889,Z3881,Z889,Z889⟩,Z1514,(R (R Z2222 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3337,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1741 u66 66),(R Z2432 u112 112)⟩,⟨⟨Z571,Z3568,Z571,Z571⟩,(R u121 (R u89 Z1252 89) 121),(R Z1875 u5 5),Z2691⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,(R (R Z2063 u72 72) u112 112),Z2796⟩,⟨⟨(R Z924 u3 3),Z4026,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u32 Z1540 32),Z2276,(R u128 Z2900 128)⟩⟩,⟨⟨⟨Z451,Z3403,Z451,Z451⟩,⟨(R u70 Z1097 70),(R (R Z4124 u48 48) u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z610,Z3615,Z610,Z610⟩,(R u89 Z1298 89),(R u6 Z1918 6),(R Z2721 u61 61)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3817,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2138 u44 44) u58 58),Z2814⟩,⟨⟨Z954,Z4043,Z954,Z954⟩,Z1576,Z2317,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3237 u59 59) u61 61),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z995,Z4065,Z995,Z995⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨(R Z495 u3 3),Z3471,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1144 71),(R (R Z4145 u48 48) u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u89 Z1359 89),(R u7 Z1967 7),Z2759⟩,⟨⟨Z860,Z3862,Z860,Z860⟩,Z1487,(R (R Z2191 u44 44) u59 59),Z2841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3317,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1032,Z4083,Z1032,Z1032⟩,(R Z1715 u2 2),(R Z2406 u48 48)⟩,⟨⟨(R Z551 u44 44),Z3515,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1186 u8 8),Z4161,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1846,Z2679⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1386 32),(R u71 Z2003 71),Z2782⟩,⟨⟨(R Z896 u66 66),Z3885,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1526,Z2257,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4112,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u66 66),(R u57 Z2496 57)⟩,⟨⟨Z577,Z3574,Z577,Z577⟩,(R u121 (R u89 Z1260 89) 121),Z1884,Z2695⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,(R u57 Z2074 57),Z2802⟩,⟨⟨Z931,Z4030,Z931,Z931⟩,Z1545,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,Z1307,(R u6 Z1924 6),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3826,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2143 u44 44) u58 58),Z2819⟩,⟨⟨(R Z975 u52 52),Z4047,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1582 u96 96),(R (R Z2327 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3198 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,Z4053,Z980,Z980⟩,(R u32 Z1595 32),Z2336⟩,⟨⟨(R Z471 u66 66),Z3433,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1794 u67 67),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1339,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u89 Z1465 89),(R (R Z2164 u105 105) u122 122),Z2829⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3263 u123 123) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1000,Z4070,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),(R Z2379 u112 112)⟩,⟨⟨Z510,Z3489,Z510,Z510⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,Z2639⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u7 Z1977 7),Z2765⟩,⟨⟨Z873,Z3873,Z873,Z873⟩,(R u32 Z1493 32),Z2201,Z2847⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z4088,Z1045,Z1045⟩,Z1724,Z2422⟩,⟨⟨Z557,Z3524,Z557,Z557⟩,⟨(R (R Z1210 u72 72) u96 96),Z4166,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,Z1851,Z2684⟩,⟨⟨(R u7 Z701 7),Z3752,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,(R (R Z2033 u8 8) u48 48),Z2787⟩,⟨⟨Z905,Z4018,Z905,Z905⟩,(R Z1533 u96 96),Z2265,(R u128 Z2887 128)⟩⟩,⟨⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u6 Z1077 6),Z4117,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3589,Z590,Z590⟩,(R (R Z1291 u25 25) u58 58),Z1895,Z2700⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,(R Z1426 u96 96),(R u57 Z2083 57),Z2807⟩,⟨⟨Z942,Z4036,Z942,Z942⟩,Z1552,(R Z2299 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4057,Z986,Z986⟩,(R (R u32 Z1612 32) u64 64),Z2348⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨(R u7 Z1126 7),Z4138,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1346 u25 25) u59 59),(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3840,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R Z1478 u125 125),(R (R Z2168 u105 105) u122 122),Z2834⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u128 Z3301 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,Z1696,Z2394⟩,⟨⟨(R Z521 u67 67),Z3500,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1163,Z4154,Z1163,Z1163⟩,Z1836,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3715,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,(R u71 Z1991 71),Z2770⟩,⟨⟨Z882,Z3877,Z882,Z882⟩,Z1499,(R (R Z2219 u105 105) u123 123),Z2854⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),(R (R Z4105 u48 48) u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1731,(R Z2429 u112 112)⟩,⟨⟨Z567,Z3563,Z567,Z567⟩,(R u121 (R u89 Z1246 89) 121),Z1866,Z2688⟩,⟨⟨Z709,Z3774,Z709,Z709⟩,Z1395,(R (R Z2059 u72 72) u112 112),Z2792⟩,⟨⟨Z916,Z4023,Z916,Z916⟩,(R u32 Z1537 32),(R Z2272 u112 112),(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3386,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1091 70),Z4121,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1768 u3 3),Z2547⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1295 u58 58),Z1905,Z2712⟩,⟨⟨Z766,Z3806,Z766,Z766⟩,Z1431,Z2124,Z2811⟩,⟨⟨(R Z950 u67 67),(R (R Z4040 u48 48) u112 112),(R Z950 u67 67),(R Z950 u67 67)⟩,Z1572,Z2304,(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z992,Z4061,Z992,Z992⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z486,Z3467,Z486,Z486⟩,⟨Z1132,(R (R Z4142 u48 48) u112 112),Z1132,Z1132⟩,(R (R Z1823 u44 44) u52 52),Z2610⟩,⟨⟨(R u6 Z644 6),Z3672,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u89 Z1351 89),Z1952,Z2756⟩,⟨⟨Z854,Z3859,Z854,Z854⟩,(R u32 Z1484 32),Z2183,Z2838⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4079,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2399⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨Z1176,Z4158,Z1176,Z1176⟩,Z1840,Z2676⟩,⟨⟨Z682,Z3721,Z682,Z682⟩,Z1383,(R u71 Z1999 71),Z2778⟩,⟨⟨(R Z892 u66 66),Z3882,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1516,Z2251,Z2859⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3339,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u6 Z1063 6),Z4109,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u66 66),(R Z2433 u112 112)⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,(R u121 (R u89 Z1255 89) 121),Z1880,Z2692⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1411,(R u57 Z2067 57),Z2797⟩,⟨⟨Z925,Z4027,Z925,Z925⟩,(R u32 Z1541 32),Z2278,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z454,Z3410,Z454,Z454⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z612,Z3616,Z612,Z612⟩,(R u89 Z1300 89),(R u6 Z1920 6),(R Z2722 u61 61)⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2140 u44 44) u58 58),Z2815⟩,⟨⟨Z963,Z4044,Z963,Z963⟩,Z1578,(R (R Z2323 u105 105) u125 125),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u128 Z3245 128),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z996,Z4066,Z996,Z996⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨(R Z496 u3 3),Z3472,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1146 71),(R (R Z4146 u48 48) u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u89 Z1360 89),(R u7 Z1968 7),Z2760⟩,⟨⟨Z863,Z3863,Z863,Z863⟩,Z1488,(R (R Z2193 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨Z368,Z3318,Z368,Z368⟩,⟨Z1034,Z4084,Z1034,Z1034⟩,(R Z1716 u2 2),(R Z2407 u48 48)⟩,⟨⟨(R Z552 u44 44),Z3517,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z4162,Z1190,Z1190⟩,Z1847,Z2680⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1387 32),(R u71 Z2004 71),Z2783⟩,⟨⟨Z898,Z3886,Z898,Z898⟩,(R Z1528 u96 96),Z2258,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u6 Z1071 6),Z4113,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨Z578,Z3575,Z578,Z578⟩,(R u121 (R u89 Z1261 89) 121),Z1886,Z2696⟩,⟨⟨(R u71 Z729 71),Z3786,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,(R u57 Z2076 57),Z2803⟩,⟨⟨Z933,Z4031,Z933,Z933⟩,Z1546,Z2287,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z463,Z3424,Z463,Z463⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,Z1783,Z2579⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,Z1309,(R u6 Z1925 6),Z2729⟩,⟨⟨(R u1 Z804 1),Z3827,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u89 Z1455 89),Z2154,Z2820⟩,⟨⟨(R Z976 u52 52),Z4048,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1583 u96 96),(R (R Z2328 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 Z3199 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z981,Z4054,Z981,Z981⟩,(R (R u32 Z1609 32) u64 64),Z2337⟩,⟨⟨(R Z472 u66 66),Z3434,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1795 u67 67),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3653,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1343 u25 25),(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u89 Z1466 89),(R Z2165 u105 105),Z2830⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3291 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4071,Z1001,Z1001⟩,Z1693,(R Z2381 u112 112)⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1376 32),(R u7 Z1978 7),Z2766⟩,⟨⟨Z875,Z3874,Z875,Z875⟩,(R u32 Z1494 32),Z2203,Z2849⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3325,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,Z1725,Z2424⟩,⟨⟨Z561,Z3531,Z561,Z561⟩,⟨(R (R Z1213 u72 72) u96 96),Z4167,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,Z1852,Z2685⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1392 32),(R (R Z2035 u8 8) u48 48),Z2788⟩,⟨⟨Z907,Z4020,Z907,Z907⟩,Z1534,Z2269,Z2888⟩⟩,⟨⟨⟨Z437,Z3382,Z437,Z437⟩,⟨Z1079,Z4118,Z1079,Z1079⟩,Z1754,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3591,Z596,Z596⟩,(R (R Z1292 u25 25) u58 58),(R Z1900 u69 69),Z2704⟩,⟨⟨(R u32 Z745 32),Z3801,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1427 u96 96),Z2086,Z2808⟩,⟨⟨(R Z945 u67 67),Z4037,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1553,(R Z2300 u61 61),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3231,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z987,Z4058,Z987,Z987⟩,(R (R u32 Z1613 32) u64 64),(R Z2351 u48 48)⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,Z2594⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1347 u59 59),(R u70 Z1949 70),Z2753⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3841,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1481,(R Z2169 u122 122),Z2835⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 (R Z3311 u112 112) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z4075,Z1013,Z1013⟩,Z1698,Z2395⟩,⟨⟨(R Z522 u67 67),Z3501,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u32 Z1168 32),Z4155,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1837,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1380 32),(R u71 Z1993 71),Z2771⟩,⟨⟨Z884,Z3879,Z884,Z884⟩,Z1500,(R (R Z2220 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4106,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1733,(R Z2430 u112 112)⟩,⟨⟨Z568,Z3564,Z568,Z568⟩,(R u121 (R u89 Z1249 89) 121),Z1869,Z2689⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,(R (R Z2061 u72 72) u112 112),Z2793⟩,⟨⟨(R Z919 u3 3),(R (R Z4024 u48 48) u112 112),(R Z919 u3 3),(R Z919 u3 3)⟩,(R u32 Z1538 32),(R Z2274 u112 112),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3388,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1093 70),Z4122,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1772 u3 3),Z2548⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,(R u89 Z1296 89),(R u6 Z1912 6),Z2713⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3810,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1436,Z2126,Z2812⟩,⟨⟨Z951,Z4041,Z951,Z951⟩,Z1573,Z2306,(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3235 u61 61) u64 64),Z187,Z187⟩,⟨Z993,Z4062,Z993,Z993⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,⟨(R u71 Z1139 71),(R (R Z4143 u48 48) u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3680,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1353,Z1958,Z2757⟩,⟨⟨Z856,Z3860,Z856,Z856⟩,(R u32 Z1485 32),Z2185,Z2839⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4080,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2401⟩,⟨⟨Z528,Z3510,Z528,Z528⟩,⟨(R u32 Z1178 32),Z4159,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1841,Z2677⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,Z1384,(R u71 Z2000 71),Z2780⟩,⟨⟨(R Z894 u66 66),Z3883,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1517,Z2252,Z2863⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3341,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u6 Z1065 6),Z4110,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1743 u66 66),(R u57 Z2490 57)⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,(R u121 (R u89 Z1257 89) 121),Z1881,Z2693⟩,⟨⟨(R u71 Z723 71),Z3782,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,(R u57 Z2070 57),Z2800⟩,⟨⟨Z928,Z4028,Z928,Z928⟩,(R u32 Z1543 32),Z2280,(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z457,Z3412,Z457,Z457⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z613,Z3617,Z613,Z613⟩,(R u89 Z1301 89),(R u6 Z1921 6),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3824,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1452 u61 61),(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨(R Z973 u52 52),Z4045,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1579,(R (R Z2325 u105 105) u125 125),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u128 Z3246 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z997,Z4067,Z997,Z997⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨Z504,Z3479,Z504,Z504⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,Z2626⟩,⟨⟨(R u6 Z653 6),Z3701,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u89 Z1362 89),(R u7 Z1971 7),Z2761⟩,⟨⟨(R Z866 u2 2),Z3864,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1490,(R (R Z2194 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1720,Z2419⟩,⟨⟨(R Z553 u44 44),Z3519,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,Z4163,Z1193,Z1193⟩,Z1848,Z2681⟩,⟨⟨(R u7 Z695 7),Z3739,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1388 32),Z2005,Z2784⟩,⟨⟨Z900,Z4015,Z900,Z900⟩,(R Z1529 u96 96),Z2259,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z428,Z3375,Z428,Z428⟩,⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,(R u57 Z2499 57)⟩,⟨⟨Z579,Z3577,Z579,Z579⟩,(R u89 Z1263 89),Z1889,Z2697⟩,⟨⟨(R u71 Z730 71),Z3787,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1422 u96 96),(R u57 Z2078 57),Z2804⟩,⟨⟨Z935,Z4032,Z935,Z935⟩,Z1547,Z2289,Z3052⟩⟩,⟨⟨⟨Z466,Z3425,Z466,Z466⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,Z1784,Z2580⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,Z1312,Z1926,Z2730⟩,⟨⟨(R u1 Z808 1),Z3828,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1457,Z2156,Z2821⟩,⟨⟨(R Z977 u52 52),Z4049,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1584 u96 96),Z2329,(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3200 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z4055 u48 48) u112 112),Z982,Z982⟩,(R (R u32 Z1610 32) u64 64),Z2339⟩,⟨⟨Z474,Z3437,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4136,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1797 u67 67),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3654,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1344 u25 25) u59 59),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3837,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1468,(R (R Z2166 u105 105) u122 122),Z2832⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3292 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,Z1694,Z2382⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,Z1979,Z2767⟩,⟨⟨Z878,Z3875,Z878,Z878⟩,(R u32 Z1496 32),Z2214,Z2850⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3327,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4102,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2425⟩,⟨⟨Z562,Z3539,Z562,Z562⟩,(R (R Z1214 u72 72) u96 96),Z1854,Z2686⟩,⟨⟨(R u7 Z704 7),Z3757,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1393 32),Z2043,Z2790⟩,⟨⟨Z911,Z4021,Z911,Z911⟩,(R u32 Z1535 32),(R Z2270 u112 112),(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4119,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2511⟩,⟨⟨Z599,Z3593,Z599,Z599⟩,(R (R Z1293 u25 25) u58 58),(R Z1901 u69 69),Z2706⟩,⟨⟨(R u32 Z751 32),Z3803,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1428,Z2117,Z2809⟩,⟨⟨(R Z947 u67 67),Z4038,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1560,(R Z2301 u61 61),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3232 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z988,Z4059,Z988,Z988⟩,Z1640,(R Z2353 u48 48)⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨(R u7 Z1129 7),(R (R Z4140 u48 48) u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,Z2606⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1348 u25 25) u59 59),(R u70 Z1950 70),Z2754⟩,⟨⟨Z845,Z3854,Z845,Z845⟩,(R u32 Z1482 32),Z2170,Z2836⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 (R Z3312 u96 96) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4076,Z1019,Z1019⟩,Z1701,Z2396⟩,⟨⟨(R Z524 u67 67),Z3505,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u32 Z1172 32),Z4156,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1838,Z2674⟩,⟨⟨(R u70 Z677 70),Z3718,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1381 32),(R u71 Z1994 71),Z2776⟩,⟨⟨Z886,Z3880,Z886,Z886⟩,Z1512,(R Z2221 u123 123),Z2856⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3335,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1057,Z4107,Z1057,Z1057⟩,Z1736,(R Z2431 u112 112)⟩,⟨⟨Z569,Z3566,Z569,Z569⟩,(R u121 (R u89 Z1251 89) 121),(R Z1874 u5 5),Z2690⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,(R (R Z2062 u72 72) u112 112),Z2794⟩,⟨⟨(R Z921 u3 3),Z4025,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u32 Z1539 32),(R Z2275 u112 112),(R u128 Z2899 128)⟩⟩,⟨⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2551⟩,⟨⟨Z609,Z3614,Z609,Z609⟩,(R u89 Z1297 89),(R u6 Z1915 6),Z2719⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3816,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R Z1449 u25 25),Z2135,Z2813⟩,⟨⟨Z952,Z4042,Z952,Z952⟩,Z1575,Z2311,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3236 u59 59) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z994,Z4063,Z994,Z994⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,⟨(R u71 Z1142 71),(R (R Z4144 u48 48) u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1356,(R u7 Z1965 7),Z2758⟩,⟨⟨Z858,Z3861,Z858,Z858⟩,Z1486,Z2188,Z2840⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,(R (R Z4082 u48 48) u112 112),Z1031,Z1031⟩,Z1710,(R Z2404 u48 48)⟩,⟨⟨Z529,Z3512,Z529,Z529⟩,⟨(R u32 Z1181 32),Z4160,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1845,Z2678⟩,⟨⟨(R u7 Z688 7),Z3724,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,(R u71 Z2002 71),Z2781⟩,⟨⟨(R Z895 u66 66),Z3884,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1525,Z2253,Z2875⟩⟩,⟨⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1744 u66 66),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3572,Z576,Z576⟩,(R u121 (R u89 Z1258 89) 121),Z1883,Z2694⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R u57 Z2072 57),Z2801⟩,⟨⟨Z929,Z4029,Z929,Z929⟩,(R u32 Z1544 32),Z2281,Z2908⟩⟩,⟨⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u70 Z1102 70),Z4127,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,(R Z2566 u58 58)⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,(R u89 Z1303 89),(R u6 Z1923 6),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3825,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u25 25) u61 61),(R Z2142 u58 58),Z2818⟩,⟨⟨(R Z974 u52 52),Z4046,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1581 u96 96),(R Z2326 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u128 Z3247 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z4068,Z998,Z998⟩,(R u65 Z1673 65),(R Z2376 u112 112)⟩,⟨⟨Z506,Z3483,Z506,Z506⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,Z2627⟩,⟨⟨(R u70 Z661 70),Z3706,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1365,(R u7 Z1973 7),Z2762⟩,⟨⟨(R Z868 u2 2),Z3866,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1491,(R (R Z2195 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4086,Z1039,Z1039⟩,Z1721,Z2420⟩,⟨⟨Z555,Z3521,Z555,Z555⟩,⟨Z1196,Z4164,Z1196,Z1196⟩,Z1849,Z2682⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,Z2017,Z2785⟩,⟨⟨Z902,Z4016,Z902,Z902⟩,(R Z1530 u96 96),Z2263,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u6 Z1074 6),(R (R Z4115 u48 48) u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3578,Z580,Z580⟩,Z1269,Z1890,Z2698⟩,⟨⟨(R u71 Z732 71),Z3789,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1423 u96 96),(R u57 Z2080 57),Z2805⟩,⟨⟨Z937,Z4033,Z937,Z937⟩,Z1549,Z2291,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3427,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,Z2583⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,(R Z1321 u122 122),(R u70 Z1935 70),Z2736⟩,⟨⟨(R u1 Z811 1),Z3829,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u89 Z1459 89),Z2158,Z2823⟩,⟨⟨Z978,Z4051,Z978,Z978⟩,(R Z1585 u96 96),Z2334,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
