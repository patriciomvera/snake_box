import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2466245 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141303956054201) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 10201636888) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 12765570287405265141786)) (node (node (lf 385055) (lf 3293449) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 12482723857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 15369789635)) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 131407546245323)) (node (node (lf 981886983952621714) (lf 3342687) (lf 981886983952621714) (lf 981886983952621714)) (lf 170428463366166) (lf 51132995625029) (lf 132507192090799))) (node (node (node (lf 1089541) (lf 140754468831420) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 175926021685296) (lf 12839492372788570325020)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 16643981329) (lf 129205167038635) (lf 129205167038635)) (lf 963883583311200390) (lf 128108474425541)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 128657088397396) (lf 132503030849705) (lf 132503030849705)) (lf 1062963875027697860) (lf 68726792478821)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 52232641470535) (lf 1657386792662171696))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 10201653272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 136349643374616) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 7449665575)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 138553095848026) (lf 12550840499) (lf 12550840499)) (lf 13893198023) (lf 139104396091627)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 14564384981) (lf 132506789224625))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 122060287901856)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3424599) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 17047715964) (lf 103915996995749) (lf 103915996995749)) (lf 16174948559) (lf 9298240007368016167084)) (node (node (lf 10805813401) (lf 3375485) (lf 10805813401) (lf 10805813401)) (lf 95509714816837451367415836) (lf 16711885001) (lf 16712130775)))) (node (node (node (node (lf 548899) (lf 1153058410315055288) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 12080685108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 122060489179290)) (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 14227767313) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5839069255) (lf 1053967672365564066)) (node (node (lf 1677910035) (lf 3522871) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 131407411765419)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 1531274456545771588) (lf 140203773485231))) (node (node (node (lf 565253) (lf 141304358953199) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 16107217008) (lf 99517145063587) (lf 99517145063587)) (lf 175925887369248) (lf 1576312102422429726)) (node (node (lf 1319057) (lf 3277079) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 2080785) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 130307766132933)) (node (node (lf 1253401) (lf 3227973) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 17047388244) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6376005711) (lf 68726792478765)) (node (node (lf 2214846491) (lf 3342701) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 1540282755446358038) (lf 132507192107241))) (node (node (node (lf 79790579942186610048679940) (lf 17249067261) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 12080701492) (lf 3154452519) (lf 3154452519)) (lf 1613893) (lf 140202699579599)) (node (node (lf 12013723795) (lf 3293473) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238059478307651620) (lf 102265856147496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595131529) (lf 196819158614054)) (node (node (lf 119309428007061) (lf 3211601) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (lf 16040714439) (lf 130307900350669)) (node (node (lf 12819095707) (lf 3506547) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 14564384969) (lf 9445818464107209818288))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (node (lf 10920688686960707141640) (lf 16643981319) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125907840311491) (lf 140751985574048)) (node (node (lf 86321931657363) (lf 3457325) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 1117020815994978472)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 8855378520966094717072) (lf 9298240007367613317292)) (node (node (lf 2885984291) (lf 3473789) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 9150562459341049888920) (lf 3080313)))) (node (node (node (node (lf 1597573) (lf 68726792364093) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 13422862408) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044462) (lf 68725718605909)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 14630469649) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 55531981545509)) (node (node (lf 5838675991) (lf 3522875) (lf 5838675991) (lf 5838675991)) (node (lf 7583703087) (lf 128656283091016) (lf 7583703087) (lf 7583703087)) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 136351858458776) (lf 1531274456545656852) (lf 1144046262788145326))) (node (node (node (lf 1613957) (lf 141304358887615) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (lf 5570601027) (lf 17114587355)) (node (node (lf 1543675923) (lf 3490073) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 102264782405656) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477220814650114056) (lf 1062977070778040516)) (node (node (lf 18143619751945) (lf 3211591) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 7449731147) (lf 68727060930637)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 135804653084887) (lf 141303419363561))) (node (node (node (lf 6198790635083801870468) (lf 141304224751857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436131) (lf 13422878792) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 17248805081)) (node (node (lf 29138736029715) (lf 3309861) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 136355146301546) (lf 33538661834773) (lf 33538661834773)) (lf 62127843434573) (lf 139104396091621)) (node (node (lf 14966841503) (lf 3408249) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 119311441666201) (lf 811059))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 1333091880732491784) (lf 2080775) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125908377215173) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3260721) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3539291) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 5704933395) (lf 62129856929839)) (node (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 51133398278219) (lf 3080313)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 68725718556749)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 15704342545) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 1603336999258325028)) (node (node (lf 5838725143) (lf 3408193) (lf 5838725143) (lf 5838725143)) (node (lf 7583703081) (lf 17047289928) (lf 7583703081) (lf 7583703081)) (lf 15906480331) (lf 62129722712165)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (lf 94902964506261946789871642) (lf 118761551593620) (lf 62129856946225))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 1187847) (lf 125906229502117) (lf 125906229502117)) (lf 97322144410151951708749891) (lf 14967038111)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 119856968712216) (lf 3020251173) (lf 3020251173)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 1261025489527668744) (lf 3408201) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 417827) (lf 125358956118106) (lf 417827) (lf 417827)) (lf 14027448523) (lf 110016382146554406048989228)) (node (node (lf 6375596055) (lf 3408241) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 1108007568621101206) (lf 132507057856721))) (node (node (node (lf 368657) (lf 1157564759124410608) (lf 368657) (lf 368657)) (node (lf 92370185240710) (lf 14362402902) (lf 92370185240710) (lf 92370185240710)) (lf 55531042086981) (lf 17248805025)) (node (node (lf 46732801122323) (lf 3457321) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 136350717116456) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (node (lf 1387137825643986964) (lf 138554572243056) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 12396716465226540220432) (lf 139104396091565)) (node (node (lf 2214830105) (lf 3506553) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 14564368537) (lf 2023603))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 11274616849) (lf 101716705222821) (lf 101716705222821)) (lf 8412670170696942895236) (lf 811043)) (node (node (lf 117110136316053) (lf 3473717) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3211615) (lf 120409073901723) (lf 120409073901723)) (lf 4228177943) (lf 6107586627) (lf 7449960495)) (node (node (lf 11476967587) (lf 1187845) (lf 11476967587) (lf 11476967587)) (lf 1135011022027194524) (lf 50033349713947) (lf 136905775456441))))) (node (node (node (node (node (lf 286727) (lf 136904835801273) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 11274616837) (lf 15235080355) (lf 15235080355)) (lf 516143) (lf 122610245001371)) (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 12483436602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4899528771) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 130307900334283)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (lf 1396149972701069334) (lf 51132995624981) (lf 140203907735759))) (node (node (node (lf 73733) (lf 17181941948) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 15704342533) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175926021685280) (lf 1826911)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 16644186232) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 128108474425509)) (node (node (lf 711652314142883974) (lf 3457347) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 59930565189709)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (lf 105016045559987) (lf 47834326425623) (lf 13577312605488510795824))) (node (node (node (lf 1630343) (lf 1148553160883421374) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 138548666662936) (lf 4094009381) (lf 4094009381)) (lf 114912455598217) (lf 196819964149830)) (node (node (lf 88520954912905) (lf 3244363) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 17047437402) (lf 12148170915) (lf 12148170915)) (lf 14966972619) (lf 132507057873101)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 119311441764553) (lf 9445818464107210014928))) (node (node (node (lf 630829) (lf 3227907) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 15704580202) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 140752388292768)) (node (node (lf 83417800140907063963435012) (lf 3244331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 1117024664621449416)) (node (node (lf 50031738740763) (lf 3473751) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995733) (lf 14027432137) (lf 8855504637150434525356)) (node (node (lf 725166411895472272) (lf 3391869) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665325) (lf 14564270233) (lf 17114783959)))) (node (node (node (node (lf 9518817198302440767492) (lf 1121531562716496056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 14698496154)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 14228267092) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5302181955) (lf 1876069)) (node (node (lf 47830433718291) (lf 3359035) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 129207851638955)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 1531274456545771540) (lf 1144046262788374734))) (node (node (node (lf 1122437) (lf 141304358953183) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 16643981317) (lf 125905424130211) (lf 125905424130211)) (lf 1597507) (lf 1576312102153994270)) (node (node (lf 1450129) (lf 3375385) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 2080913) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 3293509) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961228892078224) (lf 119861129461846) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 2214846487) (lf 3162479) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 1540278906820018198) (lf 141303419363565))) (node (node (node (lf 79791760533807327459983364) (lf 141304358969585) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 12482723847) (lf 3154452519) (lf 3154452519)) (lf 46734143692867) (lf 140202699579551)) (node (node (lf 12013756563) (lf 3178789) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 109962437656616) (lf 11879686315) (lf 11879686315)) (lf 128107668971721) (lf 196819963920422)) (node (node (lf 101715631349897) (lf 3244369) (lf 101715631349897) (lf 101715631349897)) (node (lf 837768498751226002) (lf 138553766936676) (lf 837768498751226002) (lf 837768498751226002)) (lf 16040845519) (lf 130307900350637)) (node (node (lf 14966579355) (lf 3539315) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 16711885015) (lf 9445818464106941382832))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 1333091880732508196) (lf 16644104312) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125908377182403) (lf 1859683)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 5839167571) (lf 1957999)) (node (node (lf 3422855203) (lf 3506557) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 1794139) (lf 3080313)))) (node (node (node (node (lf 1204359) (lf 208915598770268) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 14227767301) (lf 55528357404707) (lf 55528357404707)) (lf 139650796044446) (lf 51133398294557)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 14630920282) (lf 58827831861283) (lf 58827831861283)) (lf 113812943986883) (lf 59930162274341)) (node (node (lf 2080563219) (lf 3277117) (lf 2080563219) (lf 2080563219)) (node (lf 3288703017) (lf 131954818023496) (lf 3288703017) (lf 3288703017)) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (lf 136351858360472) (lf 119311307415701) (lf 1144045712696787118))) (node (node (node (lf 1105927) (lf 141304358756543) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 2080773) (lf 99517413531813) (lf 99517413531813)) (lf 6644342851) (lf 14967070879)) (node (node (lf 1812111379) (lf 3522841) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477224663142154248) (lf 1062977070778040484)) (node (node (lf 1261025489527685140) (lf 3227975) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187619) (lf 136353804124246) (lf 3557187619) (lf 3557187619)) (lf 6375989319) (lf 68727060930605)) (node (node (lf 4228112411) (lf 3309935) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 122609976533143) (lf 132507192074449))) (node (node (node (lf 7379382255801213173892) (lf 17249050873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 319523) (lf 14227767303) (lf 319523) (lf 319523)) (lf 46734412161093) (lf 14967054497)) (node (node (lf 46730922074131) (lf 3375401) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 138554169589866) (lf 29140480991253) (lf 29140480991253)) (lf 62127843434569) (lf 132507057823949)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 136903762043033) (lf 679987))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 2080903) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 117110136283283) (lf 3375413) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 17047126068) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 3277149) (lf 120409073885339) (lf 120409073885339)) (lf 4228276263) (lf 6107619411) (lf 7584211023)) (node (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 51133398278171) (lf 141303956300009)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 68725718556701)) (node (node (lf 927837191354318982) (lf 3391763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 15704662122) (lf 129204361732267) (lf 129204361732267)) (lf 927851487757353094) (lf 13134568224772871192612)) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 117661971955796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 68727060930667)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 14295793812) (lf 62129856716849))) (node (node (node (lf 581639) (lf 1153061708850118878) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 1105937) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277955) (lf 17114587343)) (node (node (lf 3422740499) (lf 3277083) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 125354526933016) (lf 7315234859) (lf 7315234859)) (lf 110514274869385) (lf 7449894983)) (node (node (lf 88520954929301) (lf 3424585) (lf 88520954929301) (lf 88520954929301)) (node (lf 417811) (lf 128657491050586) (lf 417811) (lf 417811)) (lf 14027448519) (lf 110016824881924623630434348)) (node (node (lf 6375858207) (lf 3441009) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 1108004270018969750) (lf 141303419347153))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 95668787273862) (lf 14630838362) (lf 95668787273862) (lf 95668787273862)) (lf 97926090784102505085681668) (lf 17248755873)) (node (node (lf 29139004497941) (lf 3506473) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 136905372803273)) (node (node (lf 32437673631771) (lf 3539285) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 17047617648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448525) (lf 139104127590605)) (node (node (lf 10625473221738958618640) (lf 3539321) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8389107741) (lf 136903762026697) (lf 1859763))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 11275477032) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 117110136348821) (lf 3506485) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 120409073868947) (lf 3244383) (lf 120409073868947) (lf 120409073868947)) (lf 170428463464486) (lf 6107586579) (lf 13503521126143666798638)) (node (node (lf 12013838499) (lf 1089553) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 12765570287955625001034) (lf 136905775325369))))) (node (node (node (node (node (lf 286739) (lf 1153058410315186392) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 11275378728) (lf 12013887651) (lf 12013887651)) (lf 516127) (lf 14899962058)) (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 13422362641) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 15772442819)) (node (node (lf 7822230220957885309060) (lf 3473719) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 130307900137643)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 46734814781461) (lf 140203907735727))) (node (node (node (lf 172037) (lf 16980476092) (lf 172037) (lf 172037)) (node (lf 88255274414894044227608580) (lf 15704563818) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1441185969645944864) (lf 52232909938767)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 16912449553) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 130307497681093)) (node (node (lf 963857191877664902) (lf 3490115) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 797232803100295312) (lf 136353669906516) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465227) (lf 59930565189677)) (node (node (lf 846764701413228692) (lf 3178861) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559963) (lf 52232641372183) (lf 1657386792661942320))) (node (node (node (lf 1122313) (lf 141304359002361) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 11275395112) (lf 2751782947) (lf 2751782947)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3244321) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 17046896664) (lf 7315234853) (lf 7315234853)) (lf 128107668906181) (lf 196819964149798)) (node (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 128658162139236) (lf 12148170899) (lf 12148170899)) (lf 16040714443) (lf 132507057873069)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 136903762043093) (lf 9445818464107210014896))) (node (node (node (lf 9887797121271134814212) (lf 3260675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 16107044871) (lf 26940786663433) (lf 26940786663433)) (lf 125907571876035) (lf 140752388227232)) (node (node (lf 83418980732527781374738436) (lf 3260715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 1117024664621449384)) (node (node (lf 50031738707987) (lf 3490135) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 16174948557) (lf 9298240007368015970476)) (node (node (lf 1335331) (lf 3416479) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 16711884953) (lf 139654621749462)))) (node (node (node (node (lf 1204357) (lf 1153058409375531192) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 14362001425) (lf 1400875) (lf 1400875)) (lf 5839052867) (lf 59930162520133)) (node (node (lf 2080579607) (lf 3391803) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 4093911069) (lf 3506533) (lf 4093911069) (lf 4093911069)) (lf 101716906541208) (lf 1531270608053633044) (lf 1144046262788374702))) (node (node (node (lf 1220741) (lf 141304358953151) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 14967070935)) (node (node (lf 1712273) (lf 3408153) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 92369177608216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 13745439023113) (lf 3342661) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (lf 5302214727) (lf 62129722662989)) (node (node (lf 4228128799) (lf 3211631) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 1540282755446259734) (lf 132507192107217))) (node (node (node (lf 79791760605864921497911300) (lf 17249067257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 335911) (lf 12483354682) (lf 335911) (lf 335911)) (lf 55530236715075) (lf 9371950412022486253726)) (node (node (lf 801725406134829203) (lf 3195173) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 128107132035209) (lf 1612349146315407398)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 17047519332) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 14564384921) (lf 9445818463007429755056))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 1333088032240467976) (lf 16912449543) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 117111747322053) (lf 827491)) (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 1925227)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 6107603027) (lf 7584211051)) (node (node (lf 6644080675) (lf 3539325) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 52233044189259) (lf 3080313)))) (node (node (node (node (lf 1335431) (lf 208915598770236) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196232862) (lf 68725718605901)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 15301640209) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118210990497987) (lf 1603340847750594628)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695672361) (lf 136352864600136) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 14497259716) (lf 1974385))) (node (node (node (lf 73735) (lf 140204310388927) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 2080901) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 14967038159)) (node (node (lf 3422724115) (lf 3162395) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 1477224663142137864) (lf 1044961022799544484)) (node (node (lf 1261021641035644936) (lf 3293511) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3557187603) (lf 138552827412566) (lf 3557187603) (lf 3557187603)) (lf 7449731143) (lf 68726792429645)) (node (node (lf 6375596059) (lf 3342703) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 1108007568621101254) (lf 132507192074417))) (node (node (node (lf 7379454313395251101828) (lf 17249050865) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 385063) (lf 14228185172) (lf 385063) (lf 385063)) (lf 55530505183301) (lf 17248805073)) (node (node (lf 29139004465171) (lf 3408169) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 128654135607336) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136125476) (lf 17047568490) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 2214846493) (lf 3449251) (lf 2214846493) (lf 2214846493)) (lf 4094074909) (lf 14564368585) (lf 203416228479026))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 10200743953) (lf 128104984289447) (lf 128104984289447)) (lf 7822338331541218279556) (lf 876643)) (node (node (lf 99516339658901) (lf 3391797) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 3342685) (lf 102815008776339) (lf 102815008776339)) (lf 4228276247) (lf 5839151171) (lf 7584210991)) (node (node (lf 6644129827) (lf 1106053) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 51133398212635) (lf 141303956299961)))) (node (node (node (node (lf 1597603) (lf 141304224653501) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 12839352759550854397980)) (node (node (lf 1187857) (lf 3490067) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 16107044881) (lf 102815948431523) (lf 102815948431523)) (lf 963880284776317062) (lf 1603340847750348836)) (node (node (lf 118207768879251) (lf 3473729) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 119860995244116) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 62129722712141)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 118761551593620) (lf 62129722499121))) (node (node (node (lf 1122439) (lf 1153061708850118846) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 1187975) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624713411) (lf 17114587295)) (node (node (lf 3422773267) (lf 3522845) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 128653061865496) (lf 3288703013) (lf 3288703013)) (lf 128107132035271) (lf 7449894951)) (node (node (lf 101715094462613) (lf 3457353) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (lf 14966989007) (lf 110016824868412175078228012)) (node (node (lf 86441664369572614550798358) (lf 3457393) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 9076798002144061472918) (lf 141303419314385))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (node (lf 95668720124038) (lf 15301640199) (lf 95668720124038) (lf 95668720124038)) (lf 97926681079912863791333380) (lf 17248690337)) (node (node (lf 46731190542357) (lf 3522857) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 17047027752) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 50029859676187) (lf 3359063) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674136010772) (lf 138555109113976) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 132505178595533) (lf 139104127590573)) (node (node (lf 10805829789) (lf 3187075) (lf 10805829789) (lf 10805829789)) (lf 68723570810925) (lf 119311307448473) (lf 16510632114))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 12080021521) (lf 101716705222793) (lf 101716705222793)) (lf 8412670172896167501956) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 3522869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (lf 170428463464470) (lf 102157552558725185994768402) (lf 140203907735787)) (node (node (lf 15235063971) (lf 1187973) (lf 15235063971) (lf 15235063971)) (lf 516155) (lf 12765570287955625000986) (lf 141303956185305))))) (node (node (node (node (node (lf 548883) (lf 1153058410315186360) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 12080021509) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 14899962010)) (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 13422960712) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5302198343) (lf 15772442787)) (node (node (lf 1237015) (lf 3506487) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 17047175226) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 131407411962059)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 51132995510293) (lf 140203773485263))) (node (node (node (lf 303109) (lf 140754468831420) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 16107044869) (lf 95119098552483) (lf 95119098552483)) (lf 175926021586976) (lf 52232909938719)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 16912621692) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 125909316706469)) (node (node (lf 963857191810515078) (lf 3195205) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961229026328720) (lf 138552693194836) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436465223) (lf 68726792478797)) (node (node (lf 1302559) (lf 3309933) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 1540282755446358086) (lf 1657386792527724592))) (node (node (node (lf 40134926082057) (lf 141304359002353) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 12080021511) (lf 2751782947) (lf 2751782947)) (lf 1017924579749298371) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (lf 119310502109321) (lf 1612349146315407398)) (node (node (lf 119307817394325) (lf 3178833) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (lf 14966972615) (lf 139104127639781)) (node (node (lf 10671579287) (lf 3473779) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 119311441764505) (lf 8892402629997261095088))) (node (node (node (lf 1286289) (lf 3293443) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 16107233392) (lf 26940786647049) (lf 26940786647049)) (lf 117111747289283) (lf 1153043564894748832)) (node (node (lf 83418980840616371454885892) (lf 3309867) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 1080992018976014504)) (node (node (lf 10404224882845128286226) (lf 3539287) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 16174948553) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 3441021) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 136903761928345) (lf 2039929)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 105015844126878) (lf 51133398294605)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 14362484822) (lf 58827831877675) (lf 58827831877675)) (lf 5839118407) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3440955) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 125357748158536) (lf 3288719401) (lf 3288719401)) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (lf 136351858458792) (lf 12544200348022960848916) (lf 1080995317913600174))) (node (node (node (lf 1351813) (lf 141304358887647) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 14967070927)) (node (node (lf 1204243) (lf 3424537) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 98966247473176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 130307497435301)) (node (node (lf 18143619768329) (lf 3162439) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 128657222615126) (lf 434227) (lf 434227)) (lf 6375989323) (lf 62129722662957)) (node (node (lf 6375612447) (lf 3244399) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 12617996332616565440534) (lf 132507192107185))) (node (node (node (lf 110512261243017) (lf 17249067249) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436131) (lf 13422362631) (lf 3154436131) (lf 3154436131)) (lf 46734412128323) (lf 14967054545)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769540) (lf 136905372803301)) (node (node (lf 7969714099905612644488) (lf 3277139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 131957099724906) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 139104127639725)) (node (node (lf 14966579351) (lf 3375481) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 136903762043081) (lf 811091))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (node (lf 1333091880732508168) (lf 16912539772) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 99516339626131) (lf 3244337) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 5704933443) (lf 62129856929871)) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 52233044189211) (lf 3080313)))) (node (node (node (node (lf 1597575) (lf 208915598639164) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 139650795946142) (lf 68725718605853)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 15302008932) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393167559) (lf 1603340847750594596)) (node (node (lf 5838659603) (lf 3375425) (lf 5838659603) (lf 5838659603)) (node (lf 7583703085) (lf 138551887888456) (lf 7583703085) (lf 7583703085)) (lf 13758980293) (lf 1941613)) (node (node (lf 85837127663781805736280084) (lf 3457383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487963) (lf 14497259668) (lf 62129856946257))) (node (node (node (lf 188423) (lf 140204310257855) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 139271) (lf 125906229469349) (lf 125906229469349)) (lf 6644359235) (lf 17114587351)) (node (node (lf 5570207763) (lf 3195163) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 117657945423896) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 1062975421309026468)) (node (node (lf 1261025489527685128) (lf 3375433) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 483379) (lf 17047404630) (lf 483379) (lf 483379)) (lf 7449862223) (lf 68726792429613)) (node (node (lf 4228112407) (lf 3375473) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 999917878962077846) (lf 141303419347177))) (node (node (node (lf 237585) (lf 17249018097) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 14362001415) (lf 96218610196643) (lf 96218610196643)) (lf 55531042054213) (lf 14966988961)) (node (node (lf 46731190509587) (lf 3424553) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 131952670539816) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674136125460) (lf 136355548954736) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 12396576851988690042896) (lf 139104396091597)) (node (node (lf 2214846489) (lf 3473785) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 16711885013) (lf 2023651))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 10201735192) (lf 128105521160359) (lf 128105521160359)) (lf 8412634141899923931268) (lf 811075)) (node (node (lf 117108525703317) (lf 3424565) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3162463) (lf 120407194820755) (lf 120407194820755)) (lf 3422871575) (lf 5839151123) (lf 7449960527)) (node (node (lf 11208532131) (lf 139269) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 52232909905995) (lf 136905775456473)))) (node (node (node (node (lf 873787397950718084) (lf 17181941996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 12839492372788972978204)) (node (node (lf 139273) (lf 3522835) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 16107315312) (lf 129204227498147) (lf 129204227498147)) (lf 963883583378350214) (lf 130307766132963)) (node (node (lf 118208171548823) (lf 3522881) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 125358553464916) (lf 132503030849709) (lf 132503030849709)) (lf 15906480325) (lf 62129722712109)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 1761367) (lf 1657386792662171728))) (node (node (node (lf 1237127) (lf 1153061708849987774) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 10200743943) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15235326147) (lf 122610245099727)) (node (node (lf 82814444134824463330082835) (lf 3522847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 131951596797976) (lf 4094042157) (lf 4094042157)) (lf 128107668906183) (lf 6644359207)) (node (node (lf 101715631349911) (lf 3490121) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (lf 16040730831) (lf 132507057873125)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 1108007568553853078) (lf 141303419314353))) (node (node (node (lf 368645) (lf 3195139) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 97926681115943859833552900) (lf 140752388292816)) (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 132506789159081)) (node (node (lf 32437539397651) (lf 3408215) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447603) (lf 17047683192) (lf 103916265447603) (lf 103916265447603)) (lf 14027448521) (lf 9298240007368016167116)) (node (node (lf 10805829785) (lf 3219847) (lf 10805829785) (lf 10805829785)) (lf 68723570810909) (lf 136903762026649) (lf 17114800375))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 12080783412) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 15772459235)) (node (node (lf 7822122132367603810436) (lf 3359031) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 131407546245347)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 170427658059798) (lf 1744981) (lf 132507192090831)) (node (node (lf 11476983971) (lf 10200743941) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 12765561280206010400794) (lf 141303956185273))))))
set_option maxRecDepth 524288 in
private def p2466245 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac3b6883d108e2a7a6acca870e32352a6abc7930f91355644180649aa7188c3324d5187ae31da5b7cb6f13a5353e2b58d4d81be162a6a5c4570d29352622b8d47986a1a526a2c3fb0769350e6298694973721745cd4d418fd2273c43c895d1a7f12242d34d3d8e42204a69dc7e901be34de69b89d89a731f3454f49eb93d634de62b858a9a6b0f5c40b4d3381be0d5a698c4571a5f1a545b789889a5b1c6c695c8131a53317c4f14d2788ae1a5462885889a4b0a3c14985fd0bf605840b284e109ba2e4a4a0c9dd12810fd621e851708f50fce1fa807307e533362b28ccc9a4703240914d2197be13ea68fc5cb165934762f085cb1615346e01f80430b7e29624cec047027117de40c89e110f226744e086f70bee1f5268cc5c70b75345e3e68d1585fa1f0a689c257050d3446630858c9a1f26fc49e4d0d8e2e1ac2685c65902a93426238859c9a0f288c3908a1e9a0b0e244044d038712201a680c87912ba169a67fc77d17cd33f643788f5181933ee4f7898492c327544b04cf9976e169a67bc9ef12b933d618c827099e7301c4c24cf18d9e3392677c7d719db08dc36986b2895b04442564c3d87de0fb461e4ceb8cea338624486c2996b19fc3ee4c5b804e00941978c5a98d708dc369867f0e7e1aca44cc3c7073912b60838ce1145622642564c3d8eae01e2256ca17095a1f8c519497793ba25da256ca170052009401187ed13a2275c4ec886f10e621d44a9893d116204e40e98a330c6e31ac2e48a0f0b7e199423f854f0959226667081071456285c01480230fda275c439893d196a17243288a0f14661f8c61e486d810e21b444c4cb594561fb44e8886f12a6285c5198c6b8fc631ac65a8a1299c304446704ce9879a0e72673c7db0e1d33966688a1e99c71f4c2c64ce1942e041c61f8a3299bf0cbc1ac4cdd8876126a66dc17b077933663a9807891bb21dc46e48d793aa235a66bcccb102d33566298c0499a71c5c40a4cd18052009c6164ccf88e21ac2666c7530f9932be3ab8cae99972db447b4cc996da2552663c66d0d8533162448cc38cda1b22660ccb111a9318e41e8c63107d32fe182809a997b32dc48c4cbb90ea32e64ec87ec996f279447a4cb5982e286c659c62d0b7132c64f28986995f1d6403c4cad930622c2655c7e117f932a636d8804994f11c435a4ca588da1652651c8ff13de245a650c87113a522d64ee88b4993f274c4ea891a993b246c64dc87113a61faa64cc6e11891325e0e88416992b0efc4114c9386820eda45bc9df116d32463958c02991f0f9c1db4c8d805200946444c8b846e1b643594c898ad61632643c3c7102d236643988d8990b1f54641c8f313de2702640c4f70c1931fe316860698fb119c2ca4c7b8eba01e263cc7e318d531de3f7881718eb2744639c9e513c5305e0148025182d31c62e285ba98df2e2c4794c6d90de264a61fc5cb0fc230fa635c5c1187d31a6612826c98cf2e1c47f4c6598260d5247ec87711f9318e3258785013531864a98c5f90de31764e887ec98b71fbc4e889e511ea0d6262cc58d18af21d44ac4c5590a62022629c58d18a3262c4df8956989f2564626c98311f5312e4f2895298930e1c4054c478cda0d64622c69918872ef447c4c419092208261fc6370b7130f6258847f0b7d30ee3958a1e98731b0c61bcc07139d30d65ea87ee9867274c4ea89ba986319042df4c2f890e1b0a616c66d0d3130ae2eb8804921721e44854c29865a1f52613c027004a0d62612c8d910e6308e4eb87ee927f21d449f4c218bb6201260fc48f0b4e14dc3614933939a24ca60ec6750fa9306e24484b0983315cc312848f0b4d305e2b6858c982b170c2dd4c138fde2f4e5e988f49823215c4024c0f891e19d43bb86c291cb22ec4d888e4981b0cc41e6835498170cbc126835918131b244798c0793de2642602c4570d31300e336869698031f7c42685e510112ffe2b687d497fb17142dc4bfb85c60a525fcc6b50d66147c3aa807897ef1ad4359851f08e92fa62a48be897eb0aa438a4bf38cde1c6437c4bf192a6261c2c68699019e082c1b74bef8cde1c8437b4bed93c22fae4f7899c97d30c2404d4be78fbe212c41d4be58a320b4403c4be38a32182a5f0c26b132227bc4694bdf8a32207a5eec3a90c0d2f6e206840b01352f6634187dc97af1e0c423883a97ab261c5e9c9e513a12f4608c811716e92f3e1bd86c5179b24145e5c9bf132d2f26067858a978f082c35b4bc58fc61034325884297870edc0e88606978305ec3034bbf8d2a2ef6439898a977704441be4bb9849a0dea5dbcbaf12b92ed6323864501352ece43788f506ad2ec643789530b152ebe43c8950975b1adc35886d704752eae005821d17212ea61f58b80974f0fac1f48078974b1c3c38a82dd0a3201e25d1c30504112e864488b9f80ca21844424b9d8eda1b125cdc85b00152e6634284f90e252e5e06c8b9581c22e4e0058b9180ca216c4ee8882971f1fbc1bd8b8d939e2e2e4f788fe97072e0c4474b899706237a5c3c879170b273c3f44b8393ba251a5c0c74f0e9a01e25bfc4f716fb19143024b7b8e562de61eb881496ef124c279844696eb094c12a8b738016021c42f89df11212dc6448808696df204c5b6c87113cd2dae3ea87eb138227bc4e74b69887e10f43864b6781f216625b2c2370d692d8e0be800d00f1) (ReplayFast.packedGroup 6 0x2a0c1fe837b04c21082131cd77154635643638a7b0fde275c439893d139e21e447f8883043629fc4e1820b153619bc42e8a7701f217741b78a87065a0d046148a8307fa0df41bd85a304c63694258485d9aee2a8c6ac86c714f61fbc4ec88751162273c43c88ff110615fc10d8a7f041e270c1058a9b0cde28e44fc8d9506de0cb461485750aee04441bf800b1722098c42d813710ba062c4344dab88aa1a526cac6c714f635646bb8aa311061fbc4ec88751162033c0888b9097e315d45cd4b91826a011c2ea8a8692a7220c6bb8aa31ab2167c3638a7b043629fc1058d9514ee1fbc4e789d910f221d447f88b112a60da41b8832d019e04441bf82630269254e4418d591aee2a8c3638a7b13c6270c54d83bf1722254c55387211031254e105821b14fe167c6ca8a770fde276443a88b113ae21cc49e89cf10f223fc33783e715062fc42ea8a871b360db40678489008e12c4259850912a5366e1968d99822236061fe837c97230efc3638a7b043629fc6ac88831aee2a8c4f189c3130e2a6c3378b9107ce2a0c3f789d910ea22c45f88d811b61365605480a7011228f407c836d029a0d140934d81843629fc224850f0b36033c07c895314ed2fc62bb8d809723364454d4953841e086451c89f9013a17545438047089a04e400581d91721220e6bb8aa31ab21b1c53d821b14fe270c4c3895304162a6c337806713fa2a2c2b587231852220c6ca836d06d2115c06783bf150e162c2f18a7701fe02bc3f789d313b221c443a891b1162366a441ca9b12a6270c4f186c714f60864107821b14fe35644c38a8b0e4619bc2b58c29041628e44fc809d011a01ac03389fd1b562a9c0a48a771b3236cc1b78bf101fe114400d80af0186002c27e885b10ba220c03286130c162a4a6ccc7231b32162c2288d889b672a6c1058953130e278c3638a7b0432083c10d8a7f1aee2a8c6ac866f13862a2c2b58c290e4636ac55383e715061f5419f83bf029229dc3f789d910ea22c44e988711236366c6d8cd7b0d2a2a7c6d7c7171b5b215440f4d9b841e086451c89f9013a11442c3800b10b62174441806503b2366a6d5ca8b0e4615ac3378a3913f2027403389fd0e421a546a58451150e178c53b8d890b16186c032888310ba216c00580af01fe0dbc6d4c3bf1b1d360619f87d4829305246c0836e9ab32a3c2e68d589b4f21544134d599aee1b1c54783931ab13696224859a9b471c5c4124da1849a1b226acc987153619bc6ac8aa70e4217045458d4b0b922a1a6accd590b9a29da6cfc7ef1b3b2e341be4d598d8e29ec4c389531536170410d8a7f041e0864105866f15161c8c6cf8d9d153e17246ac4d9f947a27f40678d8906da10ac1a18345003d1c8e337872308b21a526cec0ad015221542e48a8708ae16342b686650c5a2a4a6cdc42904ce04e26ccc66f0d2a16442c487231b3535de4c38a9b0cde35dc6cc4d9b8ade36226ccc6950e2e1c8438c8aa71b2f360c54f4d958cde15ac614858d019e0db269cc0ad01561c5c38c8d389b2712242d54d91954e363e39088149aef35dc6c6c5e1150d362e2ed8a8b0ad602b405388031256134a6c4ca3913f2027406980dd1725361e126837e9b0b1f7c3ee4d8390a2207a6c0c3e7150635fe19b87d49afb173c2e28a8708ae2a2a6bdc66f0e321a526b2c5ab094e04d25d0c1d901b604ca42fc9df10bd24c65d08086925711fc2d548f5822216aa450c2c3057a10a2434c8a101cd2186088837e8d8f2a6c33786c7153e1c643b6825f130e082c51c89f90156029c04e869512622a8c3f489cf13a6276443c887110ea26444dd88b10d8a1b0c3cf87a10486079c2168509094a149c15e828111ea29fc10f8385119623344688a7710ba21844348d6510b621f4495800b009a116c0698134926311244988d79950e35de22b8d618bae2a2a498c0ad0156029c046808b147a173c37082851ac2134a47ac95311ea28e44fc809d0fd2273c4e9887910e223fc4c889bb0d8a1b0c3cf87a1085a142425285271262218442f8885124e002c032845b066a035c2b88357032a162a498c2e5147202744488931010e12446bac405023235ce197837c8d8f35a43634d718dfa1be428384e29ad71c845bc4d69909e2aaa363ca9b0d8e1c5c3908d67903e2a9a6b1c56b151d356e06d83569913037c64446c7930e2a6c33786c70d292e1e5c389908d8f2a6c337820b0892358c543845715161b1c55180ab014e1fbc4e788791322356c14082431ace1b226adca9b0cde082c2248d63150e115c54586c715461fbc4e788791322257447f844d0d1602b4055806b00d235a43b587790eee1f2455587671ab61b242448a8f0b8e1f8c53b883d07f635aa6b7c3c1084535ae51c89f9013a0dec1c081eb067604345b94d5b8eee35ac3608aab0eee1dac51c89f9013a356c42087e30c462a3c5e885ac9ad7022c04483fb081e35ac53f8d6d87ce208a6b5ca3913f202741a6832f07220df42e38bd1151d35a63618d67891217045474d65947227e404e8109021a2dd2363c0ad0156029c2e285df0dba2a3c53b87cb050a0a2c244876b04860e1c3638a7f132e0cbc0888873120a0dfa6b1c0ad0156029c046808b147a1b7c3e5828509a61dac121847f0d8e264443c89cf0fde2a8c2e78d6184ba00742504d5f850a1dac12186c49abb0cc41e083549ab7)) (q (ReplayFast.packedGroup 6 0x3a865e6837a9d3f082c6014e9d908a3a4a74dc7df1096201274cc71710253a5e18c87a69bbb02b4053847f1bb93a563368e2a9d271f7c41d4997932e26fc4b188f49d231fcc3ee4e8f8e56115c746c813199216224aac9d512a926264ea8988915f27544574c0b8436302a745c42319460df2744c70b0c1924ee4ea893a9d0f0dbc53f4c6798ce0e02484c92112113a1633f86b09d071c2c1de4e818112019c73fc0cb02f939de73b87dc9cfb0f5c1ab4e7b8cda1cac6a54e7993261cac70c4e778fc62aaa73ac3fb084d39ce361876d153539c65e589629cdf126c00d801d088639b61a587dc9cd72a8c734c84d1555399e6b48a9e9ccb29ec126804704d9398e6948c869cc332ec2d34e5b815a02a472d8aaa9cbf0c643d249bd937e26f272ec4a904e1396e42486669cb31f8c2da4e57868a1f7272ac6d1199d394e42a86669ca31d4405680ab10a21b3c3e64c4d8fe2275c4df8997175d25664ac8c4d06ad393e22485889c031f8c41d48918d62380435b4885810e22444ef8317110a0192726c45718c331842c44e4b90761dac724c489198d369638c8da49c8f378c1be4e4586f21b2a721c6c90fa20dea720c37d17a20dea449c893010d38fe24488f4987330e43f44e3d9b7a29da71dc4891c73169c4b189bf132e1b0a71bc76b0f9138d61a087dc9c671c6c4094d57803605ec6ab4e318e321a5a717cbed0df138b61b5836f046e0e4a715c72b0d2938a63f185b89c4f204c3958a969c4b15cc6de4e23879a205a437c86f13c634d2710cddb06d5387e54d877d0f9138763be8e1b8cea2a6a70cc86f13c6204a5b7c7eb0e562dba70bc66d1b41385640b821b1c2727b447e8354936f27bc4db4e11930e300a707c76d0cea1b0a5fac68717e9383619783549c170efc38b88209b8311fc6e04e09819e37f247fc8ff13220dec3628e0787f61dac41e4e0581e60dba701c39306d9380611b86ea9bff0e3c07c83929bfb11242cc4dfb8436300a67dccfb11fd37e631b8aaa9bef174c6824df58f221c326f9c7170d2937c62c48c0712a137be2e7880a9bdb19b45d74deb938226126f4c24d0faa1b14636cc6d1385240e4ea8902932b27544ca4de784360d546218c049a6f34dc3f74de587820e726f1c9651306241a6f0cd7f06f6270c4f2890093830cbc43cc87913821f52344c01900361a226efc95f13ca270a4a9c0ad014e023451e806b13fa254a6eec4d109122a1a6edc3bf102d33e667c8db49bb3086c6164dd7849a375618c826e9b9315ac6e44dd399ee273a4aec95d139d37466308db49b9f033c06f836b14fd37362b58dbc9b970cbc1ab4dc98b5232ee65d896492bb044443c895d0b5136fe6df83569b8f022c0448db987ce103a6d4c0ad01561df43a087c898530c643d048719b721b1c0a48a9b0cde02b405485e50bc2175c53b8a871516037c2b58c0514fe26144c4887910e225744e089e7185236f431186651002214c1b58da9154d371631886649b8715ac2c44db98bc236e26e0c76b0d8536fe67b88f29b732a1c54d81491b7235826dec1110b5136ee3b5883a9b7319bc6dc46c7953605243638a770bb22a2c067866f0b9a178c5478a871b7315ac22b8cd49b2330d46024883877e2092363c0cf0292220c6c886c7154536de1c388069b6b15ac2c546c7953619bc0a486c69b671dac6704db18ad62daa363c5cb0d8e2a3a6d2c66f0d2d220e54d87210e322a9c54f88551105355e27e860c9107220c38b8a9b0e422a9c38c8a9f1b3602b4055808d0116355a6cdc8471041220e54d88830e2e1c8438c8aa7153e365c5554c318fc630c26cbc847103d3656609835c9107220c55181491b2121ce439898b0d2d364654d866f18a730d434b491f9a96115c62948838252019c4fe8883151e1f842e2810501fe0d8c00c801b0d1635e2441c3bf1536220c48f87170e32365a6c5c019003635e634487dc923f033c0a48a9b0cde1b1a43bc877123d34e64c28696975f0934362495388f61284269488382922a6c3378aa70e42363c4f3887113121a5a363c5e10bae2a1c545856b08ae314c34d4149953619bc105814910de22b448089930d8e2a8c4a9888314f6086c53f8d3906820db406785cb151e17945d78a769ab3332440c4d398cde082c4418a7b043629fc5418d39019e172c5478d5914ee177c2f38a8b150e15ac22b858d12a235de43c89c11afd356653d8a831a72033c2e58a8f175f04445d74d39841602a4053836d065a0ff41be8107029a29dc6cd89d38b962a3a4a9c6c71546052443789011536254c53f838714f6274c5418c5f87fa2e4619b8bb893a71b1c5518a9b029221bc480895314fe0e2453b838714f6200c400895f115a082c1a089d3151e04445d780cf06de2e442248d8b1af12ebe09a80471b192e4654d8d390cde0efc1f38aa70d2a2db643a8d8e93a71b1c2e58aa292a71fec4018801041619bc05580a7043629ec1c5828514ee090c197837f06f604441fd8a8f155617146be8a8b107e037c3208a930ada2ffc2c68baf138124f608888b1866e0df2441c0ab014e0a0414582430dba2e7454f487596da2622363cc5f0291098e24486c882932a6c4e189e30d8e29ec6bb8aa312a6098c0a4839290d315cc69f485d8ed61b120a4c3bf0fde274c438891b139e21e447f821b14fe19bc6c8835f077e082c0a483e70fa6) (ReplayFast.packedGroup 6 0x8f211fc02f047d08ee017823a9de700b47794eb18a2e3ac21fac03107e93cd636b880a9e6708a411982ac90b719b433b86790016088442d89dd11953cc63e88339043e1a5a797c2cb064d3cb633f87490d653cae03b83f8983b13dc30249c393ca270c60e4f29809e135a4d1c9bf1345278e4f187ec9e4f188c3304f25809e055a791c7050c1523de4ea88f6933f27944cf4f218fbe20f278fc46f0d71278e4f189d09e3b072c1db4f1b8ae62c6a78cc7430e8a01e2447c88f010d3c5e16882ac9e2b0444789c4891d992f5e3f18bd69e2312cc25a842d08bd3c3e1ef88169e1b0bd4179837a9e17064c1ab488b80ca25fc4454f098ae6169a783c71b10293c163e2851d0f953c0e22484aa9e031f7c4034eff877e3b2a764cec90f3d3bf63368b1e90bf217c0054ce799ce0ed2494c9cd12513bee17382e506f53be606783569def2524493c9df124d3bd637085e710193bce061819b02053bc6027814c9ddf08040ff83b49ddb0ab41da4eeb809e179c0aa4ee982222ad24f1c9e513c62052773c76b10853b9612986790d892e0e5c180869dc70aa41da4ee186820ed26f7c7e11bdd3b7e3f0880a9dbb12542da4edb8c82210a76ac7e11da93b3676686c29db31b5c4034ed7877e20524dbc72b1d9526464db89909dab1b846f74ed389ea111a768c67516413b3e2b98b1c9d9b1f3c2d54ecb8f423b2640a8c7313713b1e23786b099b30ef41da819d17491d863aa8cd88ebf1d7c03b8760925f27744974ec580ea01cc3b14ec39046391e303860505ba06745ef807897fb391c47a4413839a07445fe4411882602542084ebd89121fa46e985ac9d6b0c0c1564ea18a4e169a6e3c07500ee0fc26dcc7eb186e1b226cdc36d06d2068c07f4d27878e2bfa5fbcbf718c700c435a47af8cda349a3d4c84b0f5e1ea404780911492318c6dc8822997f0cdc636c3fd06f5318e42587e117af18dc41f49878dba36da3d4c7e117ae261c4258c6310961ea43c28e64985727942b68bff93861f523d4c9870fc22f5c3d4809a97b719d45e74b6384561aca3d4c84b0fc2192c41d876b039a2ff467f898717ae2f6c1fd8cbf195230ac2df847f19ba126c22187dd065a1ea46cd836106be2d8c40386dd1d4219b468d8ad1159a1b0c6368bfe8f531dac38b87510f52201c1c38ea10cda346c6e34ea1968a2b4c33a8d1b849a3a843614cbf8fc22f5c4c3884b0b3e190441f883b1a361e1404d88ff8392181a3d7c7e117ae212c65489870b3e0d343d78641107e20ec68d8bdb0f0a3af404d47af90961f8447f87af14be1b3c5da47af8fc22f5c4c3884b18c61f845eb898717b61eba638c041197d23fe3f08bd7109632a44c3866d1d6a171440288230f5e1b741df8ebf065e31c447f4eb590963ad4760c717103d3ad63f08bd7109632a44c387af1d6a3afe3c2840b10793ad61978eb511fd2f5e3248bd69d7b07346154eb58cda3ad275cc3210f0a1f2a75aca5114b6262c52a47af909632a43d788229d5300b4018859899531f842e78ca898e31f8401f804314a231c45224c838436115c6284b638d9e1ae23d7c7e11096261c754832f0b3e365c16e87510eae1ea440285d30f5e190441f8607039206745b14bb58b9620123d7c7e7101e2ed43be83bf0f5e2ce455d8b4501be19d45ff8c8306ad3aa64258e658c6e3802638cde718e229526e3c66d15962b444c58acc977f17142cb498b88ae2efc5ff498790961f8403380691ca236a46cb8823152e0efc7548a83130e20f41f88dc71045261e38b8a9b0cde212c3f087a9100e20142e985cf1afa052453b8a870d36261c4c589e5137e235447c8ea514fe0e1c7324ea99096208c1df8d970e2e394454b8da9153619bc3f083e714fe3aa43d488050b8a174c6be8149151629dc34d80df065e263c47e83569d53394454b80ad0156212c3e586dd14f639b61978dde91ff026c5ed864b107d1ebe4238d970f5220143d787170cda0efc68e84571bce1a544c2898b13de26fc47c835706aa037c1058a4114022ab40298285048623fa6efc21b1d6a37ea5dacbb51cde3aa46ef8d971d5a1d5c3c287830b2e166c0188caf07d639b42e28eb91d7729ac04d4e6d80620d3459985db08ee006c00e843f1cd93ae604785c30c96337441f8eb3839a16fa737c7df0fc62cca6efc34d0f0a1e0c58d8b2514aa28543f1809b1b2e192c3d48caf107e20141f581cd0b9e30ae73785be976b1df4615866d0f0a1e0c3b58ddf1642295450a8a8914a6284c04d8d97034e1c5c657818307d6067457b8331176a2c742b98eb2976b2ed43034ddf8cda377a757c19d0c15377e6cb8ead1d5e166a6bfcd7f1bbe36f275bc4890faa31b43614eb38faa271c4e189bf13ca268c4af86f70df2306426e828f1d713abe3b5877d0f06365c7578ead0e2e11240188caf07d63acc75b85969d730a44498488f93ba223a75bc4491d6e2efe5df89c69d6f3ae42ed8eb716053ae657a8eb786621f5275acc4306a93abe75687570e2e15cc2cd8449006232bc7588597033a182c7578eb3891233ca758c43d09f93abe59f85db161933ce3618cf30d293ab601681a3195d30ae7548b49163e1f7c6cb87a918553aae3ea8ddf0b4d30f65108c3d15d13aa6423884b16b93a9e01680310b3526ae4ee89aa9c2327947084ea586620d52628c58918a21a62751ce710b4d))) (q (q (ReplayFast.packedGroup 6 0x182c0618f589d5f0b7475385970b36176c28f847700f210f47574fe788ae2b827f2c6771fc719e45b94fe18cea21e27efc4490b190f2619883c89fbb0d642c2c7cf0b0a1a62637cc6f14813f6e2b7857117353f662bd88629faf17147eac7e110093f4e10d8fce9fa31db46144fcf996232dc34c8e0906b13f3633d8fcb8af2248a7e4c24b048e2dca7e3c20b0d653f1635a86b105b608ea7e1c7510f850f261e48fc1842e0d527dfc57b0af2058c5b94d019a02273a692c90f12da34941cd4fbd8e8e207a7ddc6751c753ee618c84209f6f19d45a24fb58cde248a164c21907860c4c14782c89f670cdc44e4fb182ca2e4a7d7c8a5110d3eb62898d549f570cbc4914a939526005c009801512c93ea618c89ee9f4f1174005892c9f4b19b443c4f9b866219b47cd4fa38fbe20fa7c6cf8d02cd0b2639282c89f431c944ef4f9f8a622dc27cec3311f371f5447e8a409f33257c69f4f9788b216226f6c7ed13ae2f2c6f64f9589ca3e4e43189429f231fa44e88f8f8cda248a7c6c8b716e13e2e2b985a894830f045204f89866e0dea7c3c29b0e213e16324864b002d3e0e29e854709ad3e061fe83c708413dfe1548cd89efb2bfc7bdc3fd07393de64e3896f137e3dde3f68c751b1d3dd608885ac9ee7072c0bf4f71808e09c27b7c76100f211cc35b4f6d86060c1c1044f6b85523c643874f699e321c327b3c0990a861c544fa82aa9ecb010c01f85ba9ec7073c0924f618a8e12827abcf571ebf2d543908b4c9ebb2d545ad8f5b8eda1bda7acc1cb02f93d5e5aa8f4f16993d563638a969ea719b439086949ea326fc4b78f4f8cde1a5279fcf3f169e1c845a34c63805e318a70bcb4d1c2e2b727a6c0950f213d2e3438f4986861f727a3c6850fb93d1623184d09e87073c0934f4186861f740fe836880ab029c02a4f3f8e361cac5a24f3d82fa182a79dca2d154601e2798c00d001e0d2a797c1111571328e00e820509f61c525ffc2cb0e1d29ce21e846714a9293600c8345149929be1e6872b14a229ae665881494cf01d40be4a63805e00b41b84a5f8cda296e1268a5992461b242d1837e94ab1c344fa876893e307e44f84a5184363032526c0f314930db41b582d9047929166aa81ab111d29061988a3d84360d5251dc3fd084128c627c8446943b1b5440549f58e1a0b4438a49f1859a08ea4f7c33707fa09341bd89e5994610824efc219180527761978f30803f28a400f49cd943227324e5ca151395272651889c8938f28b44e349c5946a27124dfca25137d26c650889b0930728244c1497f940225fa4b7ca2112dd25ae502896a92d328344b44965943a259204dc9fd0135253e4fe894e926b27ec49a403d805600f2019c9f300652456010891493ab0bdc797405580560152028c02b00a1014e01580528097027c0254049813e0122026c09f0099012e01a804a809300d4024404d806a013204dc9f50135005e00b809a802b005404d40138026026a00fca67003d273652c801e9397295400f49c994de007a4e3ca6b003d2716539801e937f298c00f49b194a2007a4c1ca49003d25fe520801e92df297c00f496b948a007a4b4ca4d003d259652d801e929f28f400f49359476007a048c091003d023e047801e8087010c00f40418082007a01ec03d003d00ce019801e922b27c400f40938126007a01fc03f003d019648a806480172454005408792fe021a433c97f10cd24964bf8934919325fc464488192fe2202444c9b1111121ae4d8886a90cb26c443248f1936223c2431c9cd10c5233e4e688ce914b2734452487f939a21fa470c9df11c123364ef88cc9147277c45148df93ba237a44ec9d51139248e4f28bfe817f279405f492193ca25aa486c9e5121924464f78968837b24840de41979242065a44ac921112923a649089109167248445948979306225a446c983111922fe4c1896e917b260c4b24439937e10e2164c9bf05911f564e587d4913f27243ea489d938a1f5244dc9c70fa915f64a7857c8873248c21c4897924a10e2164c8e9059106f645f81bc832f22f40cb40bf913602fa44ac89f017d223644e80be810f225c0434889912a021a032c88d00c9221e443806490d72224032400b90d6002a433c86700152196432800a90c7218c0054f398cde262a679c66d19e52f4601b8bd096eb00e45ba4d8b8196362a42dc02710b536e63368db8987b1d4461e4f378eda33aa77ac38b1de93bae1c58eea991f0d04647411b806e046a18dc0a30635076e05081da81cb009407240e7804a039a111c0270445087e013821e844b009c1124221804e0882248c03b09211176014845c88b700a422d445f8052117a2abc0a50aad012e011804a8093008c0244559814a1562026c0230099038e01280e288271f842094f2f81563cba66ec04319b936a64238da89a4700fc69144a18086128224ec0430939127e021849e8937010c24d4479806211e202ac03d00a915a6056856881fb00b407e4101805a040207fc02d01fd040e0168102864b02ac192432981560ca2195c0ab0655078e05481e280a300f40284053807a014a5fdc2b717f52fa60218be8824700fc0914125807e049212dc04104b5049e01f812688eb00c423a4105805a0412193c0ab064d0966020825884bb010412e447b806211ea23bc03108ed11f6018847c848300bc120423d805e) (ReplayFast.packedGroup 6 0xcbc6228354a2cf0f5c43e887f173e23bc0ec831b08514356336868b065e2aa45388add049a086c6168985131e301c5c588dd1c2e1b141bf826d0912123c7868119022243528b1c32f069a1fe43fa87d90fae458c5b0916f07162b74126916707ae0d5447c88f311b22f2c5c5837b07f60ff45839179169a19b46ef87170e5609ac3628b5b061a1dac3e251798d6a3f1411789f1076a0ef48bbc19d07f1458e3fc87f50fae458c56e916722ee2c1c8bc8822a2fb0444562517b93261b128bcc24d065e0efc1aa88f3171631b28bbc7f5103e458c56e832f155628d438b9177077e0fac6ef8c7b169945de3fa8822a2c71f8459b87f90fea1fec1c59162a2e3439c6fd51678416086c8b85163865e2b14088916322ee22b4480837d0b2a2ca48b3813308360d5a8bbcac522c632dc8bacc9506ad45ce1be8bb3976624028b8c6b5169945be3fd8ac522c61f8459b81110ff22d848b491670b2a2ca28b6c3fd160d45ae3ec83b7077a0b3c1fc5169865e39f28b3c56b11e623ec67b8cad0b5604d423f8489008a135458c5165876e0b3c1de5161865e19b43fd915d15ba0e2c56283d722c21a54224916306ae23dc4f38b7aa2c7033c06f8599165145864c788fd06ae457e06780df0b2e2ca28aec32f22b70f5c6ef5159878e3ea28abc79f22ab30cc3f55153837e1982175c2eb03de0a528a8cc9307760c0478b514f846e1aca8a6c66b222a1a528a5c3db03b210a28a4c37d224e451e202888ea197205440983db07b2142c8655145931223dc34b91438fa20d528a0c81f10460b7489e80790a3a44fe32f8669038a078a89ec1a30b2d44ee8738694a27308dc3a5874906d20db40d18078975708545d5513787ba1cdc40a51358ce60ccc49151338b821652898c9910f4144be1e68611225b0d5c627858aa257071c091512983762dc2893c37d05e20dfa892c575090216aa068c0d1066a0d5a891c6d9009e1352890cb55173b19d45ce511f8d561ab4290511d802a005c01f511b8bc6175455a51198aea217a88bc5bb0a8e337288ac4490b2940de052809f206d444e3a8881ea223270c62e510f8ada17f2886c0cf207d442e42a8822a21315d44915107a2060e6a882c0df207d2f4e5e98356a20707a415c8296a1cb43944f4510183da088287fc189208543f61778b70a1f722cc4b350f98a4e1b2a87bc72b0f3d43d64f089110bf534063f5856b1a0143ce47489eca1e319dc44e50ef98ae227a876c31108413e962b68fa4a1d70b741f84da584363692874c54f0ccd439e5de889aa1cb26f43cf508f814a423a871c0a9015a199263dc75b18f5438622b8d7aa01b403410d8a94a1bf067c33450dd88a612aa86dc02d0062167450a50d9815202b433450d7807600dc2d550d5911e434e43d804aa1a315b44e150cf8abe199a866c62d0cc5432e2ab80651299432630085fb02ca05843078b92a18f183c2c450c594822ce2861c0df0b1943062ea9034a17f1b0c3e785a6a17b0f3c85dc733102942e617482f304dd42de1628814848f19e412386c4a0eb41d438750b5887a42ce28b8476a163181c857d0670b3542b62ed8d08a157122425550a98ad634fa846d08d09553f861988fe0a14f15b42c450a589024242851c47121394286067859aa13f3cdc58c509d8b86165284dc5c70b2d40e60fa9038a133179c50e509798e6240284ac6b30d6e1b5423a4ccb9996388a849cccb06ad42462ba85a6862b0c5439987a0a11f028c3d2508d99ee24da845c7371aa942262b98922a10f174c76f50858ad6169a841c3c11f7142067ac860aa0ff176c81a507d977e41ee8338606a0d341a430250798e7e1ac283bc9f10e2541d64f886b2a0e7237c14b507196a219bc5a4506f8aaa1c743cf506d8d0e1f72835c047096141a60e5860aa0cf066c06180fca0cb093413743cb86620f2a831c74710490f2e1e58f0aa0c311042a0849aa0bf1fac4e78b8b172141763a386b69ab70cc41e58d5aa0b701242595059851a1c3a82bc3cf102a0aec1cd50558da21aca5c7c24d171d414e22984b4a0a329fc0098017002a260a827c2190e6e300a826c86b11760df4825c1b1017205a2824c4890965411e17882e704dd41160db81ad026d410e30e886b12e541060c9903f98260d5a81ec01512d540ee00a89c6a0731bd414b44ad804a008c2568134a06f12d4542503588e21652819cea5079240c61068b92a05f15dc05c85a8a05b11ac2ca502b9df2165a2bec005001215f2814c57101b2162a813cbcb113540963368de6a04714d42d3501d911e40745b850218cde2baa80fc0dd027140766aa844f10bd406e339867110bd40662b7857110bd405e33f86b2a02b038406c8d55110e2e6c43f8247009609b27ffc5e71ffd404e2b58b36a02325646da4d3990f234e2807c47f198d403604f80a304e1402e0ac8606a0130ba4179826aa00f10cc49150058ae2036469b444f8ade113c2c4500386620f046ef500188ae1a72472c16911ca0a5a7ffc6d510093ff6343829f0e1d3fee2b585a89ff315ac44e4ff786620f2c7fac0e106ad3fce00b801300813fc6023826e9fdf19fc3a586b69fdb011c25a4feb8436304c7524ec384361a72723c8231c8e207a757c823103e0b747538ec31d5e1d1c3ad8079033a068c305859b1fd3150c7584eaf9046207c16e8ea71d863abc0d1807917be)) (q (ReplayFast.packedGroup 6 0xf5c4c14cd3801e003400891b31306471c50a8d1b13921f64196802d005617941eb91c9100a473400f8cd303a6053c7a18127039a470a8e6c6cf236a2882669d1cd001e003400891b31306346c4e483d7071625ac8e3832d0fb601c401783190852246c48c88f718e60d5410d8cd2a39b17948e5c00d005a00ac0ab91b982a6077c09351b39a3646e48d98a00a373471c50a91b92393213451a4a3b863228ea8e3c5d71d5146e61968a1902220d0450691b907fa0df44848011001e00341c3896b0fb215ac3ea91c9100a19b451086d5238d4726008800f001a25ac50c85e1238f107450851b9801a003c0088d1b139228643ec832d0fb601c40178a6310120efc2eb85e1142a28442b591c713c246e4669ca2119a642528dcc56b2371471e08887d9065a2e2c67b837d1b7a0fec31191c3907e28d28dcc66d0912466e44f88bd11e9346e50c87d90022003c00688531a3620242f2897f104646e45048341233628d28dcc3bf1d4e2854196800f001a0d346df834b0c4646e268dc85310460efc40f87171d4e285450c832d0022003c006835f1306470c3118d1b144236fc500838b1bbe25aa6dfc56b01be36fc6de51c584360c648a2891b0841470e429882306be2864007800d069646e68dc8a349a3728542b587d9065a1f6c0188011001e01c4006802f212a1ad436a86d70d9e1d1c508896b003e289424486750eda38e43118a35107e0fec68d51c18e8e42528dfc24d12d546f63368e38a377026420751b98fb2211441f8e9d06120fec3b5832d0fb601bc0188011001e01c4006802f081a0e8c04d88210f061e1c51287630cea1ad436a86d7142225ac2448d1aa36f1cac00f4c4f989e16228dac011001e003436e86db12d6409450851b380de01b41a0838907ee298a8d8d029043a085407091af88b246b62288b92a3570044007800d190e25a41a08d35130546a638b872b0d6e28828d3c87913c146962a1860aa34728241a08968a3431714754519f8c6e27328cdca0d07fa1f644228809065a466a8cec49b0b7d466e2e585d70bc2286450a8a110ad604448ccc37d120e22f471f519783c6194c0e1883ea32b1cdc1ec881aa32717042cb51918e961d2403c518f849a19dc1bf811710c546361c4918b81f20daa8c4c07500e61d9a8bbc3bf06dd458e2d58e710d91107612681110912011c47a896312ce2364459890904de04dc20e8380a1ab12342478b7293df0fb41f7807881d31f8459b87f5065e458c22480e913de2b141c58add049a45dc594856b21aa2d347de8b550cea207c3a88b5b204e44828bbcadd049a11241978aab146a457c5a1857321aa2d347de847116aa2c6433a8489124641ee4c986c893df03a48b187e1166e1fd40888449065e27bc83d8b290ad6037c8b3858d12a2256c5c588b306fa106c099507b969a19b45558a3522be2d0c2b9916f20f62c1a8b7c3fd22f20df28afceaf20f7208c5d3c81f07d20fac28f807893df0444224832f155628d44f78b291f7a11c42398b55163219d424490750ae62d0c7578ba7104541d62d58ba19246257a4f7c32f192a459a074d1630fc22cdc3fc87fb0fae2d845d08b4d01d21c5c35989ef158a1124197834d155628d41c683d7045608d48b38b2908e611ac03c89c51e5b03c42cb49ef8fae2e845a687f901d21c5c359820b16c20cbc1a687d907162b744f8824d07ae0d544798b8b06f60fec1fe8b07077a0ed4134c2d922ed03a65d08b4d16c20cbc3f08b370ff21fec3ec87d715562aa45388a35146609a45ad907511aa240448c8993137241ec1c58add049a0f5c18c837f06f644844f7826b0f4209bc2148107022e04641fd8403160e082c106876b0ee601140e98cd90d663cb47bf8b71029e0b4442f8079085603a44e2507b97422d345b0916308920cbc3f08b370ff62b141eb907b22ce2c642388b28a0eb31cc5bc8b6084d32e845a68b6122c61124197834d0fc22cdc3fc87f50ff61f5c1348b19091241ec1c58add049a41d44c9899922be24fc45e8b290ad612ac2d3854f0c46197a83ac6cb0d921dac33a8b550e7e41d283dc3d709120cbc1a68ac50222459c594915f12be16ac7ba85730c462d0c83d8596a2bf0f5c65b902a84d31f8459b916317422d342388b290ad611bc5b08449065e0d343fc87f50ff61f643eb8aab146a0f5c8b38ac507162b74126915f019e03848c4820b13e20d5447c88f322de23645c582b506260dfc1bd807904d2041c1fd83fd008a2c1c0a7819907794626359873f16aa19d48c2c89d22ff279c40a516f8ad62aa45388a3311e623ec5c58cf718ae0dfc1bd81190806162430c8b9f16e2159c247865f0c46169a8afcb370ad6457a8b3c56b01be457e4ac858c97432d848b18449065e1f8459b87fb0cda43541c58ac507ae457c1ab88f9177a2e8434a51618ace135a5d0cb6122c21f8459b9163089243541c58ac502220cbc1eb87fb22de457c1ab88f31716449c65b891911f632b467b821d042a097c5548a7114661cd48b391851632122447a8ba10aee45fa8c2c7e1166e458c22490d504be128c0269184a2c31cac8b05187887612828c2c7e1166e458c22490d507162b14088832f07ae0d5c47d8cad0269460e2b38668a30315cc44e517f917a19b439a88871aaa218c2ba848d0b5e225c297914922f3248c480516f96c20f5c3368449188b) (ReplayFast.packedGroup 6 0x3408c810d23bd471e2e885b8a347467c008800f001a3a2c4ed8877144a007c18b91a30841467e51a91d91e621f641fd8849107d3cc651a91d91e621c5c8f5881e9e630044007800d144a007c19689fb13e63a2c4eb89cf13b626f45c58877238e0fec1be8f3123ca1e843d38427084214ac0d5818d111e23048cf81da9e6300ac0178011001e003474589cf17160cb41fd837b04860c34512801f06322814140837d03a2467c50083851e62102c31d809aa33f0044007800d0222467a8e3d1eb0022003c0068e8b139e33dc5c589d7179626f4512801f0fb20cb441e876b0f423bec3b586230022003c00691c713f627cc0108ea70c6e18c450a8a1912ca15b42d485a702323b9486a51eb909247628d1c011001e00341e183d3234547961888f0d0f4147660068011001e27248f289690682260c74589d118e647645bc51e9861a153c3d351e78c6220fa8f2d1e513ce328474551e5a3b2478e1e38814a3af0f344f151c7a38e0424500800d0022003c08b89cd020e1f642e685b90c6e28d28e3c32d1d4e28548eb91e3238d475e745832d139e2e2c1be83fb19ee3a9c50a8571146a1f6441f8bd70c46475a8f1c011001e003474589d1196e28d4196884913920ff44b4834113060f5c8f0c0d906ad471e8e3837ca3bf273450091dd8b9a16e28edcb9f03722dc28ecc011001e0034512801f0fb646a6018802f2351475e2d48a18a3ab08741e98354a3a3094c1bd4a25946a213c5125089854e1c3a512ce8b23a2288484487d9146a20f441d81d1065a1f6c008800f00e200344e891d5143218c431d8965013613ec2b983010e2a248c3378a24a3ab42243ec91aaa3a700c40168011001e00342b5859b1395474684487d9146a20f41fd8011001e003419687db006200bc35a86d312d609341bd91c7971a3a2a844ca350ed60044007800d147a271c3ec832d13f627cc01087850f061df404d8a250cea069c3f589d113ae273c5e58b8b0d8a1b0c23f9089107e0fec0e685bf1dca09541be8a19022e4352844c011001e00343258647143242244b251c38ae62daa8d9cc732366204a8dac581124546ce62589230d1a1622745c011001e003451e8e378fda271a669c21b18a5315631e809a94c700b4015815702a6074c0838e8a947b28f45048e3714c60d0466987d900de01b41fb85cb18a946867ed91759196087a71bccd30b9628f45048341141a0ff4008800f001a0e1c4b5838912fe334c8d08a1522ea1ffc8d98a2919521b3c5088a21008e115c336824d1f1224044828cb111b2343c5e5869504de12d43628717061a153c71b51b3947a2824008800f001a0e1c4b5831922ea1ffc1a08a0d07fa0e244bf8cd30fb20cb4126837b120a23645e5826f008e26c436a8a210cda1b1451a876b235718dc41d51758fb247244024c638ce219cc5cd4a3d801a003c0088a3d1392214c66987d9176a0044007800d18c6288436b896b0d9e007c6698a3d13921f6c0178071234242543a38a250eda19d438b915b8632093489886c49bb326f43d04c6399a600340078011147a27246318a290f5228d2631cc631422334c8d08a1508ae00340078011147a27246ec866d22b625fc06f91751d833b0434a5175865a263c47e9174a2b71f642e990fb871620226ecc79518c61a2c3734c63801a003c0088a3d13920cb436a86e10db628844b5801f0436318c4c78dfb0e2e20841df835511f2093446c8d1b863209aa631c8dd18130c64126826a947b0cb4008800f001a28f460489b10daa1b8436d8a2112d6007c605c72b22b530268e48c090fb220241eb8cd3234228546058a21147a0cb48da8011001e003400f8cd3234228546058a2108ae128c51e86e71cf60e2c4c6897f18ae037c87d4c0b981228f466987d90dae4724404834d0fb227f451a8bd70c6e16e42da8e01071a047c5f44c098b96334a51ec7db18c6288466991a1142a1f64196803100560044007800d147a173c26a880b08fe19b460580df14020e2c4b5821b07ae09346048354981719b4008800f001a346c605896a9a37334c8d08a150fb20cb4008800f001a0e2c1eb835711ee279c8d5861112ca18b4303912b196528f63ed8c631442334c8d08a150fb2284422b8a3d11f223ec5de8c571a36376450290fb0b96202a87dccd3234228543ec8011001e00341c585910c22259431686070b9644ac2dc4dd98fb6318c5108cd32342285450884571bb1346e5088a3d11ee279c47c8bbd0fb6318c5108cd32342285422b87d9065a27ec4f98011001e008400680df01b2038450085d310160e2c4b583d723563b0c6f386190e6e19c43398b92947b1f6c6318a2119a6468450a87d9065a0044007800d1a36037c50085d310160e2c4b583d71479346e1968e7c99a71f641968011001e003450c8d1b1392471c50a91b31306334c4bf90fb1442470c514885723a220142f08a1108ae0f5c8b351d181be0044007800d0db61b74508896b043647441ac50fb801e003400891b31306471c50a8cd312fe037c50c856b0fb600c401786b50daa1b5c508896b008e122408888f521f604d28e8c489008e037c2b588f911e623ec6878cf7195a12cc69f899d0a9e188c0e991cf8cca1ff433051c3801e003400891b31306471c50a8cd312fe037c68d89c9065a1cac8e18a6b94d60d5a8e1c00d0022003c68d89c92366)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc016802b02a6041c6cf4a258022003c038800d005e30041c58a2512d508467538a01065e00440078071001a00bc2cf8ec1042217948e5838b12d628d43ef884d2062436c7a18a25944a19ac3368675144247044df4f43865e3a9c5008211002200342cf85e523960e2c51a9031109a1f7c4028ec1142a0d7c018802d00563d0c0a787dd0cae3d84905881f09a2473434f86e6a1b70d7c0368011001e00341fd83fd107e20f44b4863b0c7a18c486d512f854e102c1de4a25909a1f7c41d876b144940c61088a35109a1f7c1a6806f00da0044007800d13920fe4818835f00da0044007800d07f60ff44b4883f076e3dce3188f72a0630f5c1088a35109a0044007800d1d4e28042cf85e523960e2c4b58ec1142a15ac197802d005640c421181d3029e3d0c331503187ae0044038802f1236246447b889d18e60d543358b7904361c5c84a8a2084230cbc008800f001a271c3f789cf171635d410888a1880609541bd4211865e3b0450a8011001e00344e38ea7140222842f187ef13a232dc7fa89cf19ee275c6878a110ad60d344fd89f3005a00ac108887d16e212142d385ab0a52041c08b84ab0966114c225804904be0e3c0a6865b20620d541df83d710462722818c9fb13e60084798c217206108461978ec1142a0044007800d138e3a9c50088a10bc628d43f789d1196e3fd44e78cf713ae343c508856b13f627cc0108f3110f621fc44784850b4e16ac29481170956114c225888710be0f4c10883549feb0f547fa4f318fde27446258011001e003479883bf07ae23ac4e44f318fde27444eb8cb71a1e0d5c1aa80d913f627cc010912f10be083410880491e6144be4fd8021089612046e184ab0962142c9038048a0a71fb464f84229e632e7c8f7905291430d347538a010b3e472c1c78011001e00344e3825f1d8228542b5859f1d4e280419789fb13e600b40158021001a1fb44e889cf13b632dc5c58cf710ee2284798814f020e049c90e912706fe16ac0d383bf06ae0d5406c81e721a93cc6008800f001a074c6b78f3112d135be1fe8d6e9e633a9c50081df03a63b0450a856b06be01bc036800f001a487c1df842307f628d4424912f02fe0ef4798884101370c0c04d878705593cc6018802b0c46195c2d3847f09a23cc2897c8490c62207c302865f108214fc89748eb9092208a450cec1142a1fb44ed8877139e33dc5c589d71796274465b8c730ad63a9c500832f069a27ec4f9806f00da00b40158011001e008400689c907f20f5c1ab835501c2036490e814f03a6108c21488a10806101442d8c1f16e2223c5cf88eb0c320c6c398881aa43b167c197835f0022003c0068107024e071c1be81cd07fa0edc4b44ec19d4e28042ec8ea89d4f0034008800f065e3b044e3921d13924864753522188a2218a90ec00d0022003c76089c7243a0efc90fc823109228d290ec32f0022003c00691051d4f3a9c4e5521b99661f8c51a521987ae441290bc675113d472629f809aa1b73dcc04d830307793b061978011001e00347608a190222472442990db01be482c6df83571aca188c47d89b1195a1784099921583a6198a8e4cec1143204441978011001e00344e483d72392175c2f08a151422359606f856b22ce0d5c47988fb19ee32b46b251c9801a003c00891c91391484e36e838c92b3037c4ac8d4ea3930f5c7608a1902220cbc018802d0b3a285406f8dbf06ae188c47d8cad0266074c51a884d0cc53b062e58ea9142a037c3f08129065e0d3490583571d8228848e492119012201436b838ca4170044007800d077e0f5c4e4885310453b062e58ea9142a1f84094834d0022003c00688f911ee2ef44f38ec11392482c42b8b7b003d3b0647c8bbd0252214c4048805071a1b84508866d08ae3b02907c35711ee279c69a520d8e56206a905c3d7065e0d34008800f001a2024402838d239a1b5c370801f144239ec508517b849a45ea904c6b50fae2012903c217173d48160598166a1770f7485d5203821a0df2900c4550a1612aa8ffc7ed1ba616aa8fec031005e1b4c35c491390d6244a8fdc66d1d55436e008800f001a272c2eb90daa3f31cd48fbc619102547d629891f3885e138a8f8c90906fd477e3378b6a9d1715b474551dd823216a28eccb8b06fd468e2df85c30935467e3238604a25f0044038870109f93cc62448a109d17037c8974c419bb60dba5e7c879139d28f61df89e2944b09345e743a38eda19d46f4418d884e0634210435f865a0044007800d144a007c51e89c71d16273c5c591a31e62467c1bd824323b21f64015802f18820c3418c8a05050247748ab8717146a212441f882107460d7c1a551dda3b21f643b58a3523a7212441d4c41a346467c008800f001a3a2c4ed887713ae26f48ec8a25003e1e9c2108717077e310451a51a39d16273c5c5832d233e0dec12a8f31065a0044007800d1d16273c5c5919f06fa477c7538a152346041c4ed887713b232b44e88c4b144a007c3ec89fb13e600848e989cd0b7247742e4897f142215542a98b71173e076406e8423027206542548590a3a73cc41968e8b139e2e2c8cf837d23be3a9c50a91a313b621dc67b89d1189627ec4f9802123a647b48f78d55111e14a475051ef8a12142c6e151eda3d6108c0c7818b1b6947ae0ca81911b6947763ec91dca3bf041c3ec8011001e) (ReplayFast.packedGroup 6 0xb04506818f0a26221c6aa88cf04ca0e041bd81ab0fa20cec19c8863089a1a6410f8267061e12d42588527111d09964fd8a0d0a2600840188011001e003475489c70fda276c43b8a3508420b04211818f173e252447689d71a1e28441728f73063628541328457240f12d425885270ab128360188011001e003475489c70fda276c43b8a3508420b0421189cf1716275c687806f14120d7c016802f2352161422a850d0e6a12d44e48265240e28141b68a0d070a0cdc4bf812f06f91616008800f001a3aa44e38a35235200c43f689db10ee108c21085851ee6272a8d4c011001e003475489c70fda273c5c589d118e600c40378a091f1225a440b90dba40e27227b9c9fb00423dcc5cf88ed06be00b4017806f14120db45088ea900e20b9418d825f0bb20e4a7b9c07103b217645004ed78252076a2c2c011001e003475489c700621fb44ed8877146a108c4e78b8b13a2312c65889fb13e6008422b85910b12062c3e985710ade1614443837b03ce218a51ac06f14120d7c016802f22ed2846008800f001a3aa44e38a11139201bc504835f005a00bc1b78ed7147901b6395806c942301c4008800f001a3aa44e387f113a2312c0378a09240e283419b8031139e2e2c1be835f005a00bc1b6836f077e276c43b8421063228141c2897f022227342e08a15084604ac2e48a110212076418b8f89121a094c7b9856d073a259451a81591ef318c43034f738022003c0068ea9138e27ec4f980211a6e16342878c5588962e4a036c4571a961f3c2c6403180de28241af802d005e45dc006800f002201bc50483fd12d2481c4e48a3507f60d7c03691a91452436c3eb80310efa213c62a88411ee644ba62ac84f18aa2102018c011001e003475489c7006200bc7bc86b724131c5c4f150dba35228a451a884f21b546a6008800f001a3aa44e3806f14120ff44b492071392278c76bc011001e00348d44ea98022003400780711d52172c4e64ea980220034007806f14120d7c016802f06da0e244bf838712d601c42eb85e1142a284471bc56b083931060e98d5280e301c451a4a2d82f2181a038c00d001e00440378a091c6e0cdc4b4920713921f440368c411d5228543088a2d12ca18c490e83bf2412271c3f589d713b62f2c43b807107f60dcc76b8a29109e21744204ed79c6e0034007801100de282419b8969240e27246208ea9142a28b43088965243a0efc03686312412271c3f589db10ee3b5c03852098fbe2134682883f0cc610340f14071801a003c008806f14120cdc4b492071392205438b8631006201c40179209084628840e986b70cc219fc302853909f948760378a0906be00b4017836ea4130034007801100de282419b8969240e272440a84230e56074c514884f0cc5481e1af802d005e472e1f3836e98830044007800d18824822866c97f203304441c04c4180de28241af802d005e3104516c06f14120d7c0168011001e003401789e713da25544818ca110ee1fac51687df109a40641b78d0523960efc4bf83810846041c088812b240d38de71b8a35001a004400790cd1092213c4e4801f1daf0044007800d1dae46a638d872b235226fc33f8a209daf0044007800d2032271c3f589d118e601bc504835f005a00bc76b836ea19b0044007800d1c6e40644e383fd12d228d41fd806f14120d7c018802d005e436c5eb87d714320dbc2cc83bf07ce28543f789c90ad6274463990cd10821dac4e189bf0efa007c8d491570a9e197a866c011001e0034318921b12c9406651a87df109a436a62ac63b18a938de0378a0906be00b4008800f001a00bc71b8901120a240c4848cb118962f2c48d89db0fd628b41b6836f070e0e241df896b12fe108c210830f06320c4c0eb81d91452472c42b90cd144219b480c92099d52272a80cc9fb13e6008436486c50a6a2dc45cf8459185a1a54107851320321622866c031005e1b3c9044e378022003c00690cd1236328471b91cb06f5486e3088816a19b0dec86691cb14593ebe7d780e2a19b1f9c1be837b0486041c0378a0906be00b40158011001e0034017836d06de0efc211842103a60c340a787f112fe0e4c4e8811102560a1462589cd1d52285490389c91d5228544e8835f0022003c00690cd12ca15b44918a350cd6482e3f187dca19b00c4017862d196643342db86610fae215440e84bd0d6e1b8a903c00d0022003c4e691cd243625928e6c56d0c22162a8e5c06f14120d7c0168011001e0034017836d070e46fa7e0c3d31f81470620583b49d4f0f4c1aa8d87857a1082531c32f1b0d289615c8b928423171c2cc409b919e0882037c06f00da0d3451283f9146a0034008800f042227343f186371d4e28048e08a6306be01bc008800f001a0fec1fe8969076a026c42151c18b9a00b401581df023e053a531c32f001a003c0088a2513920f5c7538a01042227342e68a63146a18dc8e08107027e0df448489db0cc647264268e36a3831f8c1eb85cd005a00ac008800f001a053c63c8cb303a628544b284230c2240c64378918944b289451a4f43992a108a760c8771add367e1848416944b3a9c500800d0022003c10889cd0b9a00b42cb832f0fc618dc424883b107e436c1848a25138e367c760813f023e47243334ec18b9a27f4016802b029e16f40ef8be89b3f3a9c500800d0022003c10889cd0b9a)) (q (ReplayFast.packedGroup 6 0x3daa7b2c00d1efd024600680909e7700347b4408f801a023a01fc00d007d024e0068092808300340204f19801a3d92021c00d00851d86006876099b3003466c4dc5801a3c626cdc00d1b3532be0068cae97cb00345f24bf9801a2fe25d6c00d175901e60068078974b00345d24b81801a2e025d4c00d1751325605680a91b89042e2bf806b00d2019c79d808d0112022c54985730c46167c2f48a771976169c2d4810b01be128c2b987ef1a7627443078613189632dc2c6842d192a28e404e89f906ae0d7419991fd1f4d46c68d88db48c9b0034021803d129e48ac38b864d12de490c919923d0bb6271c914801f0fd2274465892370b36134c75687bb104548a6006864d12de010c9199243247a176c4e3922b0e2e00f491487e913a232c491b923f09a548f692192412486492491e8822a4930034915864d249a166c4d880430fb2490c01f894f2496068c1b1801f170203f44df8d190bbe27344e39235970e3cda919d2430c9a48ac91a85db0bbe1ff49269233104548d600692430c9a48ac4a792491046493c262859b1d5a068c5c09234a49f4924411864d2456253c92586e2a467166c0d19232a49b147c23b524b8eae3ab423b859aa493490c4e3923d8c9a25bc328923ca4870034326896f2456253c2ca84490a3e11dc9218caf1702007c91a89bf1046214c4e39247986a35ea921d22b0b2a1934224859712de1c5c0d18823141a2ef44eb87e910a6271a91fc64d12de214c32a923d138d1936006922b0126253c3a88c7b0eb648fc4e3907f0ad2490c2cb864d248b067c3304fbb8eda3eea921d23f2483175c4e3523fa47e19342ea92408c9b0034049922b0e8e1d6c27e894f18f61f640478f650b2e066c0d1860b104621243265241936248ac3a8801f0e8e26fc3f489d71796490479b919313994906006922b247e253c63d81a30ca2208a91fc00d24561d6c049874709fa26fc3ec803f008616fc30289cd12ca15cc1969110a47b003401f87d9008616fc4e6922b0e2e024c4a7923d0ae6259430386050a3213f45c0819b247748ec2cd523d801a1a2c915894f247a1fa44e8923f17021d3423b859b0346208c42489c4a47f0cb47da89bea47b48ac38b85d50b2a48ee22492398fda27446588a0ca46f11245065229801a1a2c3ca922b0082024401e894f10460efc16e923524462e045d48983048248b40d189692452166c7f584c5050a25aa91ac2dd0ec63b1423685950b361774919c36301f948c62ee814ea45f145c27d522d85aa0c9a914c597182648a2915d21f138948a61df832d019e0d8c1ab8982a44f06740be5225859a0aaa632c32f18c944a62949128a4472714006894f17020fbc475521f9092207a90ec3d7103547f622c8451175546fe0f1866489cf307c24684e7112d46a62d585330b51436e60189df21b5402612590090d8931062d48c41026545560e986648433086486dc20f172543362b5858d04364174228835906ba1f4419a91eb0d2e218c1638886a0bb085419983589f5b04440994e038db6380a665cccb18193aa6423883c8f5b1eb43324e038bc2201261ec131084d28d60878a34837b058c20081bc946b189c7fd4a298912115c8354a11808e28420cbc1d901ba065a510c77d107928663088c60942b113433886989423120c2584a098bae21344044a058cda1b12500c847107d27f62b585aa93f719dc33c886293e718142c2c54b0e1912d63c3864510850d7e42187b1107d099e06f91cc84cb112c2c6406f8eda00c618c83d71d9500be6398918805b45543d0402b8eda1e82008c2f1002100860f881e706a900461728420801f19fc82e400d86be27f40168011001e0034017806f14123aa44e38a11145200ac510836f077e008450291fd0e2e30f44f189c880430044006800f00de28241af802d005e0dbc1df80311d52271c4fd89f300421fc44eb89cf13b62f2c5c588770842108c189830f049a0dec3e883810d921b140d591a904ce14d40c78513126101c66f185aa80570044007800d1d52271c5088a29006201bc504802b005e1fb44e789db171621dc51a8421061a09944d8921d143201c436f84b50516090c1c290cc80e300c4008800f001a3aa44e380710fda276c43b8a35084609944d8921d1432273c5c591bf0842380c1608cf713a2312c4b58585061e285486d8fad0bc628027d6c56b006227ec4f980210222075c6de83810b5614cc122888f1f5a407290ec5c900e146fe0188011001e0034038833b06fa042408b8a010ba2273286dc011001e003475489c700e21fb44ed887713a2312c01891ed0b922732800c33b1ee715c44914e03802200340078265136200c475489c70fda276c43b8a3508420c345088a2904ce090c25a91be8b0b3aa4038806f14120d7c016802f0bba380a25ac02b005e1b7c14242658022003c0068ea9138e1fb44e88cb104ca161425a8455141b19b434a45858022003c0068ea9138e28d413280310fda276c43b842113a232c415e8c02896b00c4008800f001a3aa44e387ed13b621dc51a842104ca099c172842313a232c450889fb004216140c78b9f11da3dcc18d8a1504c24002133c011001e003475489c70fda273c5c5803100de28247c4896913c6436a132c011001e003475489c700621fb44ed8877146a108c21089cf1716275c68789d1196201bc4fd89f30042) (ReplayFast.packedGroup 6 0x357e54b86ff15461fa44eb8bcb13a232c433580ad0156029c0358449252e1a5434c84c50e2e1cac10d8a9f14f6357c3e34e278dfe2a8c6c687e913a2312c3428687129e01ac7138f550b36457e2ea92969eab1a14343894f152e1bfc55187e913a2312c7138c7310d2203c3ed808b011201a4033808d00d62a2c94e915f047a3d528afc6ff15461fa44e88c4b1c4e31cc434880f0fb6022c044806900ce0234746820b1eab0dbc1df83f71782486c5494e8d8dfe2a8c3f489d717962744658866b015a02ac0538c9118a6301454f8717150e1b7c2698dc10f8d389e434808b0112023406780c301e6181c54591cd1525363654b86ff154619ac54d81490e42314a434c8691555358e05680ab00d64a5c35086a50f8d21a640788691c4e3634434880f1c4e358c54386ff15461c5c3f489d118e6204c6be85d51515389e034806b0eca19fc3b44d63909e188c37f8aa301160224046863121c62a4c50cc5731a8121a650c8869153e358c311866b015a02ac0458089011a18dc318884f151e2a4c3e485730ed638ea6b1ca19150e358c6be8a8b1c3f17542ca4d63943221a454f8d63150e1b4454b86ff1546213c70f8d2a90d31bfc55188690b2a2a2c7138d7d8116022404686110c622a4a434c6230dfe2a8c0458089011a35f45438637151e1fa44e78cf70c6221a45494e318dfe326c5514e279a5238cc54d867f1c4d35f637f8aa3011602240468d7d152e19fc54d87e90c6217544e88a93151631cc6fdc6111c6535f637f8aa301160224046872b0fd2274463988130c6217549438a92943318dc50c4d2f8e5634ba50cc43f08921bfc551866b00d6286454b929d08ee35f454f8d630dbe131453d85970fd2274465886950d321c8410d8a9b14fe1a1c079894e9b1b213c86c4d7d8dfe2a8c224866b0e56351a50cc6ff15462a3c22486230cd6022c044808d0cfe1a8454d8d63153e1db43188a930ae638ec543847114322a2a6b1c0ad01561f1c41787cc8dff4a6c37f8d8c92a71c6c74646ff8dfe2a5c33f8a9b12a62a7c3b6929b0cd6175c5458e691ac5254e37f8a970cfe4a6c05680ab0152022c044808d1ca21b3c55389530e2e175c42b85cb0cca2a2c3e58a8f0c4615ac3c98d3f192a257c5498d6798e6274e308881292a702b4055808b011a1f1c3e6884b0f251bfe94d85d713a62a7c345929b015a029c0358a8b253a1bfc54385cf0db6254a37fc9d3153e1bfc36e8a7b25361ff422b866b015a02ac6b387c90e2e1a544c6893f0b9617945478a2914ed359e37f929b0ffa19ac3b58d63815a02a42e58665151e34c631188718ad638ea37fc9d3153e4a6c05680ab1ac22a3c4388d310dfe215c3e64d31815a02ac42b87ca93a71a2c94d806b13a629fc6b392971a622a2c2cd8f5501e61a1c342894e9a63358c553872b1556359c543866b011602240468e691a62184464a8a9292a7254c22184d29acf178494d4d6393a629fc3ca868b0fae022c044806900d639a440f88230ec61bfc1f38aab081e20f26b0c5cb2535274e345929b0cd602ac0538069069a274c6b186871ac209042e785c51afa2a1c54586950d3239ec38b821b154e29ec40f88010ffa0a2a6b1ca9b029238c26b0c9d325361a146b18a871ace37ec5538e7b1ac137ee734881e9acf1a1c034834d0d16090494d808b0e2e37ec8af8a7a9ac71a2c94d85db12a61b843fe8a7b1bf61c5c3958d6693a74a6c6c6929b13a6179453b49d380d64a6c3458d6325422a2c22b898d18ae037c2c6856b13a5457e12e915ea543176c94b859a9ac7263462b929b0bae019c1a692a1150e033c545810508ae174c6b1858ca543179c2ed8104a53f2ef44f48b7aa53b10fc23d529b9cd2436294cc17b0c15387e05680ab0e2e1c8470f5297887e11da94acbbd252727a45bc52918bae17848718a8b150e15ac947c48908ae169c34a928d9962257a945c43f2499438e547863721c54a26491890117754a1e3088a8aa50b055c0aa80c1024d4a0e07c8596a30f135c8c384d8a503128422184410e193b861f38ee0a4ff1c6437b50b396d242ca93ec01b01fd49ee1548712a4e70db41b481a324e549e61a0836924ef0f8c1f28078a4eb0d0c341836d06d21acc35a81a30a3e49ce16e807897471a1c38082db17463362938c40b054e1e2442187d70e1d49be15383b506121c3a1e8c813102e1cc41e88d54a17f301c67b90bea4db0e1c1c48050a4d70b141a980651aaa248c4d4868f03da1ce433d8b9aa4d3112c2c3835d06ae0b140f583351725499e34186b6a4cb17142ca4fd98af23f628c5c3412315498e0cc817ea4c306640be525f867a248a7c6c6010bf606cc0c48f8ca4bb208c40f83eb195d496e2b68b6aa4b32e041f78822a4af450c34c52558ace175432f52538b8216d26d5c7351b5549466368b04a49f00a4013869ca497400419c8862a49301944d48738a4871a3c8a1524181e603ec0bf51a5a34a181a91fca77002a005c009897ea3f70cbc8fd523d865e0dea91bc1a301f948ce5708aed15ca122471c922b8eda2baa914cac715da3ea456f519197222be28afc0ab014e0a144018280a283212464a5091885a4242006c00d22bd2e9e0068ba693df00344f7511d801a447263dc00d18f544e600691909fe7003489c4f7f801a4502723c00d1c8d3dbe0068ff29ed700347b74f69801a))) (q (q (ReplayFast.packedGroup 6 0x1f741a091e3150525761ec84208f8f14a429b879e82171f1c085486989f21812085c10b15551e4e3368d4a8217208c40f90e30112022c0469141152615cc3c98aa30e2e02b405486650c46436451c809d13f221a454b87510e8e2a7c54d86750eda38e471d8a870baa178c5458a77021629fc3f783e713a2275c4e78a83133e248c4de8cf70df20cfc19e87a1146a0b8c86a48698f262a8c8718089011602348a08a930ae602b405486650c46436443485d51a822a1a434c66d21c60224045808d22822a4c2b9881f0e2e02b405486650c46436454588690bc64a3c54348698f262a8c8718089011602348a08a930ae602b405486650c4629dc4ae87ee8f27207c38b80ad0152199431190d90b96175c2f08a8f15162a1c2b58aab0f2634fc4b18bcb10d24a4454b4869891239443a38e73153d1e4e3368a970e8e386a39dc7910e1d1bfe33a86f88d8f23040ed44d387ce368a0a4c793152e1bfc55186c71516134c3f489d1196205244348aa70cd617245438d4b0e2e1cea269c1491bf2134a671d10501be338a6d4c76d153d351e221849a8e77487c55544d390d2396c55341498f262a5c37f8aa30d8e2a2c3358a39013a27e4547856b0fd227444eb89cf1962312c6878bcb19ee307c0a48a87180a352c22b84891a7e0b146e1858d0d861b242d5920103260bcc8ed4149811a1c0c3c986c700d64a7405680a709a605242684703888612820a4c793152e1bfc55186c715162a3c3f489db10ee275c5e589d1189621a4553866b013a27e46a38da90e2e20941df8dcb14fe0f9c54183fd23da1084160905d1b863ebc2898149110e019437688cf13521cec38183190d8a079c10f505d9b5221a45538717104a0efc37f8aa30d8e2a2c54787e913b621dc1f38a8307fa108416089d1189647b4335856b20ba0cfc491505d8d8e2a2c3c98a9708a211644348aa70e2e20941f38a830dfe2a8c54787e913a215ac3358a39013a27e4443925f10c5372e4348aa70e2e20941df86ff1546372c6325015858210826e5c793152e1bfc55186c715161fa44e88c4b0ad61a4c2c680df0bc629da6d4c793152e1bfc55186c715162a3c3f489d1196e312c658866b14720274045808913f2023434a8c0302921a1c342894f015e36a482891b123fa0cbc2c3819506ad36a63c98a970292082c37f8869154e372c3728da91555372e37f8aa30d8e2a2c54787e90ad6273c67b8869154e02b405580a9014e0a041c28a771b7a188c3e386649a8f022c101825c8e071c5c3cc8825077e1082363c6ff15461e4c54b8869154e19ac0458089011a1b1c224843f0e06165c0678d470d0e253c07990510fd627446588cb70d2a1c5c41283bf1b95351e54d86c708921bfc5518793152e21a4553866b155640546cb87171a8d40563c98a970dfe2a8c9238a9e9f5f1fa45ea86988e0701ac3c9915f0d8f0224045808d0e062a4c3c98a970dfe2a8c2ca859b0d8e1fa44e78cf70d0e1a144a780ed14ee17542e08a87151e12242b988f49c631d046d6470390d22a9c3c9859b152e165436386870d0a253c06186070c161c0c6c6c651103d1e4e046867f0d022a6c4348aa70dfe2a8c05680a71b1a1e4c54f8faf151e128491a8a8709a61a94718881e9f5f167c4348aa70f8e3a368718aaa9c6321a455387c790922aaa3c9c0ad0156022c04687510f8e1f3442387929b1b1a7c6c68a9f10d236b45534d8d8cd61bfc5518e310fd2275c5e5867f15361db436286c308fe1a7c48d86830d02253c4348aa70fae207c41283bf1b1a29ec36c8a870912120c2438a8f1d1a16ec32885be9d1b02bc04e89f9023a29dc5ba84051c4f075c2114d8d8cd61bfc551867f15361db46264d5f82f60eea434c869015202b46af86609ac71c8434b4d5f90d21bfc551808b011202340358d5f0cfe1a0434184fd129e18145498e27151e363453b8e8d151603b42cd8b871ac53a362b986810d06253c057867f15361bfc551809d13f218443f68d3713a2312c63989c31b86486c409851123d60d443948fae9b1b0224045808d10d201ac6af867f0d0213f43028a931c4e2a3c2b986ff15461a0c4a78069055a2a6c40787db00ce1fb46c689d113ae2a2c4e18bcb1ac6166c06180f320a20cc454183f90775358e33f8a9b0cd611c454384891e6e1b0c54f876b1ac5389e044808b011a21a40358d5f0cfe1a0427e860515261a0c4a7901514ee36342e08a8a9b1b15b4308867f15361bfc55187db0cd602b405587ed1a6e27444eb80cf01be312c6398bcb14fe162490d88131c6614441df82c70e2e2a7c1b786a3046e1f1c53d876b048e1b0c2168d889abf21a437f8aa301160224034808d152e36343438685129e1fa405789d1189631cc65b8e2720a209046af91a3151647e47468a8f202a29dc06f91cd15262f045418331079a0d5a80ac7d70ba204748ce4e8d8dfe2a8c3f489d118e644dc65b8c4b20ba037c37f8aa30fd227446258cb718e644dc82e80e10ad6275c46c8a39013a27e48d6845708a247f4746901514f546b60708cb10cd628e404e89f90d2a1a64395926aa0bb15ac51c809d13f241746da858d0c3618648d651a3811a022c0448e2720a201a46c686870482357c37f8aa30fd22744342894f10d2166c06180c10c0e2a4c8d19287151d4a6e30a8812a3471a143eb91a2a50f19ac7aac5731f55) (ReplayFast.packedGroup 6 0x33dc4eb8bcb129e3c52033caab1a822134551884f029202b4054866100ce20bc41586311c3a2a6a033c0a9015a19840858aa71a82052404480671556213c419882b0c622a7c38d87e913a231cc5bc881514fe0efc1a08e571471253e4a78a9b1a822aac4278da8929f253c6b48d409cb726ac6aa4a3982fe0eda4a7c76b1a822a7c555884d15461fa451c89d1196e253a728c06915162a3c2e08dce9473052451c87dd0fc62a3a716c193208528e66a0884d15461fa44e78cf71716275c5e580691516052451c80ad015202744fc87dd105619843b984890bb229dc0888f7511ea44943e787d30aee1b2472081bb16e9253e0858aa700d22a2c0a4808b011202341968341068e0d24828894f07ae29cc85083569c3b1f740348a8b02160524046806b19460d242ca894f14e711ac5394d41815a02a43328d410c622aaa6a0c069151643642e08a8f0112022c0468a930ae602b405486650bae2a8c2ea8a870c46350270cce1912bd37e61ed8ddd8c36205a6bec61908a61622442c4490b1d01a60348aaa829b0c4444240ab8e660c5c3d040698156042c55380691c3a2134551884f153e02a40a680ad1afa19842f18a870fd2273c67b89d71796343c4e88c4b0c2215ac51c89f9091234fc2d581b91bba1b0c71686790cee163425580b10a52002c6fc4e2d89121fa44eb8bcb139e33dc2b585ab0c32186c51c809d13f2112c08b8ee51736372c6aa4ddd947202746b087751c3505360348e1d1bba02ac2b5884d15461fa44e88c730299387654785cd1b9d3776055884d154632562b58c60829b02ac4268aa300d211240a68dcf192a1fa26e7c0ad01522a3c686c6370cc132564e78cf713a2312c05480a71bba36d42d580cf020e053a0a6c0ab109a2a8c4278a9f00d2042c553809d13f217342f187e9151e2a1c4e889d7139e1224229844b18962f2c67b85a70b56162c0dc80b1029a307c5ba86c8829b1fa44e88c4b147202744fc8679102e372c5cd91eb1aa902ae034810b154e02a405390d921c617942f1856b15462a1c68680ab18c21fa4224845713a2273c54b8c4b18e633dc2c580cf091216ac0838c950299362643d905a992b052474c86b10d6e09ec3754a7b8bf6204c26d87170e1902ae53d8d0d00d243642f18a870bca2a8c871810b154e32540554d0d82162a9c05680a91afa1992055c0ab015a1f2438b856b0f5e2a5c39f86ab153631746258c731386162c40c832d019e0d441df8e86992b01a486c85e3150e438c24485e515461dac70e8c3894f7438c03490d90bca2a8c2f18a87015a02ac3e5876b1c3a122461c40699c5a34345558a7b21b201a42b58a7702162a9c05680a90116022404685e10cca325454386231afa2a4c7cc856b0292312c639858b0b12486c409844908ae114c22583bf0e2e0b1c54b8d890d62200c6e784890cf20cb47554e2d94f602b40548d531c5938f68d9845c9c5b273c67b80690ad638f253dce6b02162a9c53d86190c22186c034856b14ee28e404e89f90fda27444e78b8b19ee04442d591a91c5a0f646aa8887229238ee3e8848d249538b63f689cf19ee04448d48dbd02162a9c4f187ed13b621dc04e89f91c5a0b0403289810c52075c20290529c5b28e404e84210806101470dc86d1bf326043144dcb87b21ccc4f14d9b8e66205415f87a09ac314dc8114d5784620dba53dce6714f62aac4268d0d8fde2a8a67ac04719e929ee034856b14ee042c5538149013a27e44e889d7139e312c63988d919ee162c2c48d4f102e204c06e84490a2229fc16387170e56019454b892d0d6e082c11b8a7b06323dc4138845d025a10b42d54cc988921ac2034ca8f00d23584551489188923432036ccc9239901a653b8069152e2a3c6fc8e8d151e02b405486610b922a1c3f889d11962312c6398aab02162a9c4278a9f0e5601b46a58815102619c433983d90c323622034ca8f015a02a403485c91bf21982034ca8714ee15fc0348089011602346ab8e8d151e37e44488a931c361f9c0858aa700ce21646cd8a7f0c0e372c3ec8cef07260dac06180fe9b9705246e586069c372a3c6fc810b154e05243f186071b3629fc6e5c7dd06823a026cdc7ed13a232dc6398c4b147202744fc83d719c634d45bc84530c3649a2448c10b154e15b430881490fda34dc4e889d7139e037c6258c7311b229fc2c4921b10261124229844b058e1adc6c4820b046e29ec023826d03e607c443c4069877e355c53b87e7151e042c553857f029202b4054808b011201a4033808d1b961fb44e889d7189631cc65b88d92436205c549861b0c3218b433085c9150e386c53f8891153e0fdc1a087dd0c0e33bc0bd8a7b0726366c023824d041609b2448c14900d61e5438d8a9b0c0a13e423a88909c3728e404e89f924d2338a6e5c3bf1b95355e6ab83bf0e2e372e08589e3154d368e694921a9aaf1c5c547810b154e02b4054808b011202346ab8dcb0cc9355e2bf87170fce2a3c0858aa701160224033808d00d6368c54f873f13c61fb41e383d713a22a0c53f8c730682204c3088a930c5a355c07f8e2c9b9718b43f88a931acf359c4e84da394ee1c5c034806b02161e543b28a8f154e05240458089011a1fc44e88c4b1b46414406f91cd152618b4303860509f239dc0658e81068e253a6d1c7f113a231cc3ca87e702162a9c0a488590fc6)) (q (ReplayFast.packedGroup 6 0x3c1a152c2a500294cbe6098d5ca65b31ec412532b8f7a198a994c3bb039205fa993c32f13854c961df8e0ca6472094990c3eb263f0fa403c531d9046207c1f58c7a994f1b64653531b89ba24c27a6c0971e994c661058c64a62f211c92e531586d237fc1b753138eda2cc2988c85524b9405616390149b0f0b0c6c3530f853a0ed25d1c77f0f02004a54fc0ed153d019e0338ba2a4db019c936527380ce49ca93cc06724f149660339258a4bb019c92e527580ce49d2006c06700192e9e0338ba693df019c4f74c7b80ce31ea89cc06722713fce0338ff29eff019c7bf4e4780ce391a757c0671d5d3dae0338f6a9ed3019c7b44f6580ce3d9279dc0671e75005603380148027019c009401780ce005a7c2c0671f091d86033876099b3019c66c4dc580ce3712756c0671d5932be0338cae97cb019c5f24bf980ce2fe2028c06700a1014e033805297d3019c5f4407980ce01e25d2c06717492e060338b809753019c5d445718ade15c45ba530d843a300c1638354a6170cc45b55309910e056c4494d638cde358a983c2d904814c164278bd6a6070b6c1b7503b80ce005c81d4ebb80ce19143238eba9ec7019c11b914f0d6a147c93945b38b663d8a980cc071716368497fc7d106fd4bf67078bcd06f916f631b8bd71c020c24207926b038616f425e8666a5f7019c31b8bd71c0210345f48e589953215c654527780ce49da451c8a31185035e4a389491296223c5cf825101ae218a97cc7ed25ef0ff40c447ad8b6a16fc2e881228f571eac3d6503d80ce005c81e52f58a8a1812979c5b925e303040914f1d88160ed41818842931f074478e48dd849a19b410d8699130a263c5c588dd11fa0dec135841906a9423684685aaa5df165c2cd85d508ed4bb60338013002e488a975c7130e1a0c0c15552e980ce0054009801712d14b8638692e10e214b9e3eb88350e194b961fe8e40a5c7019c3be8f3b0e2220f4970c68725bf0c0415552dd80ce496440f4e7189123cdc73885ac8883150422084faa5b7007427a82ac912b019c278807902da181a0afcb9f10be035c0af8894a5b30d241a38982a497071c92547bb8cc61eec33052d782764b560cf81e2a5a71c6c57552d183a223fa967c45709554b360b983baa5970a8438752c9892e16d2963c3c724354b160278280a58734a48f152c1823247fa95fc3d9062e108295ecd55110e223c46789dd23c94aee43388d0a5730bac839c8df1aa906264ed8877139e2e2c4e8890d18e60f1c19b8c8723c642f47c4839d0736144c0c4871b1aaa00440f79072a40b17fc2fd81b524094ade3c1883aa56b1b7c3e64bcf8ad60cdc5e752b38242023a958c7170a9e1f0a957c38b1e4949860e380c724c14ab62b4865e817b02f40b352ab851a1be2954c5cb0b694a9e22b8cf2a54b0b641da52a39aaa237c14a52a180ce13e4278817302f601e45d18090a52331cc8f1528f88ae4a2e2448cf2a50f0cdc56f527fa34e204a93dcb0115fa2a1c564522995be0f1c914526b839a103a934cb010e562bf292fc0df1cc1492e063817ca2bf019c41f915f107548ae69a8ae8a23b019c009911ca44b48ac5764b958ade08545ca520185460ed28fec11f0b7147e68138e0ea3e319248edc787107546c6184878e98830cbc2b5811101be2eec4838cad117a31025d9cbb3177546b60338015002e004c4e451a385f60a228afc1cd17d14506426883a98172cb45988c0b159d44ae1838f6f80ce3dba894c7210e562cbc3be8b309b7f0cbc6df478d80ce066c03c478b8f1602643c650c98ada4322871c7d1249508660138218a1b3009c8fe50d5807643527e4c0391f913a2e1988e8a94e710fc5394ca38fb6328a82ec66f24fd3d9e2a58f66a0b7029489450398d0e49ea504c7df141103a63ef80e885770aec81c46a58d4a4a2a811c1f924493e66063912a98e3019c6384f6f802a3dba7b8c23b0d6d3d1666b8e0c9d1b0cdc1bf4e87866e270a740c3d71c1939f64128e77877e3192739c3470fb939ae6258dc29cd327c41da4e67803203f2730c3cd14d539461e38a3a9c3b1fb44e88cb71cf9384607c8dcf870a0db26d4c3cd10290afe16182bf04d535a68f8899a9a8315ac7474bc78ad61eba555c5e70dcd2a9e1e391e3005e28ea551c1f90479244e1f3882487c3244c1f04a9f8bba165a54dc2a90e1d2a5e0838c30951f041c545c3fd11612a1e395915c85cf108c21482e706352a0e37084d894ff0cbc1bf4a77924217ea51cc3d9102927e633981e70d2d253e337871918a513463f48e1113a10526658869482170cbc5dd40ad803603f2054c4a90271023643e804a81171c843378d8f0d2e02261df820b06d101ae3978d5480d31d0440f40679a8239ac55580a9015a01a45458067150e17543308623011602240468e510c622a4c2b9806b08fe3982053c717178d01ae6a0884f153e02a405680691516019c54385d50cc218c4417810b0292029c046806b09a23d14224847109f62a5c52a9247153502760c7842280cf253c551810b154e019c541809d193a3e0204ec06715060cdc1fe894f1546042c55383c7013a27e451c8a8f13c61fb416089d1139e31cc4868b8b190e0e745dd8513031221ac46390530352076a51cc0691516167c2e08dcf1555253e7348d4080cf01a454580670bb229dc6a08aab109a2a8c72887e9139e) (q (ReplayFast.packedGroup 6 0x349c7d4543f8c621042a1ecb57162a2d445998ac1287704447385439962e2d4c59a923516b150be79f942f169550d6a1a94378d0e50a2a1ac0951e7a007400c93a102fa505c03a9427a82a11da79ec1fd003a3cf4a1386830d5a50b4a19801502f207443048eb109e20aa423a870f0da21e42a19c347060a50c61518208a85b102c2068014a84f3cf40fe801d08920fd423c90390c0a074400a840b285a1b8436d9427210150be5a9871916b150b60e880150816509c9fe542ba8362d7aa13c825074a182aa0dcb4d16aa491c5ad508195ba2d845aa8b5b1eae09344c28c0717393cf600e80191e7a1a8423d83f500ea42043024f3d83fa506c79e86ad0db21b54a138eb1285200540e8942911fe0052a14c30906021c3aa13c3fb0c0a074400a8c71060208241968631284b2b745c78b5e9e7b007423d83f500ea3cf2a11c3c71e0d508656e8b61169a2c1c5aa8b5b06321db41e389b6a83f3edc5a68699177a275ca0ec7ef16bd506e00e847500ea145c79ecf3d283307440e486089e7b006479e5417833605f2131cb3704c62c62a0ac4c50b2d33a61988ce8a8272b945758f3715c107f60fe94118132025c207540f95b22d445ae8319281b1db438d8ecaa817054c0aa819f0205502633a86c4a80f2c8c2b58b30a80b2d745ac8b5315b6500e3b694018cea31329ffcb2315da322455f53f195f215ac57b534d898a12e42da51a58c8a18220fec099068e07f48d283b1269a1a0c35686d327c54d360fe801d269a1b6c23b851727e146368c68b1915ba2d545b08b4d166e2b142448f53049a04449808984a7eb1a647a98aeb04362b529a6d1a5074a20940fe844927ea4d342a193fda0724fe29a6c1fd234a0e9441293f502e60ec400e80190c0a13a427b853908ee01e426286df0cbe4d3411693fb9f6e334a9fccb5f16c24fde3f48bd51ead4fd600e864516fa13a429c8477098a4fce427865ea7df4fbc57953f196fa4f7a669ccd316c14fbe5af8add169a086c7d74cd396be2b745a68f5f19a62bca9f6c6d727c54cde1c39336a7d70e1c1b453e996962b6c57888dd865e23729f3cadd169a2a1c57953e589122c4a7dbc66d1f6d4f8e12d820883fb07f49efc099012e105a5ecc7e50fb909d61b4836f070a03fa0fec3470c8a4f7c13a87df17b219149ef82750fbe0d1c00c91a507620e940b986050fba13a42a281fd252e20ec370934ca7c30fd430253dfa52613a499152938c120e944124275868e4a4c34186ad27be4694238847307620e940b986eb041201e413a82dea7bf4a4c35686830c8a0d1c04c93df0db2096c10483b10c0d4f7e00e84750a2e18129eecb5916ba2cd458b923516a54f6e19793d9891247e29ebcae515de2bb4575923515c14f5641687dca7a70cbc5c753d1865e0e8a949d293074a4692949c64525261b8c9e7c4c1098a197a9e6c90113a21fa4560810b16654f2e9e68aeea5271914302882d0c8a0d1c04b801d07f6112427484f70a720fd423b91a50baa165c1d887dd0cc24b543c680f903fa074c16f830d27964f34949934796b22d4c9238b4aa5273cfc3359293177a45349a38426a79b2bb4575924715d14f2e5778b5116922d5c5ae83d70eda26da9e4c17303460eea9e3c5d50ace165c96a8660a78b2dd41bd53c380f213c479d53c186821c3c3a18dc5259b49dc96653bf839a071c1de53bd860a105a9ddc1c7018e049a9dcc7190cde44ea9dbc4890ad612ac49f889ea76b055c79a8054a767086c1364b87970e28129d8c34907794ebe203840916e14eb64cf89928a8f16ec2dc85471a8d4eae12593a98ef21b129d3c6390c6a4e9600a9370a747146c33451f98cea47e25cac4571962312c3918c05205216445ca8588a3970d048e553a1a34a3ac4305539fa6aa0dba886d10d0b354e76411881f0e8e31ec0ce81a3273746943058eb10b350b2e3e487c305ee0b2c3698324a733370c2c4856d16554e5e6948b7aa72b025404b878ea7271b4c7b15391867e21e29c7c7dd06860d14021538d8fb60db29c5c5c725054e261198370a70f03e41084fb182c23ec29c2c8470ead4e0e6258588a7031c6c018537f879a36a49bed0f307393aa63c28ea8a6f70f3478352c98b864b229bcc6510b294dce31d91d29f0b005c24c8f84a193112c864536da6da4dca9bbc6690c6a15a29bac2fb0f914dce0e8854b06124dc6009936f802e27129b6c54b03a20c2400a501f83b2407a9b5c7cb0f860b5c1925369919e221a9b3c3191d954d960d081e2a6c7005c0098015139937664eb871b1bb14d86805839ca6bf4b54332432785120a1c1698326a6bb1e1c421535b80f211cc2ca4c69808e31a29acc5d90b2d4d5e11c92730d6d3e167c285be912b18cc44a5355868a0d0c4e250dda3de43729a9c56b23fd4d4607a836aa69f18442ff534d8132025c03c817f09ee4d2c194875f05bd4d2e3df87b705bd4d26303860502e613c403c5347865e0f5c48d88f706ae033c48c8c73194221dc69a87d50b064d1c3f68b48a68f2c7c9a2c5d70b2d48561eb891b242a108a681c903113a19dc7204aab9a062aac6824cbd884232f41aa53438fc217142da534190922f5a99fcc7b0d52068c2ce533d8bb61b6c74d533b9b4a310c528533984561ad299bc22906d11d5e411881f0eae27ba8c8d191159d4cd697c8b30a6670cdc88853319a52) (ReplayFast.packedGroup 6 0x395c7a5808ea5a32c145ae905f15b545366438afc9af30c249ba4c9f960a2d647d48ada882b46b475d8017002a004ca3341fd964e2cd464a8b5c831307f46bc8189082a1a843569429193e11ac9688835229a520c04992e0a29b20d4a148bc12692181c04982a1074a1c3c16f87b50f2120d641a8839106e1c3c1d6c3ad0fb920d69a4860705420ebc38788351969327e6bc84150d4250a40c481fd229a4dbc0e89483193e11944e24c9fa6de07440c48d79082a1a84a14914d03fa51dc64f854b26e14dbe8a68d79031207f49b6c86923932f044e2514d882a1a840c48d79229a20e441b870f075a32d28a6c189081a35e420a86a128521ab40fe83fb089221a45e086051396024c01f804309e251dc61890950db2273481d896b0ad62e3c688832d065e033c8288a9fa4ee0dba20aca9f26de4b440c4914d082a520c6bc81fd2392118c4e251c9a16a4db464f4a9f8c62453220ad36f031235e40fe84490612102c1809429082a327c33587db02f613c485a83bb098a130454f92770b2e03c403c83e9227e472436d86e127d24f369f38b5aa393216436f93eea29b4dbc0c48d7903fa21a45e0860512de42d44e281fd1af206245e088690122024c9688607074a20948d684c5075e4d241508605089219b49e687d70e0e20ec8a68bbd13ae47228a6d14d0d321cac105934b003d4f3638788350fb94dbe0c48d7903fa0fd4a0c92990c0a105464f88390a964dba64fc7110762182a20ac30916d202420c4c18925a235e43509429193e1052970c0131389327e64f92d11af2062435081fd08e211cc31894290c0e4b840be807303324b7c38784150c0a13dc418877d1ecf15a43324c9f9af20624350942903fa327c7b381d10026005c94ec6311389327e6bc81890d4250a40fe83fb10d242cc26284c10db21b5436888ff25c225ac4e3801f253a418c1df87eb193e3ee2970cc1d00254a761fd89c912d2271c3f489db10ee19840e983c7084542cea3b943b08e93056302860728ee05f426284c1033219820c4d2d10312103a533c6050c0e42d4a2b9414831307f46bc8a6725a21124184942925262da4859866b0fae13c404884c5097213042cb94570182181c60a818908212f4e5838af30fd60cc45e9418981e62a7c17d830106120fec419881f0f9251cc105823f0dc206245a48aef0d3232c49e641899f5e1fa450f8a9515fa2d2c0c48b4694cf0fd4a0c929314ce18147b3854b253a01dc9704a6787ea299c305543b80ee4baa949c3091f0e4b828c6d46322630c643b6871b226135e60fe8d790d5a4634a1d94812526105aa1dc09906020bec75892990c1602441d2817308d250eaa41c0130a864a62a40c63128ff2f04a378604a6f72c0c5a88b5d16ae4dec577547d96aa2c645ad9235166d38161a28e04a8f71bc41cd4e39a80e15ac71c547996423c1c59154778a2e10f423a537f96062d445ab8aef06621c6c9bf5475a23a33742df518da31a1042a39c0f301e20fcca1dc2df00f138e638d8b2e93ff2d5458c8b5b166e12242b586750eda38e2256c4ad13fd507e5aa871b16b54636318918ca7c32c8458d8b09156a50ec591529fa7e22be46de8ab0a527025c75894189bcb0cc46f251bb8cea36c28c6c6070c0a07248dd8eb09af34a4c9f081fd274205eca378605074a20941d7817307624b442248d79082e0bec048846308ce01e416f862d283e46343738233253d463636e918d047d507e105941e9af318142058b7d106e005c6bc54718b8a3c62a37ceb1087a024a9f0d3e1082151ae32786510f9151a6a2b93a0a8cb3ac43025461931a2ef449f89d70fde2c548558b32a7c318c49f051c587ae4712a1fcaff15fa2c0c9238b00a84f0e141b553e1a5264e840e494570c0a145c21e9426a52750fc1fa93e12526207c41994612832105a9f0d46107ea50640fe946528d251ac9f0946f0c5e005aa37c44928b211e2a36c013003d51ae0fe943f28c251a41fa9419286e1b6c36e847908fa005c21f80770c1618142a583af1d220c943e45469a8ca511aa33c9bf12de1fa45ea8f52a8cb0fd4a0c844916fa005c00991ad08f226fc4b787211ea226145de8c0713ae1fa481d86db0dc2007c81e9463849a2e72a30d43f07ea07f4184840b06020bec305860502f60e940b983af0122209421f943708925184230807905be082ca3194592855518e36d941ea8c35184316944b96aa2d6ca258b37163226146038f36a8c31f2474893f894cf005c0098a6708f5517e9138824a8bb0674925545b969a2d546bd8b5aa8b31b8484054578186505aa1fc3f5287d515634a913b177a4fc4a29c9e923c5514679f8814a89f21d48f1544b9eae2d82a24c47908fa006c53354378982146c23e54358a361f221fbc07500ee0fda79ec4b9087611e20fec1fd25a20054a1a9449286e3cf2a24c6830d5a50ca79ed43503fa3cf4968801508164e841d2882502e60d1c17d830106121124a24944b253f457436e929f16c151361eb8ae8a53f2d345798b5b253e3d5a8aed3e9169a2bcc56e8f5f22b9512e00e8f4128964cdc373846d00f208b416f544b8db61f2428d84769e831ffc3f98f40a89350d49d083a5104a07f496880150816511e22493f8a88b0f5c4f1543583fa4b4400a8301061250d4341870f1d6250fea1f8604a8872c5c5a98b3516b250ec561544195aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19841f985d905be0c3444c8b0516ba2cd456187ed07fa2e3244cc89916062ccc56083c707fa27945dd48998fd227444eb89cf121a2f2c67b889915ea2be478a8ab0a81b51dc26284c10cc14f76323809728c930563238097233e181c28b8eb10efa37fa157c0fd0d5a1a840c48c1508e611c431886070c0a515c8c994b7055e2dfca68937f802605c4a648078855f18c430294b728ae0564a628eb10fb20264157807902fa0064159950307e60b7c18693dd26fe2c0c5a88b57078e50329bfc7e913ae4dfc5e583d72825540e1b783bf27ba4dfe9bf8b0316a22c545998b571e6e1c6ca29537f8fd2278c4e8890d26fe1c6c57f83371ef94dfe580833711330ff444c42af82b20abc0ce824306de4f74a818b0307fa4dfaa81d1b90fd2275c4e78bcb17160dec1fe8aff173a2c02a5bc631109e52dca80c77d10815346a6894ffa076005497491ad003e245449a92f8a9fb309c50354fb891242fc4e754f993ae2f2c6d054f7921a0cdc7bd54e789123682a07caf907fa464260ac63101fa1ab4350844929ce1814303851728ee515c26284c909821b6436886610332078c03c817d249639fc0948153056a02bc3ee8c15280a0e3c1a6836f077e53dca078b56a9ef1fa44f194ed13a2276c6398877102e186430d8e391a22009407188a710d6028c7c08a80a9eb046486a54e9a8122d4a60ac6a116fe53a42378607182a20a45d1870f29ea01e4a6494a2a9eb01cc0b894f381220aaaa78c0df1a2153be5818ad922b22d5aa76ca8914262c8ca75d2f915ed30565bf818910821e240098c14a9d351dc85994df00290abe758809900e605c4157820928dd52de75894b70c8a2102a73c6410fc618149a69476a9cb3ebc34a872f29bb4da410f54af9a22064c630549f86322b4a8a9c337124503f607e9069216a1314260863322a6181a6c5c11721a903f607e8d8b29ba527c412881f14ce0efc3288597019e52ec27889ef17a62d7aa4fd4dd01fa11ec23c83f500ea131426486050c1652ec92586230c5a207c32c814f170b2d7c5c28cf7166e2ca46e68ac48183030401f4d8b81fa527c318862f0c5a3ac43058d8d08f601d40be87e51b1536366c694aea9c736fc56054e1963e491c59054db82fa0a942a5860881fb03f4a6e8b5f0892536aa5fd4df09e22e8c387829b297d537e38683030e25537631894a90c0a181c26284c107ea19840df8a66a9b71fa44e88cb11c572d343368e2aa9b30a6ca6a8090a9af30d474a54d584ae0822a69c35715d93a560098e94a9a31e24a67cba301213a568d6801512de3a5400f54cd844e0822a65c0950f2237faa64c78905361c3aa29cbcb28a5531e43a8da8a98b210ca5b8604a98708cc1b454c18c5a16d2a5ec8590cca06fc0f1427b86d609ec1b754b98c5a1f92a50d4af294152de2a28eb0a96718cc3dfc62f002903f63df8e3101f952c61e683a097471a1c152870e81fb1efc07e94930dbe01d403b851708f252a430594bb20d23d6400c8ba30e220aac2cb832128d5529683484f11bfe527631986069bff05b40bb94a500f103f6a4e87bf0dd212e426484c5296252cc83483f50e0e165c6ff86330c0e066c061924b037e16dc0aa87e525c203f2a59d4b10f7e1ba426294b308da52dc2cb54b387ea41a2a58c7bf29621dac3c08ba30efe005481e903b1bda25baa58c7bf0dd2527496884c5031252c42368597297613dca5e94c10d0e1c2ca5994b904b201e418f830aa963112423d83f500ea1814305870d1eb219ac05794b0a96f18cca5b4bd597aa30b2a60c70f297a0a94a5f829b297246b2a5fc079055603c404854bd81f603cc03c8ffd138952ee30294ad0c1552e6009903d25d240ec828896f078e3faaa5bc60714ce1e3406194a59ffa023aa4ed4a5293952d6a2b836ea96701d423d859701f603c48dc94ab92d625a44e383fd171d527631894a8a50f2cd469f8b16a3730cbc94347bfa372527ca5584c5295e11ec03b83f50c1601d47ac801905621a24065949d0dbe062412c8bd9039618fca51881f0f621efaa58caa9146629c45a68b0716be2b745948337049a1fbc4e889d7139e32c44918bcb17161a642b78e17140a0dec107885f0a6a4ebaa57d3a10b2e52b60e59456a957527ca4e90b508ee11e430580751eb2030c2cb8d8b0b621f928dcd49d288d29360ab8a4d23712e365c68bbaa93f1814a5083f4a78f4a0c302949f278d52a685a8604a94f086c578549da93a529626284c127e5105632286470829528e009817ca7e718c49f952d1960a0ff496854a18c0a299ca4fc0971d611efe3df830aa93b42d423b86e900ea146c3058b7d233e18140be80130f0a0c843e4882b1b1545368a688171a7a349aa4dc62f0a9952667db89e713d226244d18695168a3d6c5a3423f868208faa4bc6cf0db611da418c8310a994ffe9ff8b30a92b0a843894e2b969a2d6c7158b60a9271b4c36f8476a84b2bcc1979424a9233e642db423f868e08faa47c64129122fa4700548d966a2bc40858ac2a9171df438754898c82396254fc341153d521ea1482a10e1e1c4c27b8790a90b073488e54818e3601baa39d2e1081d519e593856b166950ee3ec8343068a3c62a0ccaf902222ac2a09d41315d94f9e5a98b17166a3cdc5ac5375841202429b8cb27166a2bc46208ac2993f2c1457883c1193d4dbe879839aa5c3) (ReplayFast.packedGroup 6 0x546428d89c5122640e489f885728953cf61a0846d286d164e1a086a10d5a11cc3ee87f924f10a0623c80c5050213142c98f3d0b82547c85a92992952244c224946f27fa54be311953c9e7b1ab4537c473153d0a0623c80c50312165c79e80f3250629bca9790b50dd2014ca5490692a32188c31782812a7b271c4d8897f139a044475e4281868208a400a82a304ae0c841da8365050154be2cb8a6f01e603ec1a084c108da4fcca1bd27700f20ed414e89c494df3cf407980fb06821b8c2368a6e9e7b03cc07d834108e629be93b8079076a0a8414e929d28fd11e6062818914de54bc23c94371e7a54f436d86e12532244c1a091e72a76271481c878b29364e941519545876a0efca9b554398e651425b6cb6d1ea5550641587dcaa7f271c0488093011e535aa9ec0c5031229bca97891325321124a3793fd138954ee0bc86330c1154e60678d10aa5f03140c48a6f25320d0435086ad2a5e1b3c36b909500ea51a41df92991226479ca65953796c22d6c56e8b55283e1db49b35431a8620052a97c0c506820624537946f17b31a84a8c8bd8a7871df49e154cba072024ca5ec70d29be1e42a37c6310c09517678389e7132a2e72537c3410a2e0fd493b86ad076a324c54f817b0f1a0a8414e946e818b0314a998a6ea73b52ec2cb4a6f818a51742eb8597273a29bc36d94bc94df0314a2e85d70b2e4e7453794bda16a52ea537d4bd273a031437094cb169a2c1c5b08b5b15ba29bc57954cb818a51742eb859701e603ec941846d098252f489f87f32a5a532ca688f4b01224e92a2ec0c5273a11e436d83f5297a11245a68b0716c22d6c336872b066e5464100913aa73b0314a97945d10a64e72a9ac9031b0154ce429881e93ff27fc59455318fb21fe41b6552f818a1b5c36794bd2a5154b6a5d93a11d6254ae04b9456aa53536c5b05527a9be27cc6fa54db960e2d6c8ac8adca8bb031436a86cf0d5a1a84a5e909529b61b54a3b86a100ea517436a86d70fba1f84131527ba4f62b7aa92c72b154d548e8ac8ad2aa4323cca8dcb8b18bd541e5668a6f15c5532618c89b6a97b03140c491e6a8d30dbc1b4838901fd517630590691cfd479e3ef884d23cd3c9e59a8b1719d62d4a6c6cd0f18451e6e40b84b9878e0f5c56f42afa7ce04c640b88131a4e1c6c6438b0081fb023ca7f40c5855e2d7c157879b01fa031440f882509720efc22488551e4e11cc6c689ef0c0a3ac42a0945d02613c9ea3b951928f91e6e07e82af018a209425c86a108923c9c36994db08e62d7c41289f3093651744f783bf02632c1c5ad8b19166e2bcc24483310fd6326c81f89d7139e246c0678d0f179633dc2cb84b1095617645628131025a10a43cd8ecc9e4f207c41284b910aa1baa25cc3bf0892131425c84c108e21b6423786d113de541c5af87eb13b621dc4e78cf713a232dc5948aa914662c1c5ad8add166e080457990831a223a9418c840107fe0364106842921aa074c79385a6818b0abc07e80c5297a532436886d32a3651a4a5f54f9891253e2a8dc0fd29921b44a8d9520a9f353e43f75521818a03f4a6486d3055e1b44131cb0716aa2b741008337049a19d4131889aaa3f1764941551d831e10a2a64c0c5055e5322a34d4692325544ea898b5eaa3751dca8cc62d0c09545e38d87a0aa2b0efc067836eaa272aa45198b0716b64be45b0550d96b62d7c5aa940315b9542e96a8662aa0712b4a8452d3a5a62bb2a64cb0716be2d84a0f92c2a97f2b741268b5f16aa1fa433a89d704c72f2c13154bd818a025c7589068a0272c1c5b0941f23c50a6ea3e8b5e8403404c59440c5a97a03f43508201055e0314356829aa97b03f41008473233e031214dc9f329920a6aa35c6510c9e52f214dc9f317461c3c9d289c5297e0bdc14d859728d63dac0b88606a9931e049d254bd85961c3a8cfc6330c0e37fc0df87b121671ecc332420181fa031436886a128ee42cc38687130efe41a415240c5855e532407e86ad0d42543437594db08e6532ca688569297a18b43f287dd2a06080406280130b2e194ca854201869653fc102820117460bf416f919f00f2544607b9358a97b2164a5e85d90cbd27ce27b89f2aa1f0a949ba550d855e03f436c92d116be541655495048b0b13dc2c2550ba9be180c0d2807905360c7416f54bd90b2181c3328199297954261e59042a8bb18b42e0945ca9b751dc23a90b30e1a1c4ca6f80750032536c04b8790aa0f18b4a2e550594662c1c97c8b5aaa071f641a1834525c2540aa79d359072553261fb82af01fa1ab435094f308ea0fcc1fb94d1299653241a183452a070244a7f54c98fba53243f280f3232553ce157885929e55176303945d0b6d53ce07e86d907e60abc35093cf0c5a1f943ee8f4b065a0d14a5554cba9a218cca658606a9a313dc3178604a9934dd415282cf29e54dd6387912b26ea1e42157d21f055d52de303860b0c8a3ac2a06c3a1073606cc0b453dd87fa37928cfc05307220a0278acfa915b1305655f93e511e92e3633b903285831e94160879e91330e841ce82ed052d0abe157864701fa30549ee8095012e1ab4350919f0c0e145c0df81771bfe023c38488990fb220a49f186d91ecd226615786470c0e05b48cf851700f203f460a93dd1bfe1c243b581c7037e056404b86ad0d421f74970832d281a11c424d85691862)) (q (ReplayFast.packedGroup 6 0x40e08180c50312112411f8cd3279e0de420a929d1d064a643059069138e024404983ab0fd61c444e88791196220bc40f8e94a53b1124938851726424f3c5ea83292a7d1056669837903120314081823f279e112420a8e83104a4a64a9f441599a60de40c480c5020608fc9e7844913e6105494c94bd0e1a20bc413953e882b040c66983790312031411f93cf0892180c41283b7069254fa1bcc189018a040c11f93cf253a0de4a4985172532182c1d584150e210de694e8189018a040c11f93cf19a60a041bc53cfa072180c23c4379877e0de47419299138e260c4b5954912dd3a0e3ed86031d050de622493fb24e2180caa983bd054e1c241bc94a529054a7611f8103018a062477193cf2926145c94e4ee3868e3b8a9e7ccd3047e040c0628281031211249e793fb86520de29e7c44926ea180c1db834906f1334e11f8103018a062435086ad13e6334c36993cf24e2145c3188bd5a4e2180c23c89f3074e0ef415082a700f2068c4e28bd529050e9e1a483a70e77024439d53cfa79e18c49a3d4bd254b180caa983b699a71ab4350823f020603140c48cd3254a1b449a393cf868e0aa47778208a68f27cc9a393750a2e180ca3b83b707720d2415080790c5a5444a975375a53227129a3c6230efa191c3208329174627344e3896b136212243f489d7139e2f2c67b8da10f9e34fa952c10319a61a844f9823f018a062431894bd0c060edc23c87d92aa9334e350823f020603140c48cd30da218c493885170c0651dc23c955324e2180c1de82a10e1201e40d1946b0b2d49c630583ab0e25334e350823f020603140c486eb098a1304237932113e618c4a5e860319a611e61a3847899a755543ec83bd054201e40d088590cd12f560e780cc8653191c1a4817b225e520a11fc103018a06242248bc10c0a181c9a4954f0a2e13dc0bc82a1065208fca498bd5076a0d1c4e3809129ad2f56150817917822f7416c8bd526ea1a1c4e24bd582f249c43dad4d7207508fe1948281020603149a482a10c0e05e430284f7031211243728bd5076a339c11f87b505bd2f565e08bdd05b20de43438f651eda00521bcc9c7130625bc4b587eb04362f52194c2810206553c06293490542181c0bc860509ee2f040c486a10d5a1c3c3b583290da61b6466983b505be1f641a392d9061a0c74a3a89c7139226c44e687eb07ae12244eb89cf13b62f2c67b88770d963c4c1bc842099a7097c30284f70c0e05e49a482a10e1e44ac3b582b517820efc5ee94d9299a4dd481d9051006626c490587eb139a275c4e7848918ca2f2c67b8f130d86045c42d4329818a040c9a482a10d421c3c3568cd305be1ed417e832899a7040c062860509ee181c0bc934905421a84387912b0d5a2f045ee8cb52a8e334c368937510524f3a669c6a10e1e1bac20ac77d1389040e08180c5262203146698fe920d2555c1a381890f7e040c20a949300ee0a040628cd31fd255743055121969a2d545b68b60882b1054890828127f5334e0818415018a555c1a391211f6e0a040c494a92ab61b7c14e83b507d2334a081d121082a0314aab8189254a3fa48349347104a03140c482812242555c20a92a51fd2182c0b986e320d24d1c1f4807908da0eac1df84c9098a1e2c37284490032040c311862f0c5a005412b93bb061609fca0581e327fd4d1e1a3844916c24d1ca2883bf0f7f0ed415187bea68f279c4c48f56a54b0d1c224955b053a0ed41df83e9268e2d7a20ad557224203140c494b702f2517420a86df216a2df400a87850546095c190830a882b5174062955722420a040c486e909824a946cb94b702e60d1c22484150f0a0a8c1da83f9063e0c2c3e482032a814a96062834703125314aad87d7053a4a94aa2545d818a555c89081890dca18c4a2e53ffa7764f2c0a793ff164a538c59953ff8fd6274462593ff29c2338c55e9247157552665a88b5d16da2d229a3d42f13c64d1aa2ec34708921814a62955b09b61f5c14e82272a8e0ed412183bf07d250bca2e934728df5264a2851218d421ab4aab91210da6551406283470fba51bc7f495190fc955760b983f8aa8b0314318946f868e1814aad8eb1053a02649f15121818a1a84aab83470fba0624a379121104a0fa4a5c955aa2431a841a387dd0d5a5514890955b1fd241a4aae862f2861557612b87e50c7e3dbaaadc6050c0e145c0b98078a2430d1c14e9547076a090c1df945d0fd62d6c4eb8bcb224155663f589d118e63cf65798b551e7a2d82aa2c6a1068e1ab4375846f2ab23fa4305817300f20a74aa25559868e18143038eb102e6026403c825b2a8d51be062955705020624a3794b702e61a841a387dd0fc60794356868b0892145c75880790132148c15a829d2a8e4f8c1da824304be1b641df83e928ba1fac4eb89cf1a1e2f2c5c5941314fe0cbc632803706f608840db88cb206e100c447545d96a22d5ca2e8b5caaaf0314a3f8fe9253b4a6494e55558fba554e1a489c4aaa3553403c554f818a4d24aa6c3e9104944662bb9118aa972d445a28aeb15aa552610d8c64aa8f0a74104553d95ba2c6459b841d15894f465ad93d115b938be38d8e2f1e0d529e19791f884e709cc1855437a94e2b6a9fecfab13a13cf65ad859387ae3c1a23cc2a907790a0623c82810bae165c07980fb0312479ca8f80c50b26112479e90b508ee) (ReplayFast.packedGroup 6 0x54be27c84470e1a1524a5e551ba0720aa410484f70e1e0c1c3c852b984062d7c5b092b90d021a0c4e28c5d16aa19d4a0f899f1eba136c94c52b9872a2d7ca8d8af300de1adc11b8add0fd22d545ad876d0cea507c5198aa913a2275c639899f137a2f2c7198f071eba1be418a86c5032a141495c551b96aa2d6ca87cc5d18e6164aa7cc495088d536634186810fae50d404989bf0086023c04889b1003e16fca6c54e3a99a1bdaa70c6070c0a05cc2768078a9b348d49b154d796a6383c5ac54cd89b61812a62c17328b12dde5bb80928997199426586628407080c33f9425296e4e94319867f284a52dc51693a4a88f27c4a23823aa97f004c81d54b98ad6364aa5bc7812111529683085bea33b005c88e919ca84b13dc3bf870c84071b4436982032849528611c8a9ea92f13cc049549389e6005a75aceb5059551d664983bb06020ab2a35c86311c5509636886d3297e2f0436886d300de5464303906102e605e4a12834128d616fca37d4350fb951ae3eb86b7041608e4118807909d213b404889c71ea226c44b585cd049a31a491f54258c0e05e40b986d12a3241845e086d300de50942df945f8b6a51762e68122a84b1f5c3ec86b713e25164a1283b4a8b30b641fc54499306271c9e9896aa88f0b641dc54358d021a0c01f542587f65092a0ec01702f218329a6c7e126994ffe3c28840a7f70f5c57753ed8fc216fa9e7c7e913a22434583916d07394d2e5678b2f049a502294ad295165d4cae100953ca63f49dc1a09468a61f1f8495452a58db2543294ec24d15994a565a88c95164149c6a0486cb09122c42913c9e724033284a0e515d8ac2526a89ec9e711ee3a02890c2d506151ab654f8341059a1ab2840c3fd160934b600f8d2d137d3d6633a86c89ea3010c01f85b69d231b3c36d847c9d072b745aa8b07087f518c1d3cbcd18bd0ac657a8c5f159508fe3f4951b139d080e31694be831353e44e6406f80de006c21e843f040608fc0c48604847f209440f860b20d23a441d492268313080c0c491e7047d09ce6148ada847f09cc11f806f087a10fc081820303123a0c31184490c5a0ac4a2c89fe85630c7c21e801d00361b5c3c5860b1eb201cc158832b074d3a0e23585d729410c7e3178633002d0c7633a91a685032c8c5988dbf157d09ce037843d20d218bc00b843f0206062410191e70c5a182c0b9823f0c4609cc14086e113fd0a068f3862d0c461124840846513fd09ce224846b08c6119c03c86e7063a1e2c1408272847f080c42b881f00de080c11f843d0c661b6c367831f2892182a18fc5d7273908fe03786330c5e005c1018857087a182c0b9823f0312479c21f94df0d9e1b74224915d06820c7a101c06f087a080c3024de7a44e52d26c2d32b0cc1118616f934b0f821992101c06f087a006c10184610c1641a4a2f4bd98a262052230c63108c127ce4308ab490eb0ff457e446180de080c21e843f0206511c23284610c5a0a6a230c46b08ca10f4369951904c5080e037843d0c1605cc101887513e611845ec86e299e72b8c10d8acc99a72094233931e97b34c4410149f380de10f430581732aa2080a43ac4692aa1080e31882028f7f0f5c6f346ada4ee0ed2101c20300de10f421f8103089250ac037843d087e040c101878b0c1605cc834818908ca11a4375862f00f2005c18e827307522f62350c017074f09641854273853209cc16f423f85ee08fa1bcc53d0a961f22101c06f087a182c834820300de10f421f8103288d0c7e1da8281877e448211fc299060650d403c420382e61ab423480790c5e005c14c831f05be0ea4a5c87be820741a44f994df002d0316197913a80df040c0628281089208fc1bc83bf00de1814303947f2ab62f7426d85171d620eac1f482d9292e026410194a9285e1b84a3793e884071a849f6406f820654cc0628379047e3fa430583ab075205cc83483bf02060a040c4806f074e1f7c32280150f7e3614101854310ea3cac23d48759f6e50bc1df844910ea1b84236807905aa0c2c9f4876b28a2279c4c489950d2a28865d78ad290eb3cac23b47bf8d421f722a1c7df10963afa1d3c10306f208fc1df8449074e44841df86d72a6d13165978dbf15790e9e11f80c50502040c1bc8fe90c1605cc795949680df3fa494c8449137e260c4e483a70c822734262801f00de514438d88751ea10de611f8103018a0a040c4882506f251fcaad8347261d0de62248fe9253241a41bc86450c82150c1a392010029150e4df898313922734262801f0e3601bc94a8f5080df26fc00f871b0dae01bc4b544c58d9e1b6c425896f13623c84390841589121dac67943a79fd24dd21bccfe920d24dd41a387be847f040c062818906f208fc5e086050c0e4d245ee817905b20e9c3ef883f10861c1c74843a78a2e525c27b89c50d0e543a11fc1032a66062406293cf047e0de408191e7031203149e79375082a062406293cf0502150c3018e8307ea42d42628597074e068c8b587dc882b062406293cf02060a0435086d513e649c4a3b83a70c0632d43fb913d22d508fe1bc8103018a1b3c36d90b50c160eac388877d047d0de608180c503123b8c1bc841517824d2404880930542339c8f38790882b062408191e70312031477192a526e90de60c480c51dc6040c11f87df1096288211fc1030d9e031436d90b526e9))) (q (q (ReplayFast.packedGroup 6 0x2d2433686052b0a136c59986f7275a33aaacec2990769566e480837aab33208c9cdc069103e32bc756819d2735565e2b384cb0cbe06fc2f181e2ab2b37143c08f869fbb32c465b8fdd1245564e00c80fe8d131a24ac8c3490fb9563e46f82eaab1b15943e44d7185d635c2ac5c3531a2156261e08420ab0f2be41988ae4ab0b546485a9132a093029404f90491519560e2448f74ab030e14560557f8a6a14ac967557d9b561f3c6be557b9bba08546aa8fdb10f20d4c2c655418e8601bcaa0557984aa2812ab2c7452ac955de1f1823306820da2abac5190c0955cea7089bea40f2a248214ce38e421cd44088a9914462c4459084570c36338c5cf887d1292012490355718f72371433281990c0d55be303860509e21e342cd54258d0e509400a87811745467e03b860710d2467ca2b92ee844f089c14f82deaadb321c4b4479396962c5c3c98b26aad70684332556989e240e2ab3d2cd09e21c4a966c341259a01e2aa0c5652a8155961f18323054208cc16f556393de208a7b2c687068e3d92a7cc68509f253e2a0ad3d301f65052ab0c0a10146109aa0bc60710d231fc2cd8dff282d557e009903caab3149c361555793de2092aaad277068255261db83b502e65522aa9c1af084d28c63428a30aaa32c9c22c81fd2a9f144c34a5549854201e2aa0c74312b902764ed887713a231cc1ed809d102d51f601d80390d912576278852086270c4c4ae4ddd87be37726f9c4491be601ba551c2cd15454f3e08385b6a3d7186c8f58816a78f116439a8694a6af21543ab408b996231cc045532f8baa4f1c2ca503b837e2e0e0cc81e28b63267ca668bee840736a4a0940d780ee4d5a016cb5f0b623c8c016867f0e8e080c35b8b07041655149978af2805b40ec5ad8b5f0b622d543b68675005a1b6406b8b830e2e51f4a8c95410fd12e0e5af8825077e2e0a63fc0f30b352e0e583833728fa18b49e7860681af00b436c903b16be51f42d8820318f605cc63f402da0762d6c5aa876d16be2b7418c80d7005a40ec5ad876d15ba0c64aa48b070dd6128c33a8b5f14e22aa42d88825077e27bc27f87e913ae276c4de8bcb10ee397c9d58e0f1f72149c2ab84011705552681d8b5b16be080c016c7170059035e81d8b5b15ba0c645af86eb09462d5433a876d14e228cc55485b115e61fb44eb89db137a2f2c43b8e5f0f42383c5ce850d0a4e1c5c38f8203104a2c1c1df930b0662420c8608435207e10042ab80d71651551683182d90e8e19fc11889ef09e24baaaa0c4db244f489c4e85513866e37946c081b101722dd29e7c159279d40ee2d887511b5916c681d85b12a2554fe64d89a0aa1b186c30c8d54a6cf0f1c9b354fb846e19fc7f986b6a92f1aac3a49272a90703d41b853d58cee1b0a25fc5bf097e16e2053ccb718e636a40538c0c9c8b12247228f12a7a703ec2cd511f90da253488f51a5837246929afc3cd06620e6a9a3c893231f19e48c752a58a26540a8d2c1af026d447e25884b30a12156281dc5b10da62c1c56e823f16bd3c8e354806e8b63080c2d88749227240ec0b9834124ee3c8c1dd503ba076080a2d8d11f254a469488f82030d561aa434f86eb0b621d9428c9519053516c642c834100ee01cc9ab83e305a22a7c1c28bd5076a0eec07f8179082e1f7404c87e50ad24d7c2d88594a44f267c37b51a5a23e489caac8b5716ba2d449fd8f06a23f080c35586d30ea61d8481d8a9f24f203d41c9503b8e2e2d7c5b0944515e53aee3eb863106bd3ad62448d3f0d9215ac94e482b881a102c00993468f832f0404946a1849a0e021bcc32f2375072e36886d3040601bc35b81cb04620de4205840d0d421ef6a418bc08d432df40c4437980de1adc0e5823104720d04368820306f249dc3e087bd0a421a843ee882b0c0d1a8693b84e9046205ec0bc83ab0d411f0610187c1077a3ad428a860a8f8305ec0bc83ab16fa1a8636886d304b206243c28091061613b43e0911e8313005c81d903d223a26fc4d880430cea30c40c44379868251d41da817b02e60ab45be807901221f7427684470fc6127a0e5c06f0d6e1b4c10189f1039608ec1a383790d4251640b993d507791a8611d801913e21a8420583a5268e0c948d287830a721f22350c3470abb53141de4379868e4f4c2ae41cb8da627c410586d104060b4c16c822f17aa09645be9347288e39f41bc81cb105e0c2c3509051235a3aec1eb953ea68f0fec205840d268d2df6a4b8b7ca68f4d1c81d437993e22f54a2383b51cfa072c3ec862306f2190475f883d2076005c9b1876b0fde53ec4d852b78c8a4ada9e9d3d5076915761a383bb076a05cc205942d00f20c943c1855d0f914d1e81e93d320a139f61da87d906bd080e03782031cfa19fc35b8913103e4d1ca97950d20c60fac03c84f12532532aa86c2d920c54d1e33f86d30f6227c43874e7d840601bc9a38e7d0d021a0c4e2950d0db2207c5e086230c5a4de44ff4e7d96be080c03786b70416244c73e8af2aa1b4d1ca86553f98ca260a9a3d31104054ae607583929abf0d1c1de830b02f200525eac3491abd1a8611d82d313e2511c0bc86a0840701bc10192b90cfe4d1ca9789c5178216145ea942903a24e92a9bd277076d4d1e33f834720720aa4a8d84f109ee1c3c11780790f2205cca14847897ab1614a5e84f90c0613c423c8bd5268d) (ReplayFast.packedGroup 6 0x19b45af8a7114662cdc100942b0fd2116422889d113ae273c4a7899f12462f2c67b8f5d03d60cfc60f8f9309c538ae7628b4d16b62d5438c83e70682314c105917c8a432d543b6871914e22aa4251806f1c3e2ca42908af30fda491c8ab89d7139e116422889bd17962e2c3d08e0f062224be2938557128e24bc4478d75092114865aa876d2aae158c2908b8589b654fc82e495d805a2d3433680bb16be29c455484e70dc6257438b8b8103062e1457987ed13a232c46f98e1f165250ec19a8f72970b139c01680bb0dc62d7c4ae8b810e2e2d3433686e51e4a50543f78c5313a2082c6588b851be638aa4aec06f1c3e2574594955715e656a4562959501be2c1c1e08bd2ab532d6c037895d2aae2bcc3f689db10ee273c5c589d1196e32c470f8b29169a29c45198aa902525654583833107823fdc9868bd301b250ec3968b9f118635bc6c095a78356076aa5dc823103e0f9c4f7851f0a3252ec2cd559580de2574991557b82e6181aa1dc66d287551865d48822a877300c86c8694a84b10147205417a0ce4e82a06c2a117a907fe17f81ff04b94fe60bd8092a7df03dc2cb4f5197022092792cf251ea145f613a801902f645425c2c0752aae2e14311886922fa0d141a19222a2fb21a403a955707de0da41b7827701de066c91186090d0e1c141044f51970201bc7a888249e4b178c1c280f503c23c927a8d2dd13de20744aec56312b938ae2e4862d1ba6181ca8c94f909e227bcaab874f17021e340b8836f04523d42384c9f52691139e5af87e901762d6c0168b4d16c21cac3368a33155217ac4e88cb11c5632448be834d09ce2d840168b4d01762d6c4e88cb1192219b43958a3315521b8c372825f10b21c245948201278e46d29cdcd55173e25dc43e8629009a46928dacc73102a37e449183d9110e07ac467821e89cf00b45a6866d13a232c45b080bb16b63244715872b14662aa42f584e722fb2bcc10e8c73102a204c1ef834f0a1e46d482144e7805a02ec371862d169a2d845ad8c730e561b9442c91e30e12139c583435386a61a624bac6610982387a30fc06512ea187a866c2a904111c262ea951f0b2e165407d84c1227d139e5e083410b921c2430384e702e649dc13a4edd833e06841b54dd38fb23b74a1d486f9562321c56147b784ea4f241b74709846608a4a7091c889cf158c32f40bb8176139c3db88552735139e27386df16321c245af8b290c4618b459b87ef1ba642a2273c02d16be02ec56e8b4d0fde139c4e845879d5a207a273d35715e6215465b8a4124ba2c1a05dc0bb0e121b7c58c862d166e2d7c5b08623005a2d343368ebd0fd227444e78cb119ee37cc69f87d30402139c57983d72219139e59b951f22f902ee05d8b0716c200b43748709169a19b45af92010fde0f1c4f389d113ae273c4ec8817102a32c45e58cf70e6e37cc3168e1f166e2c1c5388a33155217ac594820109cd02ee01686e90e122d343368b5f24021fbc4f389d1196237cc5af87ef139e33dc4e88b611c3e18bc31993a50c5a2cdc56e8623169a19b459482011ff6169c24680bb2a82161c93b93f88b0f2d3465893c7196e312c56e8a7114662aa457993ef10de161c86640bb969a19b465893c714e228cc5548f5f1bf2248c05d90daa7f30d04aa082a707764b3430181732b294e462ee92829fd735246aa44e78cda248c19e833f19624f1c30d8d55128250345cd8f5309cd35267ed939117352e563a195688e1300b45a6866d0e1235249fc8b07077e2d7ca0b8af306623fac3f5903f15ba27440678cb1196e37cc986859b15e61fac4e886df16322ca47188b07066229c45198aa916aa248c2c18b94a82f4d5c384540d88a21604491833f067a2e6a9fcd3110e111ede3db8822a65f317c56e4d49a2161c223dbc7b710492f7648987b724b91c260168b4d16be2d8490089e71a920efc6c78b5517ba0fdc99783f3102a1c5c434860500de4d54a0b859b18fe1dac384870706ce27141048243170d467e1a3954697bb2d841df8d8f16aa2f7416e934897bb2d841df8d8f16aa21a45e089c505521a1c5ee94250e1e05e43d887b3077a070c3324d49a402279c5b0802d1a922c1c8f187171ebe4cbc037919f2add4cbe0168b4d16c248044f38b0723c61cdc39a83c7121e19b45af8a7114662aa42f58b291bf2355444388b5119e4cbc3748b1904be115c6c887e913a2273c62593f92af6087a9fcc005067a07a4a06532f8dbe08fc56e4d49805a48044f389a116c217ac1ca95a91ebe569c5bc8af306824cbc3db87b92312352459486070c0a05e428c807905b60dbc07c91be9a932d847af8815032a0f645a6866d16be28cc55486191aaa237c4a08d4927f14cbe01695a72402279c5b08f5f102a06541ec8b7915e62684037932f2b554a8e0f492a2a65f15fc0168b4d0cda28cc55485eb265e410c58c91330a1e142ca308daaab57569c5b08395169a19b45198aa90bd62ca430c8d5511be2504ad593f996aa2d343368b5f15ba1fbc9fc89d717964eaaad5cb2916c23d7c5a68b5f1a931b7c6a48b18a7f32d8430c8b551ebe2d343368b5f0fde4fe44e884510b02270c62981eb052a1be437d877709c556a65e08869138a0aa41a38ee3077607240b98dc52849569e5b08b5f1ebe34aaad2c347077555ae3dc956b195d568e18083b6ab430cc443c559f962a)) (q (ReplayFast.packedGroup 6 0xb42738b5d169219b4205840d297e1e0c92395a9256e2ccc3eb87d904ee2c942b58b7f07620cbc5778bc10c0e18145be8173074a13a485980790dd208b413a43b196a21c8489d845721662c5213bc02d08161034a5f870907620cbc5778bc10c0e18145be8173074a13a403c822d06d24c5413b9546876300b4205840d297e2f04303860516fa05cc1d283b109d201e45e7822d27c6551c13b8368979f2d745a48b510e422bbc9fd949914d61124850470989ee1c22273c02d09ce18c401688471c8d29663a08d9685df19b4177495d866e0f346ef44e783fa2d745818b490cda00b4318884f2b522ccc2738b250ad62964177c84112ba1df44c982ef16a129661e383fb066e2274487936089cf00b4427863103fa2d745a4860724aa139c3028b51216a1c84acf876b10820724a0a495d90821dac67086c5162a093436f8ad88f271f8c76d4725878e31cc48691e307361c5c82c44e78efa210441d942b0fae3714387870d28522574273452196422cbc3f48bcf15fd11864e78b8b13ae2f2c4e8824d066e2962177c5b10ed621020fec5211f6e00b492395a908c207f43f489d7139e2f2c85995b883fb00b492381fd21661ba20fec793005a390492382ef17ba11841a695a90a423edc2f5825f0dbe1fa44e88c7303fa275c6878cb119c6396c5178b270e4a2c5a72dcc731962363c3908d631ea6493c4154ce3a0922a12415c50f05860654821858123691e4e0168e41248e0bbc5ee84612b5214847db8795168a2a645118b21165e1fa45a9856b13a2275c4e78cb1179633dc9e38c1f0f2642cc58847938ad6122472484571a961b24179877b295e1cdc72d446185de491c720802d0c62181c92a951f0c0a05e40b986e903c619943dc87b30a2a210493b8079076208cc2304641802a005c4b742ef805a491c85982ef005a491cad48e410a423edc3ca85eb0dd2097c32093170fd21e4c4eb89cf179656e23c9c7e913a231cc3c98b171ad62b823c9c7e913a231cc0fe8cb1105628bc5528b270e4b1e4c59a955108ae15ac39294af0c3d20ae6d58f531b1e358c6688457032a0b0c90346419f6e2d145758a9914462c845888b2f0fd2364422b856b091227444eb821d252a52bc6588c4b1a1e352c86e8ce30c3d0bbe016863105de1b7c3f589d7179600b492386412b3239041ca85211f6e20ac3b5954b24562882177c02d248e1904acc85211f6e18c430290b522320bbc3f4511996a62bac1eb91f485df0bbc5a5911915e10bbe4e88c731c8214847db82ef15d20f5c5bc871700de47d6197910c85df276c43b82ef13a134f669e8f531b1e1c846b180290a1e0efc0ca82c3076a355414689410df247d437d4e7dab622c3a52dc01b09f90bbe6398cb1005a3d4c69e80290a1e31cc69e8d8f1962358c1618195077e1c844cf83950b62181426d86fb051a07a417782951cfa239c1fd9561111520aeaa587eb139e2e2c4eb8bcb13a20e547db882b24562b4c5968ae9065e296a915d22b0fd6273c5c589d717962744add860509b61fac4e8899f18e632c47db93f51b1e1c846b185b11ad600a428781950df60b0c3bc8a7d254548ae3f589cf1716275c5e589d118e648ac6398d3d2b772bc459a8adb065e297aaa5cb5315d60f5caa5482b8fc63b6c964882aab7333dc5878b1f165a12242b594b92b6f1b241bb8878a2331fac4e78b8b13ae2f2c4e88c731ad628bc5368aa5162e2cd47248489065e35d478687770d92248c5b88253223107f669e8b27162e115c0fe55b5924615d42bb8b74a45748ac5a54e41805a491c72095b38c62391aad8cb1f21522cb2ad7cb0916162b842b595a0ab5b2be457a93f11a7d56ae5878ce11659565e58d8e49161153de04b80990f06103c4204e41a48e00b472090b38c62132c30381992b2d390601692472b5242cc31885211f6e1fa44e889d7139e2f2c5c58cf729ee2d2c5828b27162e2cd42b58c1f1c921dac72054f7805a18c4303852121661fa44e881591f6e32c4ad583c729ed56ae57e8aff15ea2bdc3908d4aab5318c45eb87e31eba5654a4792b70f0a17248ce50b3805a18c4923860724aa181485a859b28ae07240df90b3108139065528a6d145e21041fd8e408c8319043f18f5d256e0d7c3c29595291e170c8ce55958c8207340e494a50c1935de2b58d76a213317c5694e41866e442472054a58fc612fca52557188163d94048553f93a231cc8f189d118e62de456f542b8c0e05b4533ca67282b5054303517d8026005c8be5415a8ae166a4aec07500ee2572273c4f909cd040e34284f902053a260bd8e8917a94b9e318883aa5c71c3c3ed83bca48f213c016517daada27227b9c7d901ea509a7aec6411c0125769e1895d00f13c9611f8acc89cf20dc2734e2b881a50b400b801313952e1608e803e92bb1f5c27892e2925f0efc40b91ac8a4300b4318884f2a8255c4427877d0c6220ec3eb884125ce50a438784f909cf181c6ff83b1081d0b965e589bd0eea281417287a089c70a84a068b99138902ee06c90d8805b00b45a680bb16b62d7c5388aa909ce1b8c25186e512ba2d5438c876d0a42138c57987ed248e455c4eb89cf0a1226f45e58b8b0f42383c188842d125d138e5aa8b5b169a2d7c2718e1f0892491a271cb5b16aa1db45a6866d16be17ac7158b0709c62e14a8c44e396522d345ad8b550e32) (ReplayFast.packedGroup 6 0xa947918189005a326c9ca80cb0fae1f643f1903d2872296c93040cb897a3c8c0c482a519364e54a0a876b0db2032c5ac8a2f14da2a945828b1716a62c9c91a86750fd22cd44e889d7139e267c4de8bcb20de383c23f84830b7e181426d860719a21bf4925871f0526060c7f540cb897a3c8c0c482a519364e5436c82030fba032c81e9261046e0d0c1a286b70a421e3c24f8e7e8a4315242a284470125032e0168189054a326c9ca82030fba12f436c80ca87631c6c668420383120a9425e86d91936536472d903d0d021f6c3358f23282a148410186050a8a0ec2101c7e913a2275c6398d7717961c6c1014e5ba5ea031c6a385be993712f436c82a5031200b464d8b59162e2d4c98687e31cb54c365ac8b530eda19d458b92350fd22cd44eb8bcb0d8611fc2df94890b9a491e7cc8606993712f436c82a51e4606240168c9b0fae1f8c81e9261046e1adc38b92c294b708dc35b86050a32181c9238a5b1bcd49863f489d113ae2f2c0539412a48f08dc35b86050c0e13a4a2b876505ba0dba64dc02d108623fc64d500b93ce478a64dc4bd0db200b4a08900b1e460fec15281890fba103c065849f207a326c11b8343068a1adc73fc091088e13b43b280731cfe181a065c6050c0e4184a5280cb28ba5222805c4bd07f60a940c494d91a8e031c2df903d193623fc34087db0c0a0ec627e83f70761326e64d93d7121e402c674503d96022bd457c923515fd0a9601692470f121dac25e867f054a307479192610fc640f495188950d6e0b34117930ca07b005c9748013002a4d8c81e8935122a1fa419b824d08c22e3c4eb89cf0cf2101c2048bcb17161b2c6c5837ea4c300b49238789097a062460e8f2326fe4982951d1390e024a8a9bfc67f0fba22543a58fef059a07ec986cb99011e05dc30352e5802653fa930c013002e53fa923c4bd054a498492392d0a4c33c8c04a82750e962252923c02d097a307479192470fb2498438b86ab2272181ca2b819d06de4a56a9f87eaa4c319fc386827509e213e45d18606a48f00b425e867f03120a94791884307f60bbc38b924710d21f74303832d01963d2ca5552478fd627444ed8c7310ee478c5808ac915be0f5c7dc42a5897a1b640c492470cfe3c8c01685eb1eb621a4a68849b24c24a545ac8b17164e2cd43f484890ad6275c4e79353137a2e2c67b928703720a949728789235a225644a8604854b21a4302860709e2225403c817105494b965828aa514da210c1fd82ef0e2e3e2412a87c71c354a8e0b68608a52b00b425e867f1e463d6c36c88690312491ca68849b24c2181430384f1112a01e40c18171054a4a543c494fea52b1b6494a8842854b19fc3ec94ff012208ac15294d4a52b1fa44eb8d0f19c6276c43b89cf19ee26f44e88c7318960fec177871723c6282c5258b0115ea2bdc57c93f125d256b46be94b905c206e43e392bf126149863f195190b7e522444a87dd01925172923cf23218248ac37547ad892a1eb2063c0c70c0d0abe4e889d718e62f2c157522baade3d6e11a8fee9cb748d459a42758cfe09d25d1cba326fe0242668c6751eb525d65988b4f1cb62b5a0fec7e903fa273a458c3c1207d1b96a178d2a897b1fa425e8b4b0cda00b44ba8b27160a2a945368a2f03122d64372825f0dc617ac4e889d7139e276c6588c4b196e2f2c5c58cf710ee22c459a95510ad6307c19b83fd19a2446619b92e499a347b40048451192a5394986861e9163273c5c589d717961f8c2e494890b7211fc08386c30ed6210c1fd88b0897b00b44ba81890dca097c2f584bd0fc61fb48db89d118e632c466844bd92ea0624372825f097a44643f45207838607340aa511993a244648dbca1f152a2d1c97c8afca23331cc65885eb19a319b466891b718e642845808b7b223146de6bb91b58e56478a88cc66d18e632c45808a8124d2324440a882b141912f60c486e3005a172425f9489097a42ce30392610cc142864098817078e49a283dc013002a46dc4b74d77a80e454a4bac1890dc6181c2ea8a67037e25d2392cc73133e205469386f70eda478c58041fd960a2c9c6bb8b3483971f8c9644189805a18c401681fd0312072c58181fd0da22c543698ad9005a1c944238a592b522d44599867520911c960e58b0303fa1b4458a86d315b200b45ae92472b522ccc24483371d76317c1fe866b0cea24045a8877d0e4941661268675138641ea824c4891d77317c5e68da0839700b431881ca89cf1d446cb41cb83fa072c27347c19782023a0e5c02d031341646cb802d20b2412436886d303961a0c75d87c11782102c2068188a0b355ec3b047c18d021a0c3e050498cfe1df439f870f05424d22273c02d0c6200b4273924710821ecc42087830f0a3ad63038665179f06fc0cc94a289cf00b40fe924709ce2f3a72dc67508c12f3e79186a32b520fec36886d30bd61fa44eb89cf1a1e2f2c5c58cf70562464467186070392103c1708bcf0cea2f74675947d1d6a52e43bb81b91c3539063d987850cca377e0e1840e9a7b13a403c4bdd95ee4a747c44bcf8a422b543e88b8e93e74a744f946a38efa1cfc17744e783fa3c8c1af43b18d4652d4303435f8c0e166c0e4945685df19fca1482758e1e408c35b41fd805a139c98b802d0c6207f40168b5d169209d41af8e6f109e0bba13bccb118e6267c69e427583fa)))) (q (q (q (ReplayFast.packedGroup 6 0x25fe58394d9169913265948b3712b22b1206bc0c701ae13243dccf2302411c1e3418f488993035c26487b90e0d1fde3ef897e8f73031c1c38a088e0f031c26480d704c6476406386e12952031c37087b927a61c1c63f89c51e961fdc2ca47079462396c24f44c981ae031c13186e71dba1c1c26491d98ebe3816037812092ff55147d144c98fbe3d2c090844900de11b423184c90e2e1da416e82db149a38144e6896f12d625fc4b4866d0d2a044419b824d23b2261276ec0d704c63b74a104f418eda2d5276ec2630dce031c76e806f08da118c3b482dd05b638144e283431e961fe49394edd818e04862eb859481af035c06387df04c6551c06b80c70fbe048436a8f230cfe52648f3884d10761e243c3849f146251ca691c01528d9035e06b80c702421b5c1318a499d062d6a4bac6d50fe61fdc302865f0ffb14e428a856881af031c09086d501ae19fc3f0946f10d24b843ee85d3271e348c9f640d7818e098c09086d70daa3c8c06b87fd22724cac13ac3890bca03d40f093b481af031c33f86d70daa015479187d90ff21fdc43480d7292e1adc11892eb09ee13c413a8079012a024476e80ef02e24a1409280cc8ffb19fc35b952f047208c497584f704ea395c04842758f2209d2090d4ab02421c1e06387e104c61c1c370870ba8de1ff47d18c9b1c0256548f8830923391c1e06387e104c61b9c2e784bf1cb2374c3028497092a457c3ee87ff08221a1c4ba8f40882303045244121818e0484370949929550cae22b8b18824352ac13194210dce031c3f085cf0b6a125424b8dd3097e4d347a587dd0c0a048412c80c10e0e1c2c208830b065654fe16982d506dd52ae13180c70bd652ac5828a2f154a2d645a58b27166a19b45b087df109a20ec3b584bd162e1b8456d83a7874e2eba25ec56b08ae392494589930e5e1cb425e54ab84c652acaa5953f1699552e06387df2a8f479c4269545907650448d8553fa956098c063953f0dc2512e5948b1908ae512aa9fc263284252ae063826329562d1c58f8afd165a15ac5a691e707f60f1c19b8fa915a61b841c38b0f18022ff62448abb02222ff2a91cb4729cb548c57e54ab818e098c33694ab0dc20e1ca7287df23ce2134600883b0ed61e2420781a729f21caca29944f29ff2be49478af4a89f1caca278a0f149e2a14585815f078e26de18b89b6a89f1caca2754538e562bdca299596a9f32c04598940727ca2afc47a8d7712bd539606394ab0dc2098c58394d996b61cac594944f163152d62788604a957098c06386e7294a1f7c8f3884d10761e2420781c3099543968728812a94b098ca94464180261902a2ec72b1f65513ea278e7a84c7031c367826319fe2c1c36d8b190dba526459b8489169a19b475d8adca337412459a4a4d81f20e242ef8a4c9c833f3c4c94cd5866e466a0fbc45706d60da4067820b19a901060fb804084c7098c42b80c68f7351749a14263818e098c2eb865f0b2a1ee403744bd989612f46e14263818e1b3c7208fb70dba1b6c13187e1255211fca5294ab160a3aec56d54ab96322d347db94b508ae52aaa5acaff1d762b52a55cf53130a301c70b54a595ee3aec566495d95ee2c8458f8acd15c61c844ae54a38036048a25ec4bd0b1952663f094898b9651be2da945da0c21812824cb05162e412456d4e41818e212c3ef883b1f46212c72053d7a8ba15ac9eb93f0a8bb226c3ea8bcb1212338415853d7961241245664f1589121c84953415f866e19b42b5889b0faa44ec5e5845908a21b0c3628ee5091e09545e8815f16e1326e3f1946e8c3f1d6c40f435f86be210225ec1930c3d10fe8138da0818f062406393d719362d5c5a884bd087e1b6458a8f1516ae2d445ae871b0eda19d4a2e546f90762f5c97a91b0a8bb2c0c8f189e92883268c37b942b89b6546278acb5d0e361db433a8b3319d6264c4cf94e2887f031c56c818916ae326c581843f16a1326e9eb8f23018e2c0c0c48b570cfe50ac3a386b72a8a2bbc1e08c9b1e2950ae9eb8f23018e00b4a1587870f1252fc43486070c0a05dc0b684f1138e01e41178feea857031c5ae93d70cfe2c0c016886916fe181c302815909e24df438b942a8177038405d4edb8fc6504476d5173822e03648b9542b9bfe2e8ca5f53f5921e0e729ebc4bd27ad3ece8f18fb313cd4f5e0638b4903122d5c5ae872b1606181c0ac937d866e0f1c8f183fd26f93fe67fc8b32a6ff0c443ba89b6a61b317c56b526198be2b52925cc7b104a1adc16c83f09ef72cbc5dd8abc9eb7237c4654d9d87fa367273fc48f1c1d396e04b801b09e605f43064e4785b237660ce807899371d1c33f8f5b0d6e08dc8318a5b87e223960ce8606818f031c25ec02d054b21247234121897e0a94090911c8763108421182e303522392152d4f9007e12fa101c50f2a9d032e3368ae8818f062415280cb0dd6128c0638b59145e29b45528b0515b62d4c3b6867506321fac4eb89db137a2f2c43b8e5f0f42383c9d5850d0e3e149c2ab89471292223c5cf84010319031e25e818901961bac152802d0406296c1d887e3018d25d61fb84fc8407062406582a504061fac4e8890d0c0e05641e391b91ef50ec63f489d112ea267c30284db07625102063c5c9097e374c063946e94b72c045648aff0eda1fa418c8dd884072c045648aff29022b7a065c4bd0db2) (ReplayFast.packedGroup 6 0x3e761c490989e034afc1d84435909623fc7d143f787ee10d45fe8b60886b0fdc59a843516c11efe2b5866d213d10d61fb8b4b164e2c1406387df109a20142f28f9d15850fde1fb8bfd0fc24aa42e585b90f7e10d45a64bfd8fc22eae2e585b917564aa23dfcbab160d10d61fb87e10b9616e408384350f7e21345ad872b23c60cdca9a89e68f7f0fdc3f085cb18dd0fde3df83f7165a15ac7808afd066e21d45fe4f019e0221345a64f01886a2d1c063880d15fa539419b887507160e1c55d8ae91776240c90a43f78f7e10d406383f724d22c1c57c87df109a20ec3b5928f15ea33562f08c0b92ba2c1a512d1e313c2242c1e383fd26fa0e6c0598a2487ef0fdc21a8c0b109a5362605c3f70f7e10d40638cd50bca302a66ac66d29f233543ef91e710761dac184944f034e103a1fbc3f7086a031c780884d2a523f56302860707ea4eec2f0804f1dd6197426c4f0187ee17843df8435018e302e406838b0712132ca9487df10761dac6054d99866e3662637c0c710090fde2f080c707ee2cdc4aec7df109a20121fbc66d0bc21efc21a80c707ee31bc42687f512ba3124a944c6f8cda1efc21a80c718de0e1c40287df2a5131be4ae87df10090fde2f087bf086a031c406884d12ba0fdc405495d8ad646e444e89e723c61cac5ad47bf886a031c57b8b1f164619b43958b29078e1f7c426883b102a1dac4f389e928a626244ca89bd0bc21a54361879f089211fc2a784ce886b215c06384350fc22ed221acf0112ba10d457e93f10cda31bc2f28389071637cc56f91b915921efc57a4c6f95f22ac46378af51a3b17846f94c6f88ae122420e88f51592257c1c38c4b19122b7a21acf0112ba10d459683fd066e15ac5fe8c6f071637cc5698b0f09123aec7db8cff169931be596856b17fa2aec0888bbb120e22f42d584891be62c3a5fec5e10bca2ff458744359e02257468e8c6f1be62c2c21a8b3698df19b44ae8857018e15ac7ea8389071646e44918901132637cc63782b09fab19b40638e9b19aa37ce42b91409a3b19b4780895d018e17842f28fd51a3a335421ac3fd066e115c5468a170cda33fc5f38b2f0ed644a47a98df3254e44ec4c28387086a121c6038b8b12162b944bf86c49fab215c2f085e521de19b466a8f9da3ce0fec19b856b0cda4a224aecaf710ae031c87f8fd515ee43fc42b895d1f3a45062b3865e92bb0e241c5895d19fe2ca287fc5e10b9617947cec5eb1f393c0642b80c7101a172c7808af715fa4fc442b880d0bc22bd42e58af90bca2ac402984890cda044447a841d22c6257c5648f67848632c47b38286a1df0cdc8774cd584022c6459b8ac509123352877c66d15662adc2b5909fa04e31ba780c0c710ae20342f285cb0bc217ac7ce8f011a3e2aec58783fd0ad6044419b91989e0317ac0638857101a17842e585e51f3a215c40685e51e02201c1fbc7d907ee181a780c857101a17942e591b91e022bcc1e3866d158a037c1ab88f3040221e2780c8571e013e765098a89163e2ad41fe8b09163619b41e38337177624046588c73121a36ac643905721fe0e727b3c20b18093d268d38b7a9c8f0cdc8bc8c5e96db115c5b643f781fe0dac1b683f71c8d31be2b5866d11362ef422b8e49276e1a543b592b081ff030c0cd80fe97930e2c4054a67865a1f4c5e4836a91cb19b422b8c9e89972b5c5808b4715da31bc98640d795d21c6457540c7818e035c26588531046207c4728c7a8c3f208c30f89ee8997031c06b8a6710a6208c40f956b05ba371c1f88763033a0684304866509ee132c2b44c9fa1de1622641caf316322b741008c8294cf035c06384bd90a6208c40f957513dd098e428875681af098c06384bd14ce035c4268c9f0fed37ce9a58bcd2321327e0638f230dae479c3ef884d10761e1c33f83090daa103c95181c30d6e27c438984f11ecd27964f2923c94cf031c25e86d7294912fe33a8eb6897b031c06b8263097e1b8464f8263018e12fc370952304c6035c06384bf0dc212f42ed866d14ce1cac8dc927b2452478c1e389e7131237cc6ddc599019e29aa533cb0115ae2bb45339002897f12f425f80c694cf1c5c037859492ff0ff4a89470ba13e2cda25fc12114ce42d483444bd84c6031c4bf87df097a1c2c25f85cf1cb22eae426915e8e17031c3ef870a897b035c8dc897f04c6031c25e86e117562c145a58adb15e2093463792509757031c3709523018e1b843ef884d1f4620ec1fd876b1f3912f64bf80c70fbe098c2f58bab145e2a945ac8b4b164e2c5c59a884d1b7612f25d5c26301ae46e44bf80c70fbe2eac5a38b1f15fa2c3c5748b2d09120f342b591f9168a479c426883b0f12103c0e186630bca2aec0888d64975725fc06387df01ae098c8e2872b17562be457b8af508ae45049454bab8cda3d241e3872b2372284c5448a5315c62c245bd937d13ce51548a28e610166061c2268455175547163ef927322831dac8a04f9da3b23e743958c0b1592471456f4c0b981615ac1e3872b0cda478c76589e71312265444e8c910d8a0cc41308ac69f3b19b4580940715ae3e7457652e1802625ba939c66d16022cc4a038b1315da3924198902698172b941988c0aa3b32c8ca838af69e931cac33691e313ce27844c48e7b2b5d25fe06394a50dc2098c4bf8b609dbb2cc45918b47178e2c4a72dd44b1699)) (q (ReplayFast.packedGroup 6 0x178442b86db101a159c68b87cd0d660054169827904753c069d28b4d16aa1cfc68b4b998f4618c458387a30c62188c7808853103e208c16e83bf069a0fc40d081a316522e64a898b36973308045cc54f9a9f220125cccb29066221e43ea88f312122e6499754e5871a20325ccc33117325392a90c5e123053c063d186310c5e18cc3118f00aa270cc4a83c56b1d56122458c4f0196523c0459b54f981d22032a72cd3315893c062b5833116c20f3444f8879117a278447990a923c64e9438b8b191a2e507c5ad872b169a1b5433f8f009a2f215c36d85671a2d53666998abaa05f0c8481754c1a0461c3aa58c489136152ae6a78ac4a94b36f456254758026005ca3a549990961e1441e5497aa4229024d8c013002e00544d85475802a272a9eec76d1641427e33f873f2851412e42886dd213d40be36e87c493d729fc35f85aa8f471e8c1a593ed16bd25e62f181df0cc51e8e1a593dd16ba0d2c33a8b510cda19ac5818b33164a15ac5348aa1145617aca4b8b570d76038430d89eb1bf11aee33c86770cea15ac8178733062e42f44f389e913c225844de890b0d7616ac2d389790a6e14a43d14979837218a44bc8981116e21b482583ff1bc91aee35d80aaa05f51d430c902ea8eb0f04198856b1a6a279c4f0895512c2242c81488631172238c44c904b02d206d42d4502f87820cc42b591e110d6355447988f71176237c5cd890b19ee279c44c904b205e46a4a3a549786962d24063946d16bd3ca62f185671e5147866aa91e1173551b639f884f0efa21043e1870d05de159ca3b53dd86962c945818b5d06622ccc2b5892312be226c5e587d511d221e44f083c114d22a8451585eb102a321c6fc851328da164c85d886b1aaa22ec46f93dd28ea123c29b91a90d9a412ca1081ef113151d61e08815190e144c1989475036a51ce2008de4a7bb0cc42b5892312be1f544748ffb20964f72a36c34b16062c945998b5f16ae0f042b5833110f223cc6998ac11246257c5348aa10bd651b458a9473215151d6314897913022e7c43683ff20ad51ce491895f091216ac0dc889b1796307c75b86c905e6386aa36c5670bc64fcaa2ac0e10b15514e397821d180528960138a248b7b1f8c2de43d1a17a0f427bfc8531efd2ece1978bb280cf0d1c033534f8ada4d3a8f8c7e323e14f161be8119022e4f1295ed24f2579289619b8a24a1b7493c86d50cb814a432a74ac0171d2916f62e485bc906b19fc41a4f7f8bae3dfa4eed24f13b9468601391a0a76b0d04a3a5099a1324ed2950c70525414c06126930080cf0aa4033515186824542128c67904a141ee00b907aa54718cc95146ad80ee1ab271cc57f1c7150c61a39430a75719d49d552ed802a4bb2a27c32f1b01512e3c4957086530ca45e05421866252c29f8c5c129814cde1a193369f0b1f8c7c245478fae151a7b4c6871ed12ff63168bfca7db18c415253a78c6e4e9a96dc09925b547ce28191f2a5b30d0496c5263837e498a917c43d245d4e3e5cf8d5516e209445cd53558142028c214534d8e8e405a128c77504a21b12958c77316e14abe3bc8255281112f6059889886970d2c42984bc9e3f3edc491481d903a3c7c4f752a99636366455a525f966e2c1c562820121670cdc8bc8d9894b7150426b44bd869612f4411881f05ba296a264c4c915e53ba606f8ab6896f0d5cad088f2886b22d40b443f79dd22c6a1a5c0c7086a1f842e58bfd100a202c42b834b070e54a21a5c4350fc2172c2dc83f7018e201442b880b17fa4aa492f867f29321f74064834b03f61ad425b90b2a4bf497c1c59528a4bf2d848dc8b2915e62c1c562941f24bd376e62f8ada94cf376c5334bf18aee2fc293ac23124e949ce11b8f630d6a11949aa4bb381be2eca5ccc5e7255d10d61fb8b99086a2d828ecc41d15b544a68ec9228a1df17949394b9987ee10d458380c707ee2e6421a90ef256254a433f838722523d8c2f087d919314ac6100917396aa404c18ec337063943be21a80c710ae34743fb805326563f8611b838724ea0a2c143832104b91fde2f28389101910d63ef91e7109a20ec18487f7086a103a730c331165222445624b99973243bc1fb8fe1160e398459b4f018d663bc61058e0c9cc32bcc06391b90bd62ca42b5867f078e224493d94b50dda03a45ad94db22da2b148b98e610e2e1ac4359822b046a01e4975860703c251dc77993bb1de139861e391e31cc24df44f389e113da038444e890b10ee19e4780839aa4f7536c56285e517913f868778b07173243bc59b8af3165215ac8098b551fc22782877c3f717321fda5c1c665170618223fbc0c7109a1f7c40285e123ce20ec18487f7081e19fc95186b10d6651dc8774b9997320fda914c67f0e7e41de35886b328ee41da5ccc0c7245234745cc8b36a4e70e2c4064b99a4f61f5c5cc86071de64eec93988570bca20341c58055029e0784953c7610d6251dc3024b998fae1cfc8ec94b50d621acc23a89f1173149ee42b8807100a17941c691d924e746e458383c7165215ac5628d99120232dc4e18d3315d548a68f38be70f0a4662894c67f2251485633f873f0d621acca3b823904624baa8ecc67f0e7e1ac43599477046a08ac975489181be459c4488e60a38b094c1d8519991fe103a8a0c23117ed44a611b886917ed43fea6f90efa0461c4a84fc38b100d) (ReplayFast.packedGroup 6 0x46fcad1823104724a9a9b6cbc105460a64953d4e1012146fe93b83e50aca46fa71bd363136251d491f8e372abd27fe94686cf10ae0e344ff8806a51b1b3c42b85e5100a27fe3eb860702e64a9a1d9c6cf10ae43bc02993a506423334abd827986421b3c3b08079205e08d4895828482a31f9c0a8826384f2098a0a8c3b30c4605444ff4b998bca43ec373880482a305441d986230e762ca45b08b3704022c645ad8b4d1a7e4a3473d473b90a651820a8c3b30c4627fc9b687d90fae0ecc319862f0c46570ca93856928ee180c39d83fb082e0c041709429286a44e41df9277279206845948b37040228cc5548af302a22ecc56241518fae179433487f50fe6054435a8127041602bc5cc93d191e638329b6c3b30c464db44ff53ad90a64c729b6ccb520da549c1a484f913894256b0386b10a3201e2779d3ad0ded396e5aa93d115e525d64348bc10cfe532caf086088767580451683b312ea396c3ec87d717821814a6893491de60054033926f05b2546a4bacbc12c0228b41d987d70fb242549b68975166e080458c8b5b16aa4f6c5794975803a1f5c118897517ed4db6b0083b3145a1f5c3ec9095138a1f5ca3f94e112ea581a84ad095082e50a48e7c74b26914256ae18bc12a92555443489c508f205cc89c945921290eceb0083b31cb641b49b64ef390d22712279cb3716324a3c5a643b3876639cca3f860702e618145e08a2d024e271434084f309da53843ee85692c0e0d0436b91cf1de601540f185e502a61ffc32f473b8cfe11e4aaa9165077a1c145d643b390d22f0433f94d10c0e4d247398cb507661d2c39d56078d6a0b6c358549d82f25272b02c32f241d476659a8b1723b22b0a997d32f02f22f0423c808ea65f025404b932eac070e2c79a560190a6208c40f83eb264214745ef86650cbe54ec2f281e2abbb57745ac4e7996b62d3473c8e16abff2d6cafec72b169957ee5118a61153224c2afcca1f14ba2a5449855f7808600fc2df4ddb9bb62c12afac6dd210d568e1a0946902e650d22d9c3410fba41b4021817b1d12190c2d98013019a0d94a1a4e738d0639caa1ad5a3077504762dc85b5023a1254a1a8e731e310bf63e687c305fa0c923e0c7c10e214fa65938b4b162e115c9f455f38e422baa836c34720d957c612082f8a48f491c2dc530da61a2c02af7c6e1210f0e2c84355ed8dae0e1ca9a55eb8e3230a206bc0d715d904160d18104abd30d241a389c4abcf0b741fc55e58dc22012a30d461103d549e33f95272bc2182aaf1caa3076907de33681f6abc305cc89c55b98fbe56e2910c955113a162419d83392441577e3ef884b130d57765a9876d22b62b6aab9cbc12ae54f0619d886284e709cc5ac4b9586821a1c15495d927821dfc00a817907762e5493b4cf9891233e2744c17b1d121f0430655db82323fea67cc56b19f157663c082a72781512e8978015285a512aaebcaa3047a0b645ea47c189e249da323c6470f8157563a98ec6aba71db44c855cf8d061a04ae755d180ea01cc3b255cf803e26fc4e4918d12d5573633f834104624332ae5c07304722fe2ae4d27700f205cc9da55c796c22d6c5aa8add283e3d044c8d463132230a2ae2c3892b7d570e33f874909e2549aae0c6d7070e3d8aadfc34124ee49e41b5823901ea01e2adec749259956ee35b806f0d6556e62a1884b256e565c9b155b1a2ca0ab2ad7c4030622109a9eac48d27a956a63679078ab3f100c86a55978c8e5656206883eaae30cbc699556f8cea45caa35d46b052955ae639921caaa31f7c2a1884b256e38aca3a86471f45553e5698c2913762654510554b8eda551e18887a0aa8b46b4a83c40d2895497e970944b0c8244be92f834902f644baa25c17908f2512a970c40b285a103400b92e0a8970254323932f0f8150762f38bc98dc22f22997c4f92839497e3c482a728961a1427c87149c57102c71552159a6a279c8b9c32f1139362e2f086d5101909d608c8d8a84c70d2c3188b072a8a098c13a861f90a6187a780c6d7229d35fe42b85e10ace2034936918684eb0d2c318862f0c6635fc335867516aa3c04a9483870dae54d48a78f6324e6014c89c87d904e93c065aa868b0d9e3c0490a4d7f869618c45948201166e188c6bf9172943b178450e5173a2e654a433f8337070e1b5c93995069aff215c36787f71afd098eaa2834b0c62188c997826310a64b747db885316b627fc7418ef524bd4cbe1a58631166e0d2c318932f28bb19b45a6532faa8e15ac1a58631265e2d6c5b0945d16994cbeaa3834b0c6215ac42b925f066e1fdc49186dd12024cbaaa3c34b0c622ca2aa2c34b0c622bcaa9ac23724ea0be6145828705f2097283cc67f20f135fe6bf8ac48b47168c364552f932a4d2aa91c3430121544e93d8abaa9b72f445ce527b9b7a44a66f18d9894cf312c6398a67124539868ac8ace8f4709e43d1863116bd2e665c58cf71aea48f42d3825321a909e63d18631173209e45834d178a264782448c5e10daa53e213cc63104f2214c40f866d0cea1aee5a6874716a909e62f586230c620d34336867504f222445948b3714e22d6c5198aa916c22c6485486bb12be31cc6fc4891969a2d54367912884f319b43188b290fa219ac317863304f2178459b8b61169a0f0436a8e61112249eca6d80e91dea013c32c928484f319d43368f008477))) (q (q (ReplayFast.packedGroup 6 0x527420b43a5a852521c20b8633269107de082834102a2178464c87d72b821b841c3880d10a6128c0fb83a5285e2cdc5198b5b169a2d547a0808b132626e4707879f08fe123c2a790cb099e279c22489891e9d0e961a085e119321f5cae086e12aaa11f403b856309e24d24a6894bd0c464e9428f8a31099e1dac23f8b37040246f45a641f78bc21b841c3880d10a62d82082c151020a19740fb825d064e214c411881f26420e945f141f7820a0fec0a881f70ab9197608283fb275a19744ffcb610f172d6c5798add0d5b0f5c18c824d13c919769d68151020a0fec12e855d96c22ca459b8af3158a127e1eb8bb2864350d45ea8347012109762f0804f0716481c20b8099093d04160a8810504ba07dc193810502a209740fb8b29094617ac12f8b3714662aa45ad8b4d16c22bcc562872b07ae0cbc8b389592ae236fc22c861b11f223ec5de89bd195a514c3e3939a84bb097404a8099020a05441908327093f1784370804f21de0e2c8c3865d25090c86082815110a6208c40f8ef5077e1c5c5a68af31cda2b7212ec15104ba1784190878b293a4e94317855f178211944e28347093e0edc81d8660893f4d9433044658abe124ca49949a8643054412e81f708fa4e9431784f717820c844e28ee308f239a481c43218c5e21a212ec10502a20c8412e8327a79a2d8212ec6e1009e43bc1c583271faa52cc12e43218d5a58020fbc5e110a6208c1f593210ac644fa082c1510bc21b549d68321020a0144a7281f7013202544ff91870caa2f0424f41f7820a4eb40a886d503ed041619093ad02a21b542ae8095024a11941a4817b019a0414a1a446588ca25d634086830121119604a809908ca024412b822b28611196232960729c2188c5b08af307ae46fa2aec151275a1b542ae949d274a18bc5e08b9512ea2ddc11595d116da1ad4777846f233e01e25cac6810d06024a5bbcb6312e92db6ae895e692eb2ddc23280928abb11f49d2862f0ab911f6319932e86434eb40a886d508fa52744ba809913fe127c00d834902f650d48b283bd07f201d427e8320893f573c5ca834705460ed41de849f02e6579c35949ff813219fc15389ff060e2db45ca834919b52db65b68ee2972b3f14232809093ff0a9c33f8cd9069227fa5b6c347093e50c24ffc2a70cfe3d9438a8fc5087a02424bac6d5275a07dea4e825b274a18bc5e081f70abb13dc4ba41f7ab9e27fc5b681f708ca11bc357855d012507de35a8fc513e207da5b6c6b10d6611944f895e9076927fe4ff86b50d625744a2c49ff88ca11bcaf48093093e1acc2aed19f0ec9127e4f8855c88fb1b542f0804f21de0e2c23e8095250a19645e08127281511f6193825d04563bbc916828a82a31f9c0a8826286170a3418543218756182a13ccb2d161e539c56941f7868e0ed20a8c151262209e44ff8ccd068207dc3c0830306120ed41df912a83ef054498889ff199a09e4190885708fa0c0417d849f172a0d045b08b6d077e2ca41008b19169a4cac1c481f6972b57645ca95410d0a49dc5ea8090893f3c143e29277259a2f540398d1488fb026424f8e91077e40bc23e912b96c22db65948b19169a2db45aa502f90ae1fdc9954e918682324c1da817302f62a8ca344a318fb21f5c1538cd888fb0a9caa0847d1d224b8c0bd8a3088fb1d0c6e2847d02e64ec4518cf6514620242734c1732bcd27fe0a886ad13fe1584a4e93a493ff215c4ff4d1585b64c7a666c151262209e419093e916522c645a68af315ba0f5c197902493ff27fc2f2865e8ecf3c5c5f2801d002a12748ae46ad8c5e18cc9d244f3901a0ece17b88048643054442b86dd21de014c1d9862f0c664e9419084f3070e2034144864f060e1f2a279c15110ae1b7487783b30c4618bc31993a50642014c13c84f31b3e4ef4180902f0f963c14142864f05b6201403c87d902e60eec1df91be89e70c84319862f0dba4c4442b84f3100a193c3e587cd22561ab4142834704830b6c12044f386421b743ec86ad205e3c1466687d922d60ef415391888767054442b86dd21de014c1d9832109e60e1c144828b04ae08cc5e092a689e705441d98321012a215c36e90ef00a609e498884f31b3e4ef48178f05050a0b6c9a4876689e705441d9832110ae1b7487782792622181c0b9903b09e63714af387ab0f96153c9b683b5065a2ca47db8b3716322d3422b93b689e7215c817876b0f022ca45b08f5f09e533360b980792bce5672356c09501320c0c89583bd076a531414243b382a2215c36e90ef293a4e942b089fe85ef03a4579427982a2215c36783b30c5e18cc13c92291c6e39a417b8d9f05f60c0466687c50eaa4b3217bc2f702e603fc3b086ad00f2159468a8ccc85ef0d0464983bd24ee0bdc6664e698c661b3c42b838d29ca201c3278e691b3e4a3617d87caa45309e41d986330c5e054436788570bca1fdc40292290fae4e947348d9f05f633343e2876102e6182ca3b84fd003a3f12734c7d90fae4c44946817317f25164734528d8fb21f5c1de82a30c1651dc7e24279876618cc31781510d9e215c87780532bda4e941908ccd04f205cc94683bf286a1f641a488050202194c0d2528d82a20ecc42b86cf21de014caf68623237f2ca459b8af31b7e2b121d9c15110ae0ecc2b0928d13ff199481d86068767054451683b3251a27fc71b88571782) (ReplayFast.packedGroup 6 0xa8c78389e3102e2cc455f8729208634b60c78fac85470efc1ec83db0546410c6964e2b8c0e05e4302884f139a15942b084fd2926102c9ff49cd909e181c9f986650bb240ea1fcd02f07f2288c54c8b2f16222d3c57587ed07ae0cbc4e889d7139e40fc65b8bcb171633dc0678d750b2e17647bd8abd1c8a04440688773224a38aa1fcd02f07f22c4ca878ae087f318c4303860502f240bc152817302f615fc2f583f9056a1fac4e889d713b631cc65b8bcb10ee504c5bc8d3507ae164c197872726aa534c5138e2c87f353841fc807909d20a8cab9801f246a2732817c25d0c620a9430381730c0a2c5c5a98b35287219d442781890fd240bc4eb8bcb19c21dac41d90932255459662f8d992b022b628aec053050944ae7db89cf171627445178aa5166a2c5c5a98af116961ddc6ba8489065e56d46dc50eb965e2c447248b44a1271f5c84a502fa16a51fcaad8761045f1a0c11786b29fab31ec03c882505b21aca795c3bf28a13c8e38b937c9e2b1c8494a42778fd209dc4e842a3868e0054151942d07693c1676290ea9ddf550c4e84ec9974e208a748cb5d1d134df45814e6d8e32455a734c3470c9939065a88b490e422d724c1c32f07ae260a12ec84d04b938de1eb96049c572dd453f4709880a43548b146458c8a1e1c27b87090c1a1a149fc4d5f8026005c01e4c818cda0cbc6d0821b1c81260e849921c8c8f44bc323898320a205ec6404c6f87fa4ba225ad411081e31c48d1425d98de479c3ef8d5f20da44bcacb825d1be634541fd863110764d243b587871ada004c91f89b1002e467482889cd0222042c4828907179622f478942898e563b2212ed1e70512357c63794610fbe38dc25a883b0f0e097225ac64504b90a263ef8d5f18de41b489794612b2e38dc1a087dd1e8e32d43358289107a12d43b591ad0026557c83d915b003d0a26973876b0f0e0a22637c7df0bae18c46374711a16a38ac3884e379abe18c467f4e2ba16a1a9438a4d5f8fbe357c32292f5107537ce2ef90fa9adb0e1cabb4d69999a1f4c20e4d5f824218c4a32400d801a165268ed4bb1046003491b859a9a2b176caf24c218daa3082640c6451901336e66684890f9e23d2666c489049a04446b48da09953214c4024bfd96022b2457f8b0527022b7a5f1cf89160115762ae8ae897672f7c94c4b839662501c2d34b77ab620ef25b6c64f0caa20123e6cae90f832cb40858aba8d5b2cdc579810b1589052e0a580508d132d6c6148adc8cbb2ca4a558b368abb2c7c1a594d88a430a843a2870e893f01d4795429d853a0eea24acfb915b911f600b80152bed0d2e1978ae884c711bc990415182a218c41a591e70fbe213441d876b2c02098c2f088050daa1b8436d844385120e962af865e85131034205942d002e190400991ad2abe007c336872b22b5098e0a88631069658043ef884d10761dac8f3840d08162ff413182892aa24adc67f95b9136250b400b8641002646b478a89be85130544318834b2c02098c3ef884d10761dac8f3840d17fa2e64144840d081626c4a168e2b002e190400991ad26c6007c395928e8513151429f8b8284c70544318834b2c021f7c8f3884d17fa0e9413192b70d9e0a242f28e9a874b0544318834b23ce103420587df109a20ec5fe83af00a657b41d28e36875f0e24600426382a218c41a5960123ce1f7c426883b17fa098c2f28289074b1514306817b075e2e543ee4289881a102c1fd90511c5646b49b1849f247d098e318960123ce1f7c426883b100a1b5c791825d0a8a39cc306817b172a148212ec40d08160fec828942d002e004c8d6955f0d5a007a103c48923f507de42b86dd21dd0546082862d06961f842e5930f2c02081c0fb83410fba110c0a88c992b8e0d043ee8f4b1d122712103c7e10c5a172c654946e83ef0414316834b2c021f842e585b9261e07dc12e849504c61a2402183470fba081c9df81232bde0c9a13ec3471abe0ed41de82d52ab9098e83691c884bb054408241f78c5a172c3f08151023a491a0a8c7e10c5a5222082c7e704c605442f0810510ae1b6c2b3825d03ee35fc3178df284bb0a24319823b8386199a0fbc1f702a2178408286db10ae20143ec87d7101a4c442b3823b1a3a18bc319918704ba1b6c13e93a50f961f3418191892bce0ed211dc8571a3a18bc319823b0ec205cca9081a1076d07de0a881050db6215c2b381f71a3a18cc144cd9f251a105a0fbc1510bc2041436d8857101a159c23e8d1d0c5e461c0fb825da9ca052ca9041f78db609f49d287810f95041608281f704ba0a24ae3831f90a635b2144c73b05120c7c1d292770ed201cca068d14874b13c4a9d92991b3e105c5fa8301138a1a1438a431f86820e943438685138a05ec744862f0c664e946cf83010f8250d2144c67f2b860e943a592cd054e1c14a9d841684bb07dc082834104ba3a441f392772b8e13c494c82890e2e2d6c5a68add0cda456c3b58f65138a21a47a38a31063d0a2627892992ad2040c4e2425d83ee04149d695c72b8655520fbc105068205442f086e119320e1c3eb880d2b82214c0fb83fb04ba15745b08b37040228cc5548b5b169a2d545628f4101160444456890112be264c4dc94a517760e048d493d52a2e0cec121830d16ea0a2402291a48abb0e942ae830905f60c1418082830e2a08cc27887688abb)) (q (ReplayFast.packedGroup 6 0x6fc7a58663105237fc38b8e9109871fb44e88cb1141a3a520bec17d18690e3e0a186310c0e05b486082a516fe21a40be825d0baa379c22487b5011e06fc33084c30c620a940a18b7f2a0e05b42ea8607037e0fcc330854f04ba430478181c7112a1814278886925de033c83391b902aa1fac1c789d113ae32c46398cb7137a3c4c3b58701044e0c343d2864529a505f604a878902fa02443438a549d2b46dc5a54c35a97e30d474a4ffd95b61cac56b4f0396ae2d245ae872b1e053c4e3438ffd0e2e28345748afd1e262d2a791c2a315d13c0e5778b0316922d74a638a0c9de7331c5a5417d812a44bc0be4a5580ea01cc52a876909f2533a716c6d92671050e0b686310baa181c86082a50c0a1d7c6f38eb100de025c2af85410cc2135c0cc81e30286165a6f3ce1f02d9357e5a98cd116b1339e9ca81c910853316118926698ff102cace4beda6da47025d1c7d7107d20d637b8bed28a11f064ca94628c8b2d6457683cd16010d7eaab89ef26050a8e43a87c0853f1db45a3417796b22d2c3b68e6c82db0a8c0b6877d0c8a0a7c318825d0c0e52d44278b7f10d243ac41d835f297e1f5ca54873f174505b63188645018e0a7c151825d106a05b40bb4835854618c432294b516fe097414f82a516ba181c0ac8869160652fc3c481770cfe3c8c5d1417784ba0a7c31882a516ba181c0ac8b570c8a2c0c5a4872b26f905b643486050c0e13c40b6817700f244e411789c68c8b0a7c151825d225e1914290d507297d0a7e31882a304ba181c5bf88690c0a13c414f877d109e0624875883b0fae0b54855873f1746424a16ac52126910a7e151863110d2181c14f82d5106a031c6628835054618c430284f110d22dfc303941519ce1e2463f4ce785462dfc3188869054a09749724c7f8cfe2e8c89c86af02e2548c6f34835854618c430284f1269255543a5883485ab0a7c151863110d2181c16a80c718fe331644a81770e9608bc0474c7f8c620b5406382a3053e19fc3028b7f054a31fc3c48701235a4ba482886b30fda082c67e89d098ff18c430282d50c0e515c2cb85d9053e464c15282a316fe13c4434857f0bd631fc3f489d113ae27646398cb71a1e32b46718cc5002600549749051003e42f471192a51b5133163f489cf19ee2e2c4eb8bcb13a231cc33f8ba30e2e478c5058af516022be46968ab098ff2c1459a8ac317c71fa44e783299716366216ac25d0c620a8c14f867f10d22dfc3039349225e0ca40bc944b05421d2c88e89b1126a24543878c790fd61dac9b189d7139e12246878bcb19ee42fc76686cb27aa39145e894490a523c0c915429f85462dfc318860509e215a443482a50c0e561416a8095034e541c44a81771d6a0ad404781e5053e1a1c3f489d7139e343c5e58b8b19c631fc1a68f4b068608b4414820927c61c3c121825f0e2e33148db866d18a62814661947d043e14d4465888f0eea0bd45f14cc5962e2cd46628b4a98ff18c41518b7f0c0a13c42b4860705aa06fc33085d9295242c2323caf515fa392457c42d58c620a8c43494a92b0a2dfc16a951f18fe42ac3f4912f2896275c4e789b126c648fc00f8935122a38b216ac631215609743719585054618c44348b7f054a4d248978ef30652512c323925f05423dbc4d88d5f26c641ec49a8915003e0cbc33687e9150e314c4e889d7139e557c1058cb117962e2c1428e951c920b5416b844d0ed61dcc67383fb278943ae43486050c0e13c40b68dc51bfd42aea549414a1275304359502f84723fba779c63105464d2489786451de655125fac717229d19163c384f717ea1912793cd4719ba1ac2789cda90e2e1c34434860709e237fa779c74f2a9938ae1218cc2979f4df457e49cda17a00bc95f444583463f52151c6310c0a418415187e327e10a8e318860509b6181c0ac82a504ba0a8c58a8b5116ba2ccc1578b57109e2734715856116063ac41e3833707fa0d7c1ce8785121e2f3c48186631b32176456042af8cea1db438d8ef31e6d0a8e318860509b60a9415180c7055e547c789884f139a15942b08eb109fa4f4c1af844500f21dacae58fb70fda27444eb899f17963c9cad58bef21d53c4ea1c903d1e26288c54c92f9169d3c4ea1c903d0cea1fa44e889cf0e4a2e2c38d83f99662366455f42af854618c43028607055e213c4e685611d620d7c3c28bcf0cc6176485742af8c620a94151860509b615fc2f583f90bb23c4c81e943915322d3c57587ed1b96475c4e889d9055e1cc465b8cad2a053c4e81e94390cea1fa44e889d713b20abc65b87251a1e32b496987270e52338ca8143f98b2e54b42ca42a38c62181426d82a51c5650e41518b13162219d43b6871b244e1fa2151c6311c560fe4a8f82a314462a645978b4f157a1fa44eb89cf1c5b2f2c5c58cf71a5b122408888f5224a3c4c3e787d30aee1dcc3648bbb0a1f10145ba42a38c620a9471583f92a3e50e430284db0afe17ac15182b50fda27444eb89cf13b231cc4cf8d0f179633dc65684ad19c6143c78389e3102e2cc455f87272086064c696450f87b638b4408904319a2143c28590ab166138b633a947d102638cc3938b31157e355424488f50d92094c5f842a38c620a9471583f92a3e50e4303817302f205ec302857f0bd65384aad80790b3613fc27480cf0fda27444eb89d918e6343c65684ad19c6) (q (ReplayFast.packedGroup 6 0x210417d87c50f961c5c2b38a9725862be254bc7e90e4b15ac33a89d113ae273c4e18bcb19ee0cdc57a84891e2652e22d8d2090f890ef60bb827d0286203c3ca827685ff1c6c318899f05fd09f60bb86310082102c41f88410fb21e1418183b5077e09f45a88b570e363c1c4f489a305ff5334668427d808218c42058841060620fc3ec83b5077e1e143b58bd702ee2f040a1827d16462d3c59882ff13c60f8c2d8871729c24484118809084fb18c42058841060620fc3ec83bd076a06741df8785101e09f43f489d118e6205438b942f22424a9ca2c82312ae509f61df933082ef01040a1817727da2d7413e87851eba07f213ec6310286326c0fe4177808218c4205883f10822f5c3eb87852b6650145ae8b350f0a29b40a18b270ed650e40bb863121250106427884904fa2d445ae8b570e363de40ac8e890082212413e8b5d109e2d5c5a8871b08161c943c989e90ed619d4a204725a5323c1c1a093fa84fb0104424884f186a2a5c68b872514462a6413e4d1798ba2c041fe890d1a2d1c9638d867518ba50ac3924dff94262a24a754d178c6244ac5804c37878e2b7a54bcb53160a2a5c5ac4c3580821f8c0a18849109e0254318840b17821e4c3b5897508fe2fb461a8b211446298454c8b4f0fd627444eb8c3918e632dc4de866b0fa219dc33c8df9015638d457583d71a6a345c5bc4c358c620254020840b178225d423f87930ed619d461c4bed96a62d643f68c371c1d25d63f1863128be30c2020c1431092213c0208b2516a22ccc5ae8b570ad619d438d89751f662c0a4bac04116a2213c5ab876d10922d7438d867502862c943188975253227a44d194e292eb19d419683411ff22bbc414c9e70b2501060a18849109e010413bd165251a07f42b587e913a2312c646827715322d3c13ed2f915fd09de3f489cf19ee275c5e589bd13a231cc33a8e1f1e6e1c6c3b6879f183e432a020c849109e01045988b2f166a1fb44e88c732532164c1a08ae48083050c4278849251a010441486310ed609dc5e089751c6a1fb44e78cf713fa27446258c8d1716275c5e589bd196e15ac170827d05fe2a645a78aeb065e35d470e8ff527aa3b9405580d910c646fc86a88930e621f1c85f42ff8fda27442b582ff13862fb419792d285ff0cb48dd427d909218c45e085eb109e050c020876b10524a3413b897505c22a945178a6d16a61fa433a8c3913ae273c2478e3517962e2c67b8af129d235d470d8de684ef468c3f489d1139e31cc7db856b02ee09dc7958f1c84ef0cb443c41778fd227446258c8d139e33dc5c589d7179632c47db856b154a2d4c5ac8b4b02ee3bcc87093d5183e1c8c6ff8557128e252c87191488083102c42486310bd6210c3ec80411f6e09f45468b2f165a09dc59a427d986a0106205863110861f644248bc1109e09f417f83b50082448416e95750ec944863eb95ba808318c402092a729c109f6205863110861f644248bc10132448495394e101224db4118827ca54f0b6463f52a58ad636c433b8679237e020ca124bed8c622fb44f152998c623c1c5f6c3bf17d930d661a8143109e2124946856b0c622f04a178fb70fd227444eb89cf189631cc5e58cf7191a4a645a38b45246a1db460f90cb22ad4a667db840b0c62210c3ec8c530416448417f8f2b07694486205863110861f643eb8095013250c404894e118fe0a648904c35909e2124205863110861f5c5a98b59280a50e43f489d113ae267c4de8bcb173a090c61a90938db2424a61acb5316b21db433a942f18694a365098b2716422c8c38d87eb246a1db473fc9d113ae455c6398bcb1cfe432a942cd99158501c658d8af707ee01c49544edba5ea3b6a1ccc33107820e628e3c11f238d0a0e1c2828288fb004c23e43d1a17a54341e852678eea55e292fc3371f21491e1058d5c9e070cdc1be811710ca46fc45d81691e0546fe4438d5510c646fc08b9126a09b2bdc1fe904ca45705cc69e5229a1961e7a913c2cd0559481e11b91fb870a0da271dc6cd1c760dea8f3cf130b55249649288d0a3af0c5c38f87a0a393423c64687a10f3e47bc0a651c1865e36c24fec03b006e27f452b51bf911e2e6c08b91a8a37b0ff457f51a3807600dc9a98a56a33b115c6885189962a115c5a447ad80361eb28b5c90d2249459650b8a8d166a4cd457c512b866e44961e39360a09b284c5448b2715ee2c841e387ed066e27444e7809d13c624345c587270e5241341ce50eb90d2024254bc3fd066e1fc44eb89cf17962e2c707837d08fe2a5a858caf521c22bf22d8cb470b623172855c3bf207d07f65a9867503f9424e04c86070c0a05cc7589094a01b2fe411a80789eef47fc789c3770d912336466821e9e0b1fc44eb89cf17962e2c9ea91189bcf1234247850f1bcd3c0e1e18421056e0e6274ac775140909d62b589d1139e248c67b8679210a09d47fd49af90c626ba748cb2516422c7c7bb8b268a1f15dc3e9850f2789387e6bb8b009bff307c24694da9bcf2f442d44c358f421be4185c30d061529564118f05103d1ed658d8b231e6e2c220b6c32f207d050e0b681430c6219164279254871f1c5c50642a5a2ca2c0a12ec04f246105f653e900d14f1050e318816d0c0e17540a180c30b2d050e0a186310c0a13c412e816d21820a94303815910d22dfc2ea838f1c3e11240be9507011e) (ReplayFast.packedGroup 6 0x276c625890d137a2f2c5c58cf710ee47b4928837d04aa094c08c811721aa421470d8d610f8e4f5478185110a2632520fec143225e512ca8391ad28ea005c88e8013126a2454019801f008630c49b181899b961ef2020c631031207f417f827716ae1e0c420941105fe18c40fe818904ee2d5c3c1884107f6050c59292b71cde15ac3eb8561012e2d4402086e505a609f412d8ad926d61ba4126846505ae0cbc577831d045a575c4e3431d80ee467c54f92792572271a16bc9c32b3509f60c482ff04ee2d5c0fe92b70f06158437282d3169256cc720807316a2050c5928e6f0ad61f8c3ec8675012e010419187cb0f921b7c3b382db05ba46243db913b065e2bba13bc1fd05fe025c318827717ae0ef47004277828606245928b330ad62d449f68b5d0e361db433a827d16060cdc13b427d831228ac0a18b2516a24fb45ae8b3304fa0ce419d839514d228b40a193ed03122d445928b5d072a2ccc5508a6914560b5a17fc31d1ef206245a8884916ba213c5ab81fd012e18c476d817b12ea11fc17f89931c1d0c760c4884f16ae2d443b6884916ba1c6c18e899115b10c760c48a2b02862c945a881fd109e2d5c4248b5d166609f41978aef066e2c0c19c833b065a1db438d852314d217ac18e89e713d226244ca89a319a21bfc1468541169208dc3db83e30dc91ede0a18bd50f6d28b638d876d13d2268c37f89bd13ce26549ea92af015651aa47fc8e70529150650693d51f2647ca18ec18914562a840a18b2516a2213c5ab884916ba2ccc13e833706720cec53482d79e0e2df46fc83d91aaa237c5cd848d0eda1c6c7078993132a267c4dd86ff17f6545a13ec76d0cea15ac38d8277913a26842a041fd8312010431894bf03fa09dc47f8bd684ef062402094bf03fa2f0458183372b66050c5928b330ad62d4433a889d121e2d7431883fd224907f60208189297e18c442781fd0fc6339c7bc41fd83122d444248b5d109e2d5c38d8143164a2ccc2b581fd16060c748f141fd808206245e094be831318c413e82d703124bd47004189831218c413e82d703fa050c40794f704ed0b5e13e80410c620b5c3f18bd711fe11f216bc1fd03120b5c5978aff066e050c5908a9914c2288c1fe882b8fda02744e889cf18e624345c58cf7190e415c30c92a48eab2ac4ab88ade85af07f40c4827d00820b5c57c833707fa3174392c63122d50b5e0a1880f04ee17ac82686310fda1c942b38eb4831309f40208631178206243f18bd70eaa38020c4c2d704fa01045e089bf03fa06245a78dcb169e050c5908b2f1532298451187bd8fda273c67b8b8b13ae2f2c4e88c7314591b963188bec85af01040fe814304fa1b945e085eb1056148c0c48b230fda27444eb89cf17962e2c67b87bc831318c40c485610f061f0c3e582d70cca181430381991a791ef66398a9d14ca289c5989407138619d461a90e3091a1ef48ff898102320dd44368779170520ae0a1936328ea005c00980150cea15ac49a891500661fb46d889d113ae31cc5e58c351056438a61acdf9172a278c40983d90c32221a5cac7270e52221a5c1c56b21c638ec246837723fd150631894e284fb09f402085411ef21f8c427863119ce3b6c23e454184fa18c43f180411ef205e423e817b12ea1504a8c49bf802e004c00a89be84fb07f413e8143109e203c13b427d83fa09f40a18b21165e213c5a787e9139e33dc5c589d7179627446398a9914c2288c6e58a2d945a2df639891f6945b31cc6fc856b110e4a9487187d1105712347bb427d83fa213c13e8b310dcb1fa417f89d084fb09f43728a2c8f7b30d45c146e5909e19d40a181fd0a46326c6d8832f15da1fb44e8900118e637e41968a2714ca2a742b58097008217ac3de8b7d0dca18644158b95046235c44f187172b7535c63f689cf19ee2744625832d0ad60efc1ec836f110e355406790e312ee16342469091186b4b04314482b8c3231cc6588a2714ca2a74407942f168e51445068c0308a2436c41546e5901e30d4372427d945a07f40a187ed13a2213c2918c9b139e33dc4fe89d71796372c1ca85eb04f9355e3b691569a4f04641c0427d989632343b6827d1c1d326e5098b230e361db491a87e913a2275c63989bd245130d63f689d118e6354469b881715da033c1df8d56952f432c74b4a2d909e050c0fe80410c6217ac516839528ea4d8c0098017002a007c48a8033137e1fa433a876d13a2275c61c8dcb179609f20fec0410c622a5c0fe87e317ae380447f875588fa0ef65f48545291e30c430685cd1f310b4e3aa912105a61f220fed3ed028607f40208a9727da18c41de8189178246b42b087830f961f0c16b8bed8c0a48ac3034bc18c6228b254bc0410c62213c42483bd0fc63de467391ad1db618c43f18ce702f62fb423f8974877b2d645a9876d0cea29b45178aa5166a30e424783bd1e0a2c121decb5916a61db433a81430fd2275c5e589bd23ae274459a8b27187229b451785eb072a09f633a86c5091a123c2b5899f1246438c47189431ae105de1e08ff723c1010631880410b62050c0bb827d077a2c945a88b33160615ac33a833710f222744f0890f28462d5c3c2884107f644922d8cbd7061238021dec17704fa18c402080c7077a2a5c5a787851082349c17d85b0952f17ac0a18631008205dc407827d018e413440782770f0a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x248a76dc11717a21b2c36487751fc53b3e65780fb23253ad69288337160937de3f08df69d131f64a9b4d8ba30e3e0c32f4d7f8fc2178436a856710ae35fc6c5809924da4dac2a484d69cd3033c07c858b165138f626f87770ded38ee235859a912b040c9ba435195220104554400798e6312c2b6921b1026162416381910a2235544358065114e24b44d48e3b000e038c1a8889512b2248a003c007016a38f271dcc4b0ada1624288892108ae112c39c889501c602d405989230de64d3a44acc4b0b12144481488951735387e00380b3269e443c6cec52f09c91c1e72b8707205a3c626c0c291073535c618784269a7b214492e4201840201046184d2387760ed40e48d9e9a2f0fec1da916c986330c43d18b1a99cf3e24a0c838099473d7c5b04c9b96722d043908b3a98db3cbc5954c63a39a163461acb1708ae2d2a1fbc3f7070130c63d18ece976b215c5da4c1d8dba312260dc6370cbd2f865f08cdd012e4bc2602c24d090e1dcc3654bff95e645a45b04a2da64228b41db4bd58b8a2f542ca429d868e0a725f6c85317d92f565ea8be18b8a1f845f04bed8b8a1f8468a8df30b2a2f545f0d11719552f562e28bd5012e073c66e934297ab4bc42cb4bcfa3022d0a1c7c38f240101ae396806a97832ca42b68b9782a22d0a1c7cbc1094601145948b4d12aa26245548a7114662d6c1c78b612afa1cac34a869d0f9e19cc338821d172e16321c7c989169a128c0228853071e207a5e0c4a3008a2d345948955131219b40a88c051686086c2b68add03ee430c5624b8387ae23dc1978357019e2e0c5628aa914662eac59b83d711ee0cbc1ab80cf23252eae4ca8961120634b25c1c5df0b2d2dfe1178078945b0d2473449c791ee55c459449b78906121c5b94991885a12424bacc030f4227e415e826129b92566631867b0e71225689a83330e7221a633e892290bb2ca4100858c905701e463d8ec68f7b2d5c5ce8b50805b010401647b796522d7c9a98b368f4715b42b58b2a8f271fa45ae476793ce25549cc47458036049a392c81f0a3a19a2374c0b503222e4a372c0fb268918c62ef92828a432c645628add0fc254f459b84c98f9e35a225ac24d17c22eba23ec56d1685047e2dc811f08f903a60a8838715e603a4594832f07162b145a1856d19522d841eb86111a66132447988790fc231241c584b52422517225acaf3065e2ca456280df10a62d841eb8611241d1286370838724e511961a0836b24f203ec16d807886571f6431b8baa85ff30fc8af930e85ab0f5c18c9031084103261eb861112b100fe72c85bb0c92192c064803f223a1e2465142a58f0e126a13ec85524a909de02786d92a6907f60d681ab06f905c614a86fa8287149437b40c7a5762772022cb2906562d32020c14302a218c40208c1d02e218c40228465028609dcad981fd0f462bbc581833716ba031c3ec87d7164a2ccc2b583fd0e4a240462f82a515b23d8c5a4866d0faa23a4892427782e20114318804108ca2ccc0a18b25107620fc3c4877d297e10349f68b03018e1e8c5ae8aef04ee53ba022c14302e22c94318884f10922d5c5ae81fd16060f1c02287d70fb21f8c73780c729de1e8c2b58aef07fa0cdc3928901054a3d8c5a4866d0e564612022c17110922d740fe8b0300820ff419b804504fa1c9408389011b0101164278171109207f45ae94ef0c62031c02294bf1606050c592804116661e8c57782772332210a13bc1a7078e2d5c3b582d5169226dc13b42d5a5460a0e33f914e84ef2d5c5508a6914562d24395815e808b05c442481fd16060cdc1fe8b5d0286213c5ab80410c6202543c488430e4a31c417d8901123224e47288ad9018e011413e81071b0101165818b2516661e8c6cc8aef15820a9414184b5046e0114027918918362c520fec171008244bc2904171808218c460e804105fe09dc16a863103fa031c232814309421df441d88410fae1f64a3686e5112a4f0c638840f0c0e0c04a14815902e21c5c87582090fd2082c4e88cb118062f3a372c74517fe1f12250cb23153a29945138b3116020ff419b882a85ab18c402082ff02864fb40fe80c704ee11942f58b59164e2a945368b05166a4b443be856b066e20ec3f687d710d2275c4e7946d09422f2c5c58cf7169636646c092510cda2b0c08c8255183e3ca470d928683fb4fb431881fd0efa20ec3eb82d484ef010417f846504ed150611c86b288cb18c43f18bd70b6211f40e681c90a8109de9f68465028617ac13b4541996630c430685c920c111963ca93ed03f90bfe0208b7f05fd0ef600b8d22863b0c5c16287a085ff2124427804103fa0bfc68b8b5885ff17ac0a1884f109207f413b827d020e0bfc18e833707fa36043928900863b050c427884903fa17ac13b827d020e0bfc6ff87e314162a043f589d113ae273c4ed8cb118e62f2c5c58877063a0cb4197833916fa37e41de8381257e0934a6e8c91196a46da1dec7d107f60dcc42e8792863b18c4083837d07f61e4c3c492e9038e181a17fcb0505a71fac19b8d9c84fb1f8c3188cb318621724434849a84ef1bb413b8dff05a60cdc13e42d38fd6276c43b89cf1716274448682d3078e0ff44e68c6d1b0202741cd839d03de02e41d842d39bfe09f65058a4b1502062457c4277966a2c9c5528a2f14da2c142b587e907fa0cdc4e889d7139e) (ReplayFast.packedGroup 6 0x27ac00b8015002624d448a80330086093c6aa8887116a223c9028efb085e438a021d3a500822a4c2b68017002a004c49a89150c4a14bc9b192051176010c4358453136122de00a801700261bcc45b89c89fc3010c9b148b7877e113e47593a4849f15b462585891242113c28185ff240a02cc0da88b9116e218c5b890e3049e0dea637cd3703221fb44e88c4b0b12273c5c58935122a00cc1f08d55065e48f4802892303e610cc5cd46f3a74a0104549856d08ea52fc00b8015002624d448a80330fd227446258c73124247342c48df9190e204c40b82c70a22355444388b512824814217852f21c61394379892293d74e940208a9308ea52fc00b8015002624d448a803307f631bc8d687e913a2312c639892113d6272c2b68611243637e46a8956d102616241df83d920a214446498d55080610140ac888f221e14bc9a749eba74a27ac776d363223a31e2637d3a513d64d8c5bbc3fb268127ae1fd93a50082005c00a80131dda27244f58c6f20a2005c00a801316ee488c48949eb880610149d28017002a004c1978475297e01045498573126a245401987ed13a2273c4918b8b19ee19dc33c8c1916e2217c08b89ea982711d460994be9ddb31bc23a94bf0fd227449d28041152615cc1fd8403080a3f844df932716ef005c00a801320a24b645bb817f00e60f947764fe188ea52fc9d287e9139e33dc4e88921196e31cc0208a930ae6005400b8013126a24540198c19111e3c648288fe1077e0f641ed8c931aaa056430a85078bfe141c4094fe18026005400b8475297e4e940208a930fd227446398cb71e32414449a8915102e278c30b86150e2e35546e58737077a190436982829e3324d448a8d35065e0f5c5bc86170c2a0d541628d549c1733dc5c58bbb02221f4c19d83391be743542d54043802a005c0098043223a17249d385b69a87159c36f84d6997730642b98d3f0912364c3138eda92d73b6c33b95b68e1332ec6c94475a74a3c649b18017002a004c020884d15261c242eb85e50bc2272c91f896b065e03244e48015002e004c4e580df13623c649b1857308ea007c24491f9137e35a44b784570cda459c7058d429ad31d1ca99496b8e1217844d885e5247e005400b80130bae272c78c936300822a4c2b990511ad23c649b18111002a004c00b8475003e00f4af6896f0cda122422b88f5211a257c4b18cb1179628343cb8ce08e1321343ef8017002a004c384896b1be641441c388089be71f7c00b8015002600f488e834d1fc248fc1c58df328153f8678c936300822a4c2b987df002e005400988050dae1b844b789b1022219b424485ab12c6259c5e5890919c2381c6b94709802a004c00b8475003e3c649b1831900822a4c2b9884d0fbe24d448a824d0e12044408b8119247e34148288fe1247a0fec201883d107e1dac3118ea321aa19e410684b49d473a8c3654fe19e324d8c08c824d002a004c00b8475003e0104549884d126a24540198905120e23645e588bd04d6306410d8641112226c42448da10cee3b6a384c24d002a004c00b8475003e3c649b1831900822a4c2b9884d0fbe24d448a8709117a16ac2d486230c4e3e544828903137a246c7d1883b07f61dac21387a503a643a27cac37f07020cec19c959e8e13093446d890704d60dfc1c081eb0fa20cec20187089e33172c00a8013002e3c6232aca1d0daa19544024475802a005c0098043007a11d47c989b09ad3557c4b2cd690f9e107223ad3a508ea259432086cf0bae3a6a4b2c0411526004c00a801708ea1f7ca389363091215cc425868b0cda25944b58df32bbe48fc8288c4f91ea0cbc5d049658026005400b84750fbe51c49b1848900822a4c2b9803d04be35a46d0923f132629344adc923065e414223ac017002a004c48a8033139611d44b7845712b61b740a8955f0cda2a4c2b693a512ca18443d78c510b122394390873503d6254419d89bf180e244467f8da10c46121c2418f950bf525969d28017002a004c23a896f12b619b436e955f13921ea49b184891d7634f44b4495b90ae005400b8013139611d44b7845712b60544549856d0cda4e94aef9051065e25949b187a9235a184464f49658f7e272a4adc017002a004c4ad815112c9256e00a80170026557c4ad89c9262225a46278f79a6ae4142627c337002e0054009847512de3de44e5495b802a005c00989cb0ada11d44b7955f08ae18442c4895712b62ef447e8c4f20a2086c1eb9256989f255c6878951180e005c00a801308ea25bcaaf89cb08ae1fdc91f824d140a3fb43b5854f26d511d600a80170026128c01e86cf189e41447f0955f08ea56a44df867510ae1fdc91f8d6926c61f845da4475802a005c0098c4f20a21b3c01e8fe108ea146c28f807710ae0bf2627c015002e004c0a88a931396313c30889c91bc721448894c4f802a005c00989cb02a22a4c2b686cf189e272442887511bc60cbc3ea8c9f11fa112435c820b264a20826f1c67500d226fa627c015002e004c4e58151152615b436783d7242a19ac33a8bf7137e082cad48e0d0892313a66dc24d065e044466d8de314fd3e4e2f08f929e331f8478c4fb39202241463989bd152d3e4e36d91609ef30f048124f7787f648f232ac7ff0caa135a7b1c0f703c2053a7aec8eb05ba487a795d463137d3c763eb8f138e964b2a781c5750cf6)) (q (ReplayFast.packedGroup 6 0x52fc3f489db10ee273c67b89d118e601045498017002a004c49a89150066447463b88150c2a185c63c884f26c6007c60c852f0e663ee43ba91471aa907ce00b8013002a25a423a94bf0fd2010454980fd2abe24d448a8033223a10cc4e78b8b049a3e242038409066e33dc60c934708c100f623a94bf0fd2273c5c589d71796010454980fd2abe005c00a8013126a2454019824d007a07cc00f8eed0ae614bc3b58775089e0fec5c783810fa20ce419d94f52b6d14be4e78b8b049a275c5e586c50fa20dfc1bd81b70cee1b2c1238cf711b23914088811721aa2e6c8699046889f11d4a5f87e9139e33dc2bf8041152620f442087e30c464d8c2b98d3f1b7a26c488d903483e719fc02080170e7e1df4387870d09f61454165403d81fa557c1268475297e054c8d687e913ae2f2c02089bf0cea4abca0486c90a6a07cc1df80fd08ea005c00a8013007a44741eb905125b24c5411c93b524c649041b58393271648c4a58936283e711d4a5f87e9139e33dc4e88c7300822a4c00b8015002624d448a8033223a31dc40a86150c2e1ca463c8b9f26c62dc42b9862723b9054e07e955f08ea52fc00b801500261fc44eb89cf17962e2c62f896910923ef44df9463262e0ef207ec475297e1fb407e8015002e004c0f989cb1dda4e9207ec9cf171603f44f5923d04aa35cc67b89d1196e31cc9d28017002a004c19781530c8201045498935122a00cc6ba8c19111e2f4478c8fcd139226fc12ec8491f7903f600a8017002607cc4e581530c824e940208a9308ea52fc828823701fa1f5c3ec87e31c224d8c91f857302221c2465389b081fb005400b801302a619040f989cb274a11d4a5f80fd139219343ee87f104ba1a7c90f40fd802a005c00981530c82414411b81f313964e9423a94bf126a245488e880f0fd2275c4e78bcb171633dc12e86d30db2007c07e89b125b2384491f8d2d086731e49b1425d93b621dc4e78b8b02a619048288237002a005c00981f3139627ac9d28935007a245488e8f6f050e0a141c2830d247e109c0eb8c7926c6044470582550701054e33693a500822a4c88e8015002e004c0f989cb02a646b423a94bf0fd22744639825d18f24d8c2b9891513c60f644f5809d126a204c30a8887119e32c412f89dd124509764f58475297e054c8d687e9274a0104549809d0026005400b825d13b621dc4e78b8b13ae2f2c4e8825f126a24540198735202a1c8439588871aaa2e7c476866d08662044227833923a1113e33689ab119e248410f8fd91f5e248c19d8b9b085a10bc36486c30bf6095429b877a8867108418d801105d21b1212ec9db10ee274465b8c73126a2454019832f1d4e35441eb8b79013a18541aa9243110e093e10a8fd91245054e9d288eb274a005c00a801302a60cbc23a94bf069a093c00f87e913b621dc4e78cf713a232dc0f989cb0d1627ac0208a93126a00f448a911d1ede0efc983922d06ae10842118355050a033c188821504ba48fc068812b03ae31e49b185731be509760e98017002a004c23a81f31396447412e86e282a711d4a5f80150026005c127801f0fd2276c43b89d1124207cc4e5803d223a414422783bf13de13fc219923f070a03e42ec81528867203c00a8017002607cc4e589eb274a01045498935122a00cc88e842108460c5c0ec81d710d605344248c7912e64b749b18621137e15cc31284df0bf5093e9d28017002a004c0f989cb108e1d5c41193171b2e371c756868b002e4bba0f9d3a5002a005c0098041152607cc30889c9109215b423a94bf049e414496e921f104626fc1f389ef12d21d6c19b91df12dd093e23a94bf0fda276c43b89cf1716274465b8c4b274a010454981f30c26183c2b689eb04be005c00a8013126a2454019832f247a35cc7538887119e093c1ac858d03ce088486c8457022e3f844d8424fa74a010454981f30c26005c00a8013122a24d430789eb08ea52fc3f689d1196e276c43b832f1d4e2e7c46189cf171635cc30889c91092037cad38f4283e7005c0098015049e25a419b93a500822a4c23a94bf008615b44f58935122a00cc3f689d1139e312c639892112462e2c2c4917d0bfa17ec33584331f12136c28181f30cda19d47d88641137e0ad43a392ea849f11d4a5f8043274a0104549856d04be005c00a8013122a00cc1ca824f065e0cec19c8d370fda033c4e889d9189631cc4908cad0b1214bc2fe85fb12de061c217845721c621945cd88b9114e21ec0b380e3009a075c0d88136849f005c12792d920a211d4a5f8043274a0104549856d002a004c69b87ed019e27444e78c4b18e633dc2c4852f12de115c4d886f313920f9ca13923f1b7a3f82379c56d236514be00b92d920a208dc8e5892f06dd093e23a94bf049e35448d6424f901e4e941ca8475297e010c0208a930ada27ac00b8015002624d448a803318263fd43f689d113b63184490892310ee17ec21986791d4e140c63791e08087005400b80130de627249d28041152615b423a94bf13d624d448a8d370fda27444e78c4b171616240218969081e2a2c19b8f89037202c4491843316ea18949a09362808711d4a5f87ed13b621dc4e78b8b13a232dc9d28041152615b469b8015002e004c37989c913d60e5445b84230842062c0d780431b0e0c5c7068f790779010e9d28041152615b462585891242) (ReplayFast.packedGroup 6 0x131c029482b8daa20aa4e2c63d00290c861909435040a0d261a4808e8d77175c42b94f8888b2c1c198868b0dda111438b86bb16c20f346d489e711ee40aa222c67f0d6211cc4e28b610b2e111483149c597062b142cb80f701da27125c1cb07079a19fc359820b17062b74a7c907f16320cc41aa88f911b237ce42b8cf516b52e0e33f8b830d621acc239846b046a08ac03c8f2d011d2e0e83f8b19160e1a2c37687170d761cfc5b08b5b1b52279c5c18b60892b0f5c38b873f22722d6c5bc89ed10ee12541fd8ee3033a11e23d8c34d05ee2d348368cb50692023c2eb902c827319fc8368cb51f8a0d24235808e81cf04dc09c80b101cd1e063d987b10cd2071432f477f8efe1e0400a4de18baa17241004801a1ea204a2d9c7732ab21e7a20bc7950d122b742958e96803f246c4f392bf1bf2007a1dec341077508fe19b8de0847b0cdc1978b0507ca2bc20e4c32f179d066e38785450e25030606087e1068202641539435076a0c247cc819b06de0dac83687dd039208f46f986850b8a01dc7c3815109f5072604c834120da1f742dd823d1be61a142d9807709f63e1a0cdc341286a0a9c1da8f9908160254061819b01fe08fc3168caa81830d04060836906d62a8c1da83bb0392413400a40c18fc20d048288aa305520dbc3ee8685011e030406183b7082e00540e883bd0121105e3f080971002105a828c7e1076a0eec7f081c91f320054400c64923e220042dc504d8fc2030c0cd80ff02fe171431f92f2a06332446608d1a96ff0d942cb49c58b2a40b4239913916fe2712814c6e12052409457950298dc20e1c42985e11019409642985e129f140160f8866d0c1e184c4ba91af200a1a624bad4530e5e25d2802c1f1065e53727f6cb47161e2aec5a28489132e3cda7f1cab3063e42cc57a4fe187760ed40e484169f97383c59d48219d8a20827d2c40d081600527c6c78912693dde7bb8abc9ef32d3c7bbc32f242d3dce3d78d1e9edf175c9ad8597205a3d0e078808e9e572b7462f8b0698ab15b48e685891afa03740698c549e330aa4ad24efb8cee3f2a776c71b19a217d440c4ee184120ed41218f769d6707043304e458d661ac411c847300f1382e07d85969beb197c96e881f0a3a1d8a6f9c2db047937b64098b609bbf493c50f4d59a39a18446ac4dc78fb20da2049c611165502460e88eb2811f023c04980910029365e03a89ef1ee5351e5948d438c222d0a654cb250c222cfa653c6650cc6159c2f44c6f8a163a5a623cded15ad310e19b8af898270cdc3cf87a10aa63bec9d7920316e12a4e2e0884f18f218dc33181c125ad2a0e4278637108127ae19c833b10c613847c649cb8bc6013c6a149c9a1be44fa4dfd4f719b926c60838c78935f15b493f496f93ae2f2c4e8899f173a1db40f78bf284ef0e1413b4969808225a4387870d25be01dc220496980821d243a5844125be1c524adc041060250a438a8749088124d6325864900292386470885f02ca2262497c6d9199d24562b98eb6916f005431d91da8de7086c2cb8595019e112462345b1a63a4d0431b85b11bbe198a34fc84d29f11a4e5898abf1dea2b5a320c7990851173e2e7885310460efc1978d330c8223ca326c5cb195119062bf832f02a2190422b881f0e2e55c46218a0c8c833e9458645cf90a6208c1df832f1a6623cc5c588530bc2518432086e1100a173c406464182520d341c688090fbe1f848b686ac8c43431456845cf90a61f7c96e82f688c34f74591444f965a544c57e4433a82220f42a5883e880f147c2ca43bd8b72173c6a343258d5e16720f9c5950b2e147c3c640fd87ce208c1a083e707120dac07a918b02a203ac07e836903f20b34422823f012a0ab45c081f30d0a01e404b885109de37d211fc34102fe50d420b8c9283e7024c048808f08e903f61a083e701f9054e0278a8281fb4ca4770403d95ea2c2c93d8ab2806718dc2d8401f96fa2e7a00bc047223d00569d28013a23a01045498475297e005c00a80130fde274400f857326c615b463c89ca803f11d4a5f8c23002e0054009801f12de19b401e91ad124632c407e955f122a00cc46c8bcb02a6358c6168c910cda09345d7833b067240246618535085a26bc3bd4153802e00540098475003e25bc3368041152600f48d68923065e41441968cb101fa557c8278c73189624d448a80330416083c0a989cb066e2ebc4b4876b080e4c541df83e324ee205419287172b1a41ea0a9c611239a4f1c2c484510d261ba440c403d802e0054009801f12de19b44ad8475297e03f4aaf87ef13ae26f401e871725da26fc7e89385077900f623a94bf0fde273c5c580fd2abe004c00b801518be244c4b4401f82a6005400b8013007a272423a94bf01fa557c3f489d71796212498894611e56007a0a9c017002600544b48475297e03f411f955e807b11d4a5f8015002e004c01e89cb0fd22744639804115261844ab68015002e004c01e89cb00822a4c23a94bf01fa557c3f489d118e6486c62591cd0322184440982c7122a24d42b68c610a22222c4d38d55128222d4443892913ae2f2c490868b00660e54902842f21c611744e18739180a139201ec153235a07cc01e840783e603f423a8017080e0efc21983d70416414496c9314886703f4aaf824d08ea52fc3f489d711b209ac18c884f0779101e07e955f08ea))) (q (q (ReplayFast.packedGroup 6 0x4e44591856d11ba486c1df95e306d1237633683fb00822cf454e8a65144e279c4f08995113a24445028cc30ed614d4421886d1126188c4da89eb0ef5179e5ad85e711b91d7607e8b5b15ae09342f3875d15da0f5c91e8901196e383410d8b4711bb1b544ae475d875e2d6a349c5fd0bf6061c2178b9289972d6c2f383af12ba1b5426540fd96b203f4598869315da214c6fb469396b2214c5ac80fd166257bc56b834d0fc2179c4048fff168e132c197824d0cda086c46e8bb308922cf43498e070ada2c8c7e78211132604f4661847f1a311a4ea308b5881fb2d64251812901fa2bb44298ef50d262d6c83d8b471dd6132a07ec59f10a61d745a3866d01fa2c042f38ef5261a24049418d769dd72ecca999461167a1c5c5a785730cde344a70ac32f043621e49e84d13865e45c266bc3d7065e385252dccd706a9196603786dd02a2175c42b880d0cb20542037c1511a3a1d7c702815100de19661c58387225e4d12037c06f02a2175c9a28121101a202c3ec952d2742030c32c94c3266e5724233808e8cb3054483e812127424eec68e8041166e11249a285d7285e419c52d86050cb23bac5aa8b5b169a2c643b6928a94b742d47588539009e296a037c0411a3a2d8468e875f02a2048403793452a5a4e840bc80c3210e547c1c383672aee49dcaad846d08ce18bc029808f1a260052843c1511a3a4d14020942f077e033c579832f14d541f62eb87e10c5a421c624907ca25f505c0904e1396f20f5c7094d1d9a3a0542895cb5b169a01149dc4eaf80ea3b14aab4d1d9a3a214c757512583460b641b383f09a3b214c5d9c151001a208c2ef93211766347288fc40d002943d6a0e8b989c0f04145768ad7169e0cbc4e1824d0cea24044c98b5b17721b144228e06860b0c1412d50e9900a3ef4373504b967a2afc5768e8b16013f9e7f390218a7e197a80fcfe71a9b070c3314d438c220b5261bcaed186e2b1ca648ae89763407c3098bb111591e6e5b08b29158a350c3cd89e712aa35345794fe78cc6437c0f14f45893614ec32f4ea98cda262a700c805242620226f1c6490f0638026c1c3d71e8934f63c38789002932ae9bb866297cf2c8c56683a31641236e62b88da949b1f8432647a98fc21b5c32645db955e357455845a189be4c6a103c331113d04162ed8a4d26224d5c3d485a1020a1b746f182072372188c5f38cff0ed63edc75b87be949b168408286db149932061fe823e949b1b746f1931126ae1eaa2edd3570b42041436e8de326221fea2d0c5db0b4230c43d4847c90a32ce42b68b1e8eaf2b442b68acc8b4334f42ed81050db61b7402a8de310a2360c2ef8cab0eae29342b9820716722b4457385a1190132ae2ef88510fc237dc40482070c4632ac09e85969b07214408286db1bc61b7469e85db199a2f543abcb2d16162b3c57c8c5f11fa1d5c5724ccd8fa61f3c2b98b0d15a2333455c4b6d966e15cc5a142079bc6081c3d48b4d16da041436e82070f5234f47954b6d840e1ea457981050db6081c3d48b190f52041436e8add11fb24145e588d9120232c4336824d1b42086c9d984a71859081e2ed81050db61b746f18d3d2372081c5878b0b161a0ac42b9866d22f1081e69e81050dba378c428820715a62bf459684891d7601a47db42079a7a041436e820715f22b94a4b8ace840f378c08286dd0bb634f447e84890cda36845688ac70ae6081a47ec993196e23f42b98ae70c422bea47ecbcb0cda46e444d47fb95e62d345838f9b15b91efe5968af915ca3e6c56747ab961e2b8457a8f9b15951a6e58f8af7159a3e6c57145db90a256640a845879046161c2cb4279965a113c2b98b38820b214408288050bca214408288070eae176c1c641058bb6360c657885110460684756875724ba1d0438b8de3268a46e47db87df0fc2041459b8c310faa248c44d890913262ef4a9082b104f21a5c3df8cf28bb7360c657885110460684a9090931b061d04428925d0f561f7c3ab91b91bc61d644118ead0bb63edc3f0810518621f5447e8caf077e060c618869a8bb7165c2ed859b0ff6177c029924d003a57c24fec0cd011d1eae3d58851100a172c2eb815118611eae6c18caf10a2208c92e87ab22da1d04402904b0eae0efc0c18de30b96380c2eb869b1d5223ca34dd16d23721c5ca7e855d22362db444e87d5113e226c4878909117a2ef41cd92a913fa1a6c10581e905722274487839d0faa242448d8717047e0df412180b921d20c3420f80a1235e44ea754d1b9171621e487a8f2296db40842ae866f157a34cc590469b8d363a947f347ab90a2360c657882303422db43d58be696db27145b68eb894033aa44e28a00a2371d5457b5021a0422ba20e8c83d03a220ea88bcaf50f5e2bda889cb0706622bca87ac66f1ef511f623e8b28a1d70e1c1b550e983ee457286fc0752559436636895d4a1a72b543908ad2a18b19e449181f10d91430e1c2948290430fbc41050b385263ec22d8c8450b9616c2849c85321dd41ee3ef88451ffd3e762e5895c9dbf172c76f4b83803a1a0c8a0482b88d21ada3aec6d51f3a1f5c3ec875d10560fbc5c150518dae36da1a2c343068a023a826c8eb07de31ec90f40ef81de023a3aec75d0a81271631d89c49f8b0fec7904f998fae1f64ae04f878e623ec2796c7e11c692e0e1c49350898f1b5ca9a8f350d6a) (ReplayFast.packedGroup 6 0x44e40c18b71029a2e7c2108d8719ea048e0918ada854b15b4307845318c1048e1df87e3139e2e2c3a3874b0e9219fc1028bc5081656440918f85011e0d241158f1905521e34770836f15e108164e78b8b13ae2f2c5828eb515161b0435e95b6807f16942e085a501e2033489c87490e8e1cfc33f859508e211ac22087e3241600fc0f9849b054a0812220c8592326067c6554205840a19249ae4205819a1d2433f844112d2081438a47938ada183c2848c608b4b1d1c59a80f116ba169456180cd168215cc39f8b5922721c5c3c989d113ae273c62589bd171633dc60c8dbd02221c2431385ab162e2b0c0888aa514da28bc0c190c11f2a2c9c36091c88b4b1d1c0668b4101e22d7439f913903c2060c38b951116b22cd43f489cf19ee30645c589d7179626f44e88c4b164e15cc5528a6d145e1d9c8e48775112621fc6a185a526a61b047ca45a599ee30642b985a512d5350e3f489cf19ee2e2c4eb88d9164e04a459a8aa5145e3fec85492870b4e041c02585e308fe379c6ea8adb009e448c0a784492a711d9e31395da81e303343a387170cfe0c941a180f11a8622bc5b086d715e6360c10586b508922d0c59486110ecd360e89e8b7891932d0c59486111b0522be38b873f0e8e44e40c180cd064a0d0c07886ed1a8630c436b874912ba213435588b70bc217941fd9411237215a49b884b9102a279c4f089ed12aa22bc47b8903113a242c43b84ad22364aa41ce839b2ac2108c210904b03ea06a41888317052e239c464888b03b635f46998ae09a870d0c36b8f9d0b9603c40748ede83e70d2465a40f186861b5c192874b2272175c7b7859703e625740d18f1901e11ec63d880f0833306840cc8f1893ff03f455f4495819e47321a1c747019a0d0c192874b0e7e1c5c61089ff22da2bcc5b084951edd30865ad8c2116c22bcc5a18add1a862ca2610cc2116c1354e0588a7e984329c45198aa915e62d0c56e847d165218441978e37080a00c4201927f01b21dcc7f248db8b12236c13547678ece4872600c7df126a565423a49f393da033c43b909903a610a232acd3f1619194e0b58478898f16a469f811115650d0e3ef832522721d2439f884d068628242eb8c21071a07845d94343909a1f7c89c87490e7e0d0c0f085e51ffe2eca1a1c325116e46e4355884d0fbe44e40c187490e8e1cfc38b92110b9627cc32981dd10761e2420743258e9644e43a487470e7e1c5c33f83250fbe300419683410686213426383af0d560cac0288f6f0402354c0ee840f0f12256c41d86230ca6195401e8e071cad354e3ef884d0866060c10089f312ba1b542b490df0c46354a730cc711661354e01e8d531c0f381c4f349f384021f7c42684330bc215a46a989e713d225544818961137a503c98682b121ae27cc2448d3f0b56188c3e381b910761dac8e44d539aa6395e8ec803d23c62ac4564896515f1381e48189611aef34fca074c71966a398457c4c01864a1f7c65a48b78fbe2134355840d081622da382c1a1033e0dba355c84d0fbe3e8c41e87891389111672b8f47011d0c9633f8445068257043a495c500a249dc066874b22721d1c38b8f2d064a30c430683fb1a2e324c153878d02d6005454f86af0d5654f4380c5e10abe1362306cb6116522d0c56e8ac5166e044412686110702425c409432581f6175c1928a9e888b11143a3873f0cfe54a4263c387046e131c2f28f348b0b37cc56244459f321d1c39f9528819b04040208b5f0e8e033438b8041160e4b0c5b040efa4ea03bc1b5432184565352080c74b020200647b78150820344e408086e502a1040689c81512a224d1406680410202175c3dc80f1888a2bca066c74b227205cc2c280cd02a254449a28f6f01e248dc78c40cda39e188c2c2913902e6010433f862d0c6618bc00a82a70c1613e43808349064233649e483bf18e22d7c5798b370c1a023c0668107024a37249ac8b288c1b4c64a184585a27205cc3a58c010e0a183489c81730e9249dc1a09435131e161400a4c018cfe56f4ab345858cfe01042c2874927be55521a4c347069116063e788130b021a524f5c7ef0d3f275c4e7852f17962e2c67b93011b4204643e787d1231e3584786889281fb17945ad89eb0d3e2c8c0a88b3d0ada03f43ef884521f634148748e0693d727ac4ae8b5a93d71a7c0a88b3d16462d64308856d01fa2c4c0948a9d14ca289c6008b311aee27ac775c7d1091215b44af899323cd35de34f8b2301fa2c4c6008b3109122d6c0a88b3d16b218442b68a9d14ca289c4728b470dae2b5c1d7884d15da0f5c80880e11aee24044c98ad7049a48f436583fb0ed63c826bbc3d70ada312c65b89231df635f47e0867923c130065ad87df109a18dc72c915f187d27ae62580070b151a7e3188aed0bbe27ac34f8b5a93d72d6c4f58bd7871630024f5cb5b01fa1b9c42689eb08e62f5a68cc6370b69335e244857320b12f5e3ef85df101203f45d981450b2d2ece33186690c7615a225fc573097d2e4e1df8f5093d7177c2ca48dd819e38da3aed0b514e6493438645e7865e19b47e944cb849a4eca07ec0fd1dea21345ad40fd81fa2b5c5ad8041167a1d741fd85e7168e19b42658611164621349c88bd715da2cc41eb85731c29132e56b85e7168e03f43ae8403080a0fec5ad8041167a132c3ef824d072a335c57683890682)) (q (ReplayFast.packedGroup 6 0x1f7c3798d1515ea2ec4558804115f62be4a0c8573091216ac4b1896717962424323876b107a0fec5dd8a09070e46e2379c6f315622c1c564864b17f62be4422933d12ca2bd25fdc84d0fbe18dc63c915f26852116564824d15fa192c58386f31efe2c142eb895d109a282c58086e724d22fec25185bd08221aac3b983fb1f66339a379c64b160e175c57e8ac9075e2b7c8dc86f28c972c1c0a88afb15ee211458286110c961f7c57e866d1502292c2f0884d100a380c3708b0124d242845648d2f17f60c644f389ed08b211443558989120621dc1fd8c03031a2ee419d821897f72bfc3b68afd0e321044564484595ee054457d8afd0ada192c42287df0cda178413e880510461b841df8ac91c2a4b7456f464b82a22bec57b8afd0c96381c582884517f62ac440f827d24b2173c56f4e0795ee15b457e92690c22445a5fdc64b17af1f7c4268b988c972bf40a88afb15ee0414582861110962bd422b87df0ada1ebc2c487170e42254457f8cf7122233fc3be8623107a17ecad684db2526192a5d8cbd7160d2e263e886bf06fd14f62b480970a7a542a4b7c34d16022c1458383d716f62a1c4f38ac911ee25bc3ef884d1dea345488d496f8d162c149348b0116f6279c4c48a0d08922bd473d812115ed16c610a8bb122690de62b38e5684fb16c45818aff1c0e390c57c827d00822bec2b984a306f241348dc911086f32bfc580876d15fa1c64581943f0fd6455c4e889d712de14244cf89bd01e62fcc3d0855717122fea13ec04115f615cc581884926ae159c8dc827d138a1e141bc8e3c9caf1b7c75c43798da23f0a13ed35715be09f41bc8af69c87381c4248637268200cc2e48e430ace103c0e18e529c8721249a080330fc618dc41d94110f1d381e2d88b0310922bd470393410066390c9ab904d15fa49ac63c943f08ae2bda721caff109200cc9a0804115f646e49358c790cea496c57b4e078b622c0c0208afb15fe2be42b9921f1c0e40f43a891b91c7b477c57e4e078b622c0c9ab903c91230cbc92d45b180822bec4248aff020a2c047038afd209a16c456f8af9112215cc57a921f104631ec0d08fbb0c463a747d186650a7e46c2703ce071d3a18dc31187df10920744345810516022bfc52a882313de0ebc9b28f7f253e1c9457b895f0bc232c48584e07820a2c0457f87190d1621243b5921f1d8a295441189ef075e14747bf913f15ee17842e594fe9b07464c411881f03462e026c0c6371cb1350e1a2836e995715b42fe85fb1c3e059c04184e48c97192432592e89827037469b40079896001c8e64bb18f9e1f4c7ee4a77938a20fa064cf9d15f2041458287df00822bec74d8e030bae179457a8af715620324aef89651591032656f91b9019129b689c8e44948b36a4879935e93071db437f4981866e218c42f8893275e36024bad09108b925ae2ec8597205a03b229dc5690a7618d42da4969894a16224adc8451e412566a3e938e8d270094349489582323b6a0bbc33102ed20d603189748f270414874450f8aea143a374c6ed106916ce33695dc8b4b03745d8400180022562281c7d1231d138e33685b2899f0094374445380822252208c66d22b5060602084e282ff0d1420840f38cea38f2047c0f3011d05be0b7808e82eb05d404740ed81da023a075c0eb011d05ee0bd808e8187030c04740af815e023a00dc01b02fd049e00d8180803300640bf41238032049a036c06d2435033606f89828153153c0e98660808719fc3f1895b108500fe3a380f116ba169401f8123019a2d04593856d0e7e167c5ac8aa514da1c5c3f489d7137a02a43078793054a318474b87a70f3e2c5c2248adb06221dac5b087730db2081431b8453099e010c0d3886d130218aa021c67f0086256c72c44cf8abe125c26744538fd215b43078c610a0629dc4e8420596c21f8c22940a98e8e1cfc5ac80f116ba00fc59387e913ae26f42d281230e2e2d843f180a90f4208141fd84538c6e3b9a102c7470e7e2d644eb89bd0e2e1e843b9877513b621dc4e78b8b22722a945368a2f0306109c210820515e20f4c5228d72840b16943f18747019a2d0401f8b270ada19fc71a820481531d1c5ae8b6101521d1c3f187e9139e2e2c0668b410ada18dc77383fb08a611fc36085b7020e0e02229c7470fc63b9c1fd8205139e2e2c4eb8bcb13a2390c3f1867f0d7a248c1978e3515e111060f0866081531d1c39f8b59154a29b4517913903061a2c38b8b5d019a2d0418b888708a61fa44eb89bd0f3e153c032894d16c21f8c4ed887713b232b42b685570c6e110442183fb0cc2074c0f080a91585114e3f489d7137a1e7c49489d1124215b42a987c70a4a149c61c86790cee180422e886301663442091c74716c217243a3873f16b22d7459387e913ae26f40668b41154a29b4517913903061c5c58b82a5088218dc09144418ed61e243c3879f0f4200542a981a70299048e3a38b5d019a2d0439f8b59162e0a943f187e913b621dc4ec8cad13ae26f42b68aa514da28bc89c81830e2e210c1fd85cd1586048c8ab87a10aa60c5c0a681d70153108c2208af101be02a4a784441945e2a945cf89cf1716275c4de8a6d0e2e0d3460983e082471d1c561873f07f6276c43b8b590882075c21384230632048a220c7470e7e2d643b9877515860fec4ed887713ae23645528a6d145e) (ReplayFast.packedGroup 6 0x1aac58d87c9165e179455b884d0fbe1db44148ae50de629da414cb2f00822cac06f91cd12aa20a23e4c6ab0b962cbc33a85e5156e175c58d8201109a2cd40828fa326262714379882315ca0efc73d4721938a3e8a379c6ab0b962cbc2eb82010de62cc42a195df0cea310c813934a8b8b17147b946f38d56172c59785d71636178458582010cea1bcc59a831f0c3e347c8708985188621e2379c5cb0bc22c2c3558b2f0bae2c6c0208b2b040221343ef871b0c221ebc68f9051159e1bcc1a0883d06060ed418c8efe8de7172c42687df0bc22c2c2eb8b1b04021aac597871b00822cac30887af1a3e414456793670191174e5538aec8a631784370895c8827175c74d933d10ae284463c863729ee4d0c24d94a30826070454187b30ccd091e6588695089249920efc8570de507764078ca3101e07747208f3f10961f7c2e98e03182107762e98fb71a0e38f479f8795101e328c0208c9b183a077486987eb13a2275c639892111b22f2ca3e87c903be31d4308856d2436321c6308d3712460b1c6aa8065116a26ac4969205085e133c22e81eb048e1c8480485310ef5077e0ef880f0fd6273c67b8c1d1946010464d85d3182238f479f8567109e175432f8c1b138a333c1708c1919aa2ec62b98627021e16a20efcc1d0f923edc40787eb13ae2f2ca3e89d11946010464d85d31822341c79f879517fa001c63a85dd03bd1f2671e807b00fa01fc66a41df901e1fac4ed88771946174c6088f3f0e2e159c427928318160f5c32f8669138a074c3c28429061a1f220eecf3f0ba6304436f880f1946010464d8fb70e2e159c4278eb90f8627143c19255002a31d4308856d1aa2302c0ee85c9199e1fbc69b8db113a2033c1968c73102e45341df840d076a3ccc1b741dd901e328c79f85d318221b7c42785671d72271438b87c30f0600545d8866703ba077c77a8078983b203c651804107b6326c600c61718ed2a4e31a92c88ba73d7c2e9880f0b8a39047db8a93199e2f563f4848913ae273c5e58cf72b6e364a549cf3f109e203c2e28e411f6e38f43f186370fe2275c5e59305107600cc6f183fb0ed6005404e86c30d8a069c243825519a9174e4078a930ba6328c0208c9b0ada170463a4bb58d920bcc3614a93901e333c2b98ee08ba7203c79f8ca30082326c2b68c751526165a2e2c4a31e7e203c76f8ccf0fc22ed464d85d318022f542b68c750b8a336c7004bd598160f5c5fe8fb71cf62f5463a4c019dbe333c2e58edf199e1f8479f8c1d21a6203c76f8ccf0fc23edc79f8ca31422032475d847f1a31288610c826c9423212c2a18de31801255e64f858906720cec4ab8b9b1a1e28422e9cedf199e1f8479f85d31442302c42b8d049443288476f8ccf1e16112422b926518e93c2e1eb8a211dbe333c7db8f3f188a086cafa90d29deb01d4702c565227d2ed638b8f3f1dbe333c0a887e11c0a2ed276fc80f1dbe3b8664d804119453b7e40784891f6e3cfc2b988571dbe434c6d0896513262ff465189230fbe0cbc20d8c0a9dbf15cc40784891f6e3cfc0fb8bfd11ea257c65195df1f56302a76dc6171e1d39ee1978c85990a55c2721c84f1d7e271441d4e3d8e6a1c9c5a24e159f6e2272703c87912a2473268ac611022223d483a895f0672312c62a4a218fce3cfc0fb90d3049a203c72085e5168a288465b8d1507125134605834b06ae270c0678ca30082165c4284a21901e390468a899312023edc79f838b07122884605876b169a48f44258fc4800f18440034d15901e390479f8ca3109617943ef880899b7212c6514869867221a266accd5168a1cdcafd4cd58e521c84afc4ccf965e1c845964c7596421c8458f4c1196221c845874c0babe62ba25fecabd0e422aea5f6c9c510812ec619192b494971fa463a8ddc93cb0cbc1ef8f0b18ed22ce2ec859c908b19b46588c73124632441a7c34f10291d561eb921a8c8f10140eb84268bbf3d2c047441b8bca3412064c64701921b5466a432b97721f445d740c988361d541958af908362ec456485e515ea177c0a88afb0c8e46e466b8aff108a2c04367885701922c1a422cadf1592093418c8b070fbe2134355879307f62c1425c89e48657106c5d88ac90bca177c57b815115f615b432387e112de2c0442291b907462c1c57f832b1969211620d8755875e2c1a20dcaf50bbe2bdc0a88afb0ada191c5058a8114962ac4029841b0fc2172c4b78b010eaa57b45648047049a375446a88d3189631cc603946315fe35a4582861124360f6462a86790672248a3aac647108a484220dcab115ea177c57b805302a22bec2b6864715f2506424489650b562b244af89672bda32dc459890915be1d5408580df08363eb2504c6d5199d25be3678c108bbf177c580896f1592282412686470bae41fc57a86311562011c4b28dd515f2234c3f08c0728c62bfc383c67f0e0d2826583884d12de2b242ef8b01049a191c5048aff0eda09f45fe4a0996020c6456f8fbd160a12e44f283fb0d55177e4b78ac90c8e1b3c583884b267a3a6c7eb8a0915ea177c57c8adf19b62ac2504c6470d9e25bc5648fd720fe2be457a863112ca2ac24b7c6470dae175c6054845909a2c1a379c5d71019192e340808e8c8f1bcc583864710961b740644647960e21343798b070fbe192c57e864717da17144b78809070e2b7a323c64b160e)))) (q (q (q (ReplayFast.packedGroup 6 0x18449e286770896327a2e2c20110522e440644177819a00f442687df020a20ec2198fbd236101c61c180cd019200f42e585d7040217842f2884d0fbe01040bb88af0cfe01c4a148ab31b3227144818cff12362c4c2e290511ad217dc58b45c5959639447de8b1682ef0cdc49186750faa44a455e407189120334064833718960e0c2e5803d07f6175c10085e10bca0104457867f285201c44e28c8d19fe05dc26290d70b5623d46368a751df6306444a899b12124f120bbc03d070619fc4579429138a33fc62585cb0bae122410080cd0bca01c464680c9066e32dc1fd884d0fbe01044b189671a1e2f2c4848d9914ea28fc55c89ff1df6317c86e90c5155a41446b4948d155e27340bb43838b96033406485d7040217842f28383161e2aec244912911e90e0e2e585d704020334064866d066e248c06680c9008221342e585d70bca178410085c5066e131c311866d007a0fec3ef89011272264c6718c1f1c96283c5848b0d1566189c088810b113e41d41c18ae118ae12347f18b7501a6318a2e2c66d0b891bce22b84891c9212ac3cb86948b8b257c06680c90b96175c10091528503131433683371741033645b85c5019a00f4206840b002a21343ef89c510761e0c3b5853f0b96175c10085e10bca01041408fed0de654cc76291970cc91bce5938b17285e30d494545c5819a21343ef803d0816271441d840d002a14fc1fd85cb0bae08042f085e5275a4dc482891d88503172c2f085d716162cac58d8b2f166a0c7ca9993ad15ca1c5c68f832f1e71033601e840d0816005442687df138a20ec3c1876b116e0fec2e585d7040217842f28041050203344c9899918e622f426285c516562c6c6fd8b2e8b8b31cc262899f0faa1c6c66885c5161237ec58645c5898a12242d58c6d0bda38ca262cc151661033601e840d0816005442687df138a20ec3c1876b0a7e22dc1fd85e10bca175c2e580cd16622c8c55f8b1312ca31047248ad7282641445a340cd8bc2172c01e840d0816005442687df138a20ec3c188b70ed6175c10085e50082176c2e28b0b156e2cbc379871b098a0334a0945db8f6a2c822e2c5e10b9600f4205884d0fbe271441d88b70bae179410083fb0ed6171479b87d512ce338448487d11ef517162f085cb007a10342058015109a1f7c4e2883b0f0622dc29f83fb0bae08042f280411622283c5428a4f161a2acc38d86110cea3104a31881312a649fc5708acb13ce27b419d833920a2255443b8fed23da4afc8d74281a7c20a045888b0b16262c3438d84c70c223862140c5db27c20a041eb83d92826171459893e5169e2cf455f8a65144e2a7433a8d148b8b4f843798e8f098a131c7f6895f12ce414463989091c660cac56a44c5898a17122edd3e11326266463988bd098e2cac5978dfb16610a069f08281132626646398921133e22f42638b2b165e2cc477686110bf90a069f082810de6176c40b941313ce25544b0858b098e3ba2379c611165633ac59d428196622afc1408e491fda2594576905115ad176e747881713ce25842638e7d098b41449a5403d8b96175c10085e10bca21343ef86ab0de600f441e85431f461dac31189c50606131c9f0895f18e6057c18f834128860ed41df87dd0cd621c45888f071625057e1008fa30c46131c4b18bcb117a4f840af941327ce3ddc41183bf1b7d057e10084c712be312c45e93e100821c847bc8f771a9e18446368b3b1ce22c3201ec6f30d56172c2eb85e10bca176c01e815f0192080402091b90bee13149ec87d48bef2c345708b091d162aca0afc03d0bb61e5406486f30d56172c2eb82010bc2179442687df0082131486b84c70c4621043b587d50cea1c6c74389931e6e283c5428b09161a2acc3088bb128c60cdc56585f720a20f3c0af8fec8fab2c4471f8abc8f93184462a44c592be3a1c4b18bcb12be31cc6258a611532288c59d8b1116422af43088489218a31541e78733103100f62ed879501921aac2e585d70402178401e93e716a63a1c4c9403d8de6176c3ca86ab0b96175c10085e10bca2134020895b1f461dac3118823103e0efc38b84c727c2257c262861f04f24a3c01e44c5a3721c84491867509891c8657586752465176e06485db0bc22c4c0208b3d0bae2c8c3558b4f0de6172c42686750e421f245ac942f0c223b723e4c95b1f461dac69847218d562d3c33a86f30bc22c4c54e8a2714ca179455f8041167a175c59185cb040221343e489c30e420cc45ac861f15d91f26589895f132634fc3118db310811c863088c4b18e6270c19e8c55079e1ca440c45db81921bcc35585e10bca175c02081050bb62d4c59d8b1116422af47458aeb2bbe259456a45db8de6172c2eb85e10bca213433a82010fbe0104390880710f2227c3ea87c912a223cc45588bd121223a440184c7095a188c42087850f0600540d385db10532ab471f8aca8bb7435c08280c91b6e4aa464083fd1b322a2c12a8253291a2abc53a8ab90bb6045c9af8ff70c22306415c901c900f0cdc06447c98fbe227c45e84c70c4621043b588070dba3adc56547218cea0324100824d066e227c44d88bd1796131c31188410ed65022379c6ab0b96175c10085e10bca21343ef804116162cac58d8ab7165e19d43e486110b8a1bcc598854301923a2c57290511c8e2b3a2a1c84d0a861c82379c5cb0bae) (ReplayFast.packedGroup 6 0x32419b804103a20c065688aad159e0a062b9928883a3032419b8041177224144838bcb117a518c59d8b2f157a2d4c2b98dcd1efe2f9a09ec7df109a0e8c2de4123808203241fe880f1cc2048c8da8b3d15ae15cc3368e4682470f1c4f389ed120621dc9868421063224f455640db819a19b4091884d0fbe00f44ae83a30192036c570813d0dba2b1c75d847f09123604572413d8246010457387df109a0e8c064803d17322abc0be86230c6e2b942b9927a81b703343368123109a1f7c01e895d0aba0e8c0648041027a1b7487a817d0c4618dc0e88c311efe0a045958b31156e2c2c5468a57166a15e41e0872b16f6279c5358e131312036c10a8dab14490a062b98b411522286c59e8b0d15722dec136cbab13cd074606482810cda0ff40e88b0b25122aca0e8c66d03a2121c2448483151a285c44e89231902243c480897e83a30ff41e0866d1d562adc5468a17124647e473d841312024aa47bf8b3482fb2104a08901e827b0334091884d0fbe00f4404895d0aba0e8c02086e7071a04f40be8637150630fc67f83fb020e3c7c480837c827b01043ef884d07460324136803d101215b42b981d10c6e2a0c61f8e5929ee0fec09e8cdd0b322f743ab88fd161109b65868ad111fa317a0e8cb0b281e23f4567417d8cda1b9c082919b01921efc44e889b124621e43d5890f177a23645e5890111e6122475b8cf11b5605f4a3e8621181a2ed410a821d07fa35d46f281611f622e7c2268f9f0871048e42687df007a25741d186db04da295442687df007a2024298826d12b607449b98015071a20ec31b830107f625742ae83a3019203340208823103e1c5c5c0818303c2068c33484c1099a16740a782010d36041c3a281231a4202bc38a866b1c8e2b1c53c8a4306fa33eca1d426d8a6200f44ae86db109a1f7c404855d07460324066804104da20ec31b838d01fa0c3c2e28ad1159e3ff433685730bdd17163ef884d0746032480186ab109a1f7c41d89c5060218dc1d180c900821c5c395870f16822cd433583838ae6391a187caf1158e1cac2e9426d8a6200f44ae86db109a1f7c2ae83a30192033413685c5061e0e0a2e2cad715aa2b3c31b85b91082041c1fd8e5908fe4bf2187d1ab061d09b6298803d12ba1b6c06480cd008250bc7db826d07070e0c578426d8b8a15cc1368ad08b8b17142f7c879130a278434b8b7b286d17167cd8ad68abb1f7c42691b9074720f441d840b13890e0e9128c36861f2cd4598933b165d09b65a08b3d26762cea066c7df04da03342a18e430f064b82066c87501920334136810516965134574834b00822ce450f8a5d152a00f442687df12ba380436e812915a64424480890318e632dc4868efb12363a047e0935f1bca07a47d8816102c6059430a885f10c6206446188e30e4e076c14b830f083d0b5e42688231efe1f7c01e88091d924c842ce81450e4909b61368b47019a0d2c50f8a95007a21343ef82d7116e2d141d189c315a624044af899321ea14c455d92fb161e34b459642d785ae2d2c066884d14aa03240208b390aba243c0668ae910ea37940b2816302c20f0448d884d0fbe00f44048b47143e29741c186770cf2217c46185c5293e0e3476b841e8b8b1aac42687df086600f402090f50a62407c311863704f10e0e0668ae907820b5c5a5826d069621343ef88791c8e23cc56990f50705157613680cd0696157445b8e148abb240c47b82d716960334574803d109a1f7c06483c1070643ec8844383819a3dfc2ae42d7819a513416b8875168e0b5c06480cd15d227340208b390696287c52e8a951f520e0c376826d082619dc33c85c511ee240c1ab8355289e02c442d45c5921e279c6f28f8716f1104e4e6823f1246227443c825504a6246448789e711e635bc1cd8b7906ae062c14b873120e509b6020826d16710e0e5a389cd143e297454a8b4503ba3edc3b686e9148a4df427084dd21650b5e066804116720d2c45b8fb728a2279c44e826d90a215cc5fd8b2c819b00f442687df10120e1c56980cd169609b45a382d7116e2d140ee95d285af03345a5803d0fbe09b45a3884d10120e1c5699159019109b613683fb109a1f7c01e8809070e2b4c1d78abb0082380c587824d12ca2cb450884130c6e03244288cff066e0b5c5a2426d909a1f7c41f884d007a27140668b4b0d5607743ef8809070e20f4a4c876b1f6e553c5a340cd909a0ebc0208f7f063e21441369341019a3e8a136c3af1efe0104428831f109a01c418480331d3a0336311844e80e30c7c426803d0fbe10cca998105138a20ec6fa874f0f1d00f606680c9007a0fec2e585d7040217842f2884d008201c45858b2b16362adc1368ae51d16037c59a82071a3e207c1c1803f165d081e336845718b2081a136c5cb00e2033462185e5156e175c58d804116561784585803d07f6080442687df04da2cd482695331a3e1c5c754426d9886032452b8a17151a18444728d1f20a22b3c023824d232208fc48089050cf2312c46c87c904da0af4137438394ae285c5468ae52b0e037c1e08d3311e623ec485891118ae37941cd858b0b1a17bc2fa828f052643220bbcb09163a3b445718331122901c606680c9007a0fec2e585d7040217842f2884d0fbe01041c18071115a24044af84c70c4605dc19b85c520a252349548d99095a17dc53a8ab90c4a)) (q (ReplayFast.packedGroup 6 0x571a038c7e10b96580c02a807110a61ffc06d81070b961f8401e81232a52571c09ed02d03e5048e01e8b6115e600f40a88add16862ca41eb8611102e425c53140db9a1616e2038c7e10b96580c01e880900e232cc2dc85bb0a8e18d48308cdd0936007406d866903c20514108813d0d6e2eb416c8827024654a209ec71718f63082091d4952b8d036e2b4851d00ee2eb2038c03d15e600f407e87e10b96580c0838071275a04a45b08a7115522c6456e8a6307ae1e2c18c8901120a240c2028403196e2f2c48d8bff180a10a4447818b0d8d01c601e87e10b9654a43c98e82807b1f7c426803d101203340388c3f027e036a038c071109a033401e87df12de03f420d895d0daa1b5c0ae812302be46e4020876d0cea4f5c0be904903a22b8409e8ac683a319d43b6948115962454568417da43e4cfc475415f80e24eb4091815d007a1f7c4b780cd01fa213420d895d0dae1b540af8ae1158e04f4578415f80e2048c0ae80cd007a1f7c4b780fd12ba1b5c36a804102be2b2c56884890ae6529a0afc123007a1f7c038896f275a057406680fd12ba1b540209481162e2d041978cd682470574038884d019a00f409187df12de03f420d895d0dae1b540208a611532288c59d8b1115aa2bac244832f049a057c1d193ad0ed62d4c01886cb0e621ccc4c9899b122a31cc48485031a6a05de30b888682bf09341978b110912288c54c8a61019246f41e08c5f1d76240448286770cf232dc4868bcb1f823df41cd9271180a23840b190fc82bb048c0ae8b2e824701c442687df007a22dc35588af0cfe10cca14812282bb01c442680cd0fbe106c572803d12ba1b5c567896f01fa5204a318b3513364eb4484940e81b718dc33140cd80e200f44ae86d5109a1f7c4b780cd116e1aac457867f282250a44e2901e819b01c401e895d0daa21343ef896f019a18dc06d817d272a3f9a06dc03d109a4bea066c071007a257436b86d50fbe25bc02080cd15ae2b3c5658ad115aa2ab479b84890ae6265a066c071007a257436b87df12de03345978b3126260c6406d95172a5e26ea06dcab700e200f44ae86d516161f7c4b7884d166a4eb48268f7f0192561c5728b1b078234cc06f88fb195a26740e987251765033606d8071007a257436a87df12de0104066815d161a2acc58985730eda463458b93ad209a3dfc0648ae102ee0cc41e08c8482bb036c0668071007a257436b86d5109a1f7c4b7804102ba03241d193ad199a1dac8ec8ce1027a266445e84c482bb122406d8eba827b44c479b40cd80e200f44ae86d5019a2c4206dc03d00e2257436b86d50cea2c4456a8b2f019b259455e40c58eea4ac2038c0c5109a1f7c01e8809070e25741d78071027a036c06680410dce1e143c187b3138a005433381c30a860742091c9c51a9a0052062c0db007a21344ae80c51f460c2409187830f6608ec00a4123909a00f403880db17ae408480f40c5909a00f4038813d01b6188c31e89c510721e243c28bd702461c84426807117ae3edc09e80cd02ba4f840af83010189057e22b815f1615057601e807117ae3edc0668f7f285e44540624123808230c42cb859525aa4e8c5d94071827a036c0208071138a1e247db853102ba0a24064812315ce2b1c1c18ae482470a24064884d007a14c406d8071138a1e243c2863d027a1dac06683af02460c3c41081e310461c944f74289909a00f406d8071138a0c0c41c863d05120ebc1a083b524ee4d942b186688513036c03889c502ba14c43c487850ed603345768ac701ae10420aec03d01b601c44e287891f6e04f43b580cd0082057410d82890fa630c47e7917a8513057442680db00e227143c48fb70f0a03341808d1282bb0e344d08289019a0d3429880db00e227143c48fb70f0a0b8409e876b109a01045678a0314f2290c5688ad515ae15cc2c9905d17e61c6456d84df09c2137452a839505ae0cbc44d889f10e60cbc2b9834d042a087414a8cf311ce222c433808701c2057408b888c871b0334426853101b601c44e287891f6e1e1409e8041071a086c5678ad10ae645ca144c84d0a62036c03889c50f123edc3c2813d019a01044f3838d04362b3c568857305110e364c4869706031c5c40f942e8513279c06d8071138a1e247db917280e3036c1808309007a21343ef88090a620a2403883a5081e25e41c643a58602036c01e884d0fbe380c45b83a523610a2601e8531109a1f7c701830101b61dac221884d0fbe00f42988e0301b60c04184813d0ed60334064840f0386199c2a7830f0246106c07e84b905110c3e56d866d074d0c064268fa285ff0c24a42413d909a1f7c31b82fe81b721343ef91ab027a036c42687df007a20241c3895d075e0e8c066804103a3032419b866d0dce04141fe919b06020f1c1fe866d066e09345dc8e47120224146668cb1121a23645958b0b151a295c55b8dab073a15e42bd804702c2288209ec0db109a1f7c01e8809070e25741d783a301920334701813d02463a4c311830f0d56256c56d8b5907fa0742187c0db019a1f7c42683a301920cdc1fd803d12ba380c09e80410cda0c3c59e89ff05022cc2187c66d0fbe21341d180c9066e00f44ae8809070e380c1d7813d02463a4c1fd862300820c3c2098bb9120e22f496e8b35158638945a04413909a1f7c01e8809070e0ebc0208300861f) (ReplayFast.packedGroup 6 0x19b45548a71168611f43088ded1a5e49fc4f389ed08b2114419d898910ee452c86d407186823d1c038844505523d94182820880e30d043438b7f011e0dba006c14b0db601bc1d285e1069a0574006873b00e2099a1d2c6d502961b5456e885310ae2d845ad806f063219fc1a186b114121acc22481511652082c5a1847d0c22093446d438fa7062352189c1050e7601ba15cc70f0e26151427d407180e200f40378af305721b5423883431d090ae601e8b4d15ba01bc0ae885328c2360c0648b6d1f35099e23e87fa8297099ca9985e1100a099c0a5855f0ac62034038803d06260ae218fcf6d0f210c4e3ec87d700de54a417b9277062649bc00a42b98bc220143f087d90fae099c0a5855f0ac62034038803d00de54a417b927724da49bc3c892810e1a48bc26a426784ce178440687f7007a0eca006c00d02a1099e38b814b0ac61784038803d100a53943eb87d90fc2558c133907f068605443b295290c1a0b4416e8d4484cf1d7c3b4807305b60b4416e836f2a520ed46918fe1077650cc4fa809501864a8400d414b8bc220341338667029620143f08d8a84cf1784406826724da00f42f084f284cf17847c185e1100a1f848c3407190ae178436d880d00e21fdc01e82f71c0501c62b388570db617840288f9309b210ec77a807108f63f5c6c5407190ae1b6c2f0896f1afe5392037cb5b16aa0c7c4f3898900de2bcc0388267163240a456e8da5169a1b54812426796aa0c7c4f38b5b04ce1f0456e426784ce01c40378af3063e279c25e838e84cf01c418f89e7132a2d545ad87a9057101c60388267040201bc5798b55063e55bc4f3426780de2bcc5b08b5516b61c6c1eb832f14d6033c9a2407180de01c45aa831f13ce262447b80fd16b62d842e5871b17fe033c2cc90ad089228345a640718b961f845aa8b6100de2bcc18f89e7131201c458c8267074a2d34b0195c6874b172c3f08b5b1b4a2f2456e426796c22bcc56283d7138d01c60a88b4316522bcc4aa84a3071e01c41338ac4818f30a45ad406f80de2b7418f89e7132a2d54a318b5a80df2d5418f89e7132a031c037843916b617842e5870a85733cdc59b40c7870e0c7c4f3898916aa2d6c5a680c71daa2c6487080fd1651031e5aa831f16b601bc4f38995166e3cdc58c85e1193101be18f89e91346279c4ca8989146629c45aa8b5b074a1f5c3f08b370cea3cdca318b1915ba40a42508b61285e2d340378bef0dfe32445a18bcf09c20ae40f4833b018d0c7e20d831f1652175c25f8e0b08862d845aa8b5b20263c1c6b683bf00f204842cb933708ce023a20dc44316c22d6c20d8b551e0e0f645a6871910260654337831f155228cc53883a515ba1a244dd89b91312267c6b1820317de083c6aa904309c217c45cd833b113912fe79e844388360c7c5948443097b214c0908ec914a9110e18f8b2910a6048441195330a3e27ba20dc41b0c3e0c7c59485d70836214c57984bd29f1106e5aa8b5b16c2106c2c98af288370c7c59485d70836571c21cc3871e69106e7cc95c6863f15fc21c841b16c22d0c23e8443063e12f69d686d714910c7e2bf8b5516b60e945a6831f15e612f4197912a897b0e945ad831f0dc2396a18fcb55063e12f458c86e11d0512f618f80c90cde2aa45198a7121c2115c4c2898d17d6315c5f9905d0b120a3c149850509c2184c7f5444396862d541d284bd1632293459b8443275a187c88984be897b40948148af3063e2922221cb3716aa2d345ad8719074a4a3c58c443996aa2d6c38d857f102618445cb441b808234745b04413a10a39ac4af43af90c22cda1d3c0df123d06f60ac89fc821f043c0de429f853e2d121d2c3a5007a2d6a1d2c76d007a2d521c6cb590eda2d4a1c1cf4116b50db62f983a0862705e45e142578132095ca18430f87ba42dc8a142d785ae0db2002c0e5000a12f2180c6250c4e224a16bce3b06890a26341864a847711ac35b421180ee1d6c7b840cd819a2bca0e8d311237103360e88af1158e033457782110fde273c5c58c5f15be21249889461244908461268a7d140e291c3f789d7139e14bc5e58b8b15ca2ebc3e88b7706f5074656380cd15de2abc3f681d115ce010457941d1939e33dc5c58aef049a29f450381d115ca04442b991ff17623e520e8c1d10c6e2bca0e8c9d71796273c5c581d1021a042408389db10ee2744625824d14fa281c5238211013a0dec3e883390d922ebc23f85350b6e08ec2e08ae284770c4c30891cd203a04ac6b8421194fa281c52383fb15e6100c3f188430ed61b2c772847f136e16dc2e48ae083a309341c0837f07f62bcc3e887e30c6e3b9c5d7417d938a565400a40cd819a2bca0afc32d196905765b08b4d16b62a1c56e413f8b961f8498785bb0c724bc4a5184770b3103f62e580db0fc203f498785bb0c724bc48c940fd81b649945f0919281b7172c06d928301b6172c3f08d0510a600f407e96032a521f842e596031a0a214c01e95c706821f8465a40fd82a2036c2e587e11a0a214c07e803d165204e65b08b4d008a2d0c33686111a5d048ea928adc81b71f8403880db10a62e6206dc07101fa00f4579832f16c22d3458c83d70e562de433689e714d626241c780cf0d2a112410840718b961f84b0180710fc2172c326803d2a52036c316946e81b7036c61087172b8e19fc83b40db8272))) (q (q (ReplayFast.packedGroup 6 0x175c06d8631158a05743f0896f1012382c5a6866d1c0a04fc23f8bbf1c2e3aec1b28993019203040ee824681b72bcc038806d16b61aec3678b4d0cda2b7410d800d1632175c0828b6107ae179c62288d51326132c2538e1680e301c4594806d16b604145b08857001a05445a1861101b62bcc081814b169a1b3ca7c414b965219b4641410381b62bcc0a8847d00da2d6c038800d15ba1f844b78b4d008a086c3368deb1859036e594806d16b604145b081511686184423e807110ae003458c8add155228cc53880db0fc237dc4b78ac5169a0114023866d0f5e16944ab87352115036e0368b5b10ae2ca40828b6102a22d0c308847d001a2c6456e8b3702ba122456287f70d9e01146f88e1680e30034038406d801a01b4038c5cb0bae1794995406d8f2a01bc0388b4d0686052c081806d003a1e540378071169a35a433f80db02a20d1c15490390e1e0ae42a2849f24de1e4206dc10322261e540378071169a35a4064814b16522d8457983d715ba01b40f2800d155228cc5388151168611f4308921b0f360b549078ccb13ce036c1ff840101b2038410b895512c22cdc60c901c82971e540378071169a35a4081806d0cfe0d0c0a589f12a5207ec81c870f0a8a1e44184926f04d211e20a5c06d003a1e540378071169a19fcadd86b708e6061415482b8820701b400e815b0f2a01bc0388b4d1ad219fc08182310d661fcc0f9952880db1e540378071169a19fc036810302ae05440a541578dca4d6c11c85970d6e11ac047414b96861e540378071169a35a4036815b16c219fc594847d0c22052c3f98e352a51052e594810302b61e540378071169a35a433f800d16322b7435886b30892082c0a5838f0b09040e3ca806f00e20d0c5a6406d8f2a01bc0388b4d06861e540378071169a35a45b0806d0302055c14b8b4302a2040c9a241578f2a01bc0388b4d0cfe35a40ad8add06322bcc036818104ce003406d8b6100aa23740ab410382a2040c076415787ae0c6416a8d3507f627b443b842903a6055c0a787ff2776511c359426796c22bcc1eb911304ce1accadd87f30ffe2d0c14b8d3513e6483a14bc611165211ac076859684cf082c8b68cbc83031e540068071169a01b406d8b37025201bc6b48add063219fc58c8bad0d6e0b64166820b091254a45798b6115ba28cc53881810e1e2d0c3b5878b096a093420282670d9501b63ca806f00e22d346b48b6102b62bcc1eb8add063219fc0068b19158a01b45d686b705b20b341058df311aa236465b80a7123a0d540648421065a3512036cac50f2a01bc0388b4d1ad22d8457983d7001a0614036846b0a4207ca036cb2902a2037c0368b42830b1e540378071169a35a4a94415b801a2c640388b4d02b6175c0c28b3709121e5403783431ad22d8433f8add155228cc538824d02ba2b143188af329f20cbc3dc8b4316da10fc33b86792a520c643c583fb080a100c1338c050d962dc43b5885f0e1a1c3c7b280af054210f45d6426787ae264c4cd8c73121221dc69a85030852185c104c8c503b5057659b84c902b906160388b4d02b6175c3ca806f1ad2003406d820882b701c45a681850b961e54037815b1ad208263f0879500de19fc9088f2d2a510616006815b2655057659b81110912093447a916312ce1f4448483ae82b71e540378071169a35a4006814b81b62ca45b081511686184458c8b370912080456e8795155228cc538952902960d041c4815b02ba24046258c731cd238820aec7d1049a140c5dc84050806224c18087731d45056e6d08a671325052e56e879516522d840a88b430c22080459b8aa9146629c45798c211c6e34d4398873301c2279c44389030a0645ca038c79500de1bb40068b1915ba01545198a7100e22d84429873b10464b7406483bf15e60c6410d8a4111f223cc65b8bbd11b22e2c4858919142a33d41358ac50bca036c8b68b37289e0914124841f020e045c0e9814f1736219c0d188c111ce0fc4ad382b5030a0a5c1cc412388921a2c0378b190fae10543ae407180e2048c06440718d1601c4407800d0242052a038c00d101e1a2c038814b9652054409c407188921e54037800d16321cac407868b0bae03f459b80710552165c945876b14e6023c1934071801a01bc34580fd166e11240388b18818f11243458b19054e01c620a8710801b003442b8b5b074a2d344298b610e562b742518a3300e22ef465889e91372105c54b4071874a003442b885302ba2bcc5388a3315522b742518b4d16c22d6c03786ed00e20d04395866d0bc232448278695041611240638815077e0da43fa87ff071249b438084d501821c0c3ee40c795ba2d6c18c8b610e562aa45198a7113d227b44de8877018e1e9c20b87750a12155c4a38949111e2e7c0ea83db085101c618c872b0cda03241e391e326ce4dfc4f389e913c21dcc4c489bd1216324482786950f4e083c2848557128e252446f888f173e0a5c200815b073d00360a586db16b60e945a6800d15e601bc96e8b610e562b742f0824d2a521044818876b041601c43eb87f92a6249e46e381a30ac62e9415482092a3e44fa104cb6100de2d6c56e8b4d0cda05445948b43041218445628d2f1cf203ac224847f09de111a038cb6115ba09345a68b5b2062082c39584110ed654a40378aab10122b14038815104132ca418c8b610e56) (ReplayFast.packedGroup 6 0x4045a680fd16da19b48b940c78302214c5b0800502022d6c00686d7169a03f4336872b166e031c57981c913ce06cc4c48bcf158a324419680f90416373a0e4c10116b61cac037800d102a46d41df8b07266e0d047a3808f21d506ce08080fd166e2c645ad8a33155209b20c0c0050202175c58c800d0302202440283870dae2bcc5a680fd0cda2cdc5b68489014d06062eb800d02ba203436b8123969a04045ad87e1166e00ec2eb953316c21cac09185948203175c00688570dba20140ae880c80772c6400280fd166e2db4080803b15e505de4c289e10d2e205410583bf27d500ee01d866d09121a2c38b85d7001a05dc19b8b07062635b4203876882ef44ec44f8449117a23d45b38ac4820300ec3368717065e44ec2248120818f19b44298b6116f207244f340a7801a0e2c6278ac480772d3401d80f100dd00ee00686d70bae029a002c5d7001a00145a686d70076040403780a792de05740ef403b801a00b42eb8269224225bc037402d845608d47b740058242175c006868b0cb242d4a68939d20d2546423a8b37018e1c5c81c84528003009c44589a71aaa08347ed80d91246000479840038076000c65b83cd06620d5c0538add041a0f245288a71004e00140168c731b52205c289819310d649244b9830902ee187433d91e0800700ec15c8b5f04be06040014185822215cc3844181996e31cc1e683cb102d05de053802718e636a41e688170a260b140168d5506620c244918fdb2085000e198802d014e009c63983cd102e36a428982cd12460b1444588e7121a32dc1ab8583208605dc2f9800314a60e9444c4177814e31cc6d482c5079a205c2898027005a093c0bb40a7996e3572002ccb7079a3a9415d890d18e60f3415c803b1e0e42ec40b8da90a2600b430b80271116239c05381650be6234443588a7036615fc3958cb70662248c0fd8b5f14e22d3481983570fd610dc0c080cf000a275c0c28d0f20d62c6215dc1b30afe31cc1e688171b52144c85d802d196e33f4013950884d319fcadd41b385da00ec5948cfd004e31cc1e68f07005a243465b833107a222d446f80a706ae31cc6ee83cd102e36a448683310b060364491816903664d7c674826905750bb663983cd00760bda127cc73079a205c30b8da90a2600b44868331064e0eca01dc02d121a32dc63983cd066201041cc8da9102e144c6138c0d06ae0f2c162886b111622ec46888e70076093c78380a701660bb40b4921b0be6294c4918b8d03f50bb6040840122064d7a127cb3d24362c8a01dccb7066231cc1cc8c27079a205c1e5802d1b52144c60682c500ca26a4443857f208600ec5328309049e1ce201dcc73079a205c65b83cb005a0cc46138da90a263034162888b11ce2434783803b014f0f34198839d28420bb4881403b98e636a465b80a7181a0b141e68817079624341988c270a2600b443588a71116239c1ab857f1e0e0014395904311a2019449685f3124607ec0f686771f62117c01a803a814f0ff405343b3859a248a053cc730732203c15c80411b522d5c3958b49069a0e549bd867f0e2e24349af828d0e1e1c4c3c3922f014d0ebe591872b163d0c260168c73079a36a440b861706122e521d2cc731b5215fc39483cd1b1e205c289802d196e0cc46138c0d06ae0f2c8869043019e2e542248fcd0b2e233c2ec8309000600d451f803b04410c26289802d121a0f341988309064e248a1ccc39918e60f3440b8da90a261e540168cb70662248c61383cb061e490c4e19248861319f43948308873331cc1e688171b52144c016890d196e0cc41cc8d5d184e0d5c1e582c50b06410c4438a53064d0e66427857f0732070631b85c118f2198c0e092d723250e6663983cd102e36a4289802d121a32dc1988d5d184e0f2c1629043110e15cc52b8326871f19b4596438994d228ac5b943658c222c7a1adc67f29150d0e21d854c861324347e686f506110c9e2f98fd903d25082184cfb10741093e65b83cd06623574921824e857300f415c42cd858a4da40fd42b9859a0ae46398b4d001a36a43958b5b0dba1aea166c2cd18e60f3401e8b4305ef486c59442d98dba0b56074880c859b32dc1e6833102a2175c81542b985720b342eb8150859b0ae401e8c4b1686175c2e585e51652184432e42b9996e31cc1e68331057253e46d48817181a0d5c38b820b019e1acc33f859702a2030438d803d10ae2d6a15cc6d7007a003214bc6b304163a02134c08102d100b601682679542091e01e8aa8805b32dc1e683311df200b210bc72b02b500b60168a890b2e166c22487ed13ae343c2ea9036805b31cc711857f0c222a440168151154100b665b83cd066200b42c18356805b0cc41e6861118e636a438b87e7152232dc6258923042e03641ad820b0d1e2a540168fdf0d71085e198892318e636a403e807b00ae243410b88b911c605a415d9420842f0cc44918a3713ee27ea0fdc68f220100ee1e6833106ae033c69980d114a2356c8198a5314ba1fbc01d89d71a1e12c4527818588e217542ce41818862401a0aec00d070e0bda0adc7e918661e9a0abc0fb18f5052e248852d0a6617ea09fc67302070cf443c40db90d6221c45d8863085e4812060cb3b0c222c8204cd023013248ba038c3490fb901b62cb859501ee2e04669400d95ba003458c806d16b6041442b8b6100e2)) (q (ReplayFast.packedGroup 6 0xf4602b803722310f2e02b897e879300dc8d043b380ae00dc9d743a7806e015c7d843a5806e015c68143a380ae4be21ccc057006e4c221c5c05725ed0e1e02b803725790dd602b857086a3015c1f04329806e3f62193c03721c5086601b805704310c9601b905a862700dc281430980ae00dc8a442f780ae4352176c0371fb50b6601b901a85ab015c82142bb806e015c80e42b9806e219a005c03700150a2e01b8864850700dc42f426d80ae00dc6924269806e015c7df4267806e218a127c0371735091e01b805716e108ae01b80571125085e02b8037111d081e01b805710d907ee01b80571111021e01b8057010d07de02b886a83bf015c445406580ae01920e4c057110d070e02b8b9e8367015c6aa418180ae3f220bec03710b505de02b8bd082df015c5ba416b800a1f920a9c057006e12244f541219606391c56c4105866e2c0a07ecc47168d031e1a285dd01f2031a077c34501dd00f61f388ea807317644248f5d11d6547c2ca93ef174e0fc201bc03d14d200e401b87eb13ae273c5e58b8b25fe51f201ec03d14e1029e01e8004814b0ce49e040a38baa00b42cb866900f203dc96a40a1965a23d455d409f85520a840ba816b09de01e203fc6b508762fda03ec6191f2d01ee088837f07021f4c0dd8dbc806b015c01180351261015e02b826680b703ec54f4057813e015c54e8aa9027203f202bc7f113b621dc4eb89bd00ae2a3404f80a30142423c3b58aa90c6e39d4421405780ae029a02cc59b08e611ac4f78d4280af027c55480a5024229e436f8567020a2a9442a807f00fa01ec02d805700b228049ab8eb902720fec2078a7d138a2a040349561038657ec48b8e530cea3784ad04105993a041209cc84f1c863afc3c1817c820b028c05084271f020fec5408aa9109e3afc53b40a5824229e405180a5153a04e455287eb13ae276c4de88770f4a1e9c082876d0e2e1cac0a98a7c8273028c05281390fd60ff44eb8a81155226f442487a50ed60e8a0aec2890b35054e54c8a950db20a0a07eca8107fa04e204fc139013e32b465c409f813e32e2078c16f00f1027e62b893f117a2aa41a887e3151a027c53a80f1243e2a946718573024229e403f807d00f6016c02b805902a657e433680fd16d62a741ba86df12563ca20a9c7d7024229e449786d915121ac43088e4e81e315cc0908a79146e01fc03e807b00b627dc02b80590e2e03c43e8832f06720dd419d8a7d0b56364c2468a8510ce09dc46881532bf103c638b80a3014a3e4454a80f102b62a72078c07f00fa01ec02d805700b21cfc88895fa813f027c05080f082a7048402c87ef13a22dac65889dc82a317649ac80f726b504e664e9560814f2a1424480a68247000c62e41218146027c8328247184a2a82082c3d726a90406231859481fb028c052821681e3044409b40e9a69a1d1c35890ff0a2e555a063c4630b31029e04f80a51b1a12ca037c67f0a8100ee01d86170c2a222a01dc81710260f6c39a888a805b1754652400d994a01e2002c00d000a1784370902916c200b41eb803b165205440638bc1168601bc90d89e1014e1f5c46489c1041619b45a680f10d65029e002800d007640a45b0802d07ae17840638b2902a22d0c90d89e7138e2b1402789e9137a26245ad86e101d228745a6872b141a3244224820b02a647a4145403b805a0034002902916c204045ad907f169a1cac5bc89e713120cbc1eb8a6b019e17846fe8a0c805b0034002902916c21b842f08af3070e32646f7880d0fb23e6459b8857169a19b45ad872b005a382c01d957704662c1c708817706522b1201dc07908da0482016c00d000a1b842f08af3070e203442b806f0dda32647cc8b4d16b640a45b0872b0cda37bc59b87d9146629c45548b2902a22f045a181770c22301c43c8d2f1026499c19d833908b211444f48863137a250c18084e309ca2002002c00d005a029c42b806f0cfe001457983251e01001601680a710ae01bc33f8005001a1b5c01d8b6102a223240788fc6814f00b401d8b61000a003436b8bc116522c6407e90ef0b962b1459b80a71db23e640a88af309122d0c06f88f5176e4732053c02d001a1b5c8778ac5000a03f42e58b37022200ec5b08b2916320e1c579832f07ae359201dc853020a3ef4037402d80762d3400281510cda11f40538b370b96031c5ad806f005a20240028b29163200341c3838b15e62b141d385cf0e562d8207ec2d50019031e006885705b1029e002815108fa2d0c5a6866d163200ec0228b29001a1224063810510ae07dc36e898716c22b140298af30c22029c6448c5112a2082c6038e2b050d031e58c80051652054423e8b4300762d345ad806f005a031c5b0873b25ba2e645838af3158a037c103403b800a01145a68b29163200343f08b37040205443368b4300761b743f98b5b00de031c5b0873b25ba444c9db8eb70f2e262a063c6111a8100ee5a6800502a21f841008b3702ba2ca4006803b03ee424c09c8b5a807719b458c8489158a014c08888f522c63d9c4af402d800a054459488530271001600681010076060400287d70fe6048c01686b2800b06044298b61020201bc5ad85d7001a031c624880b15e600145bd87b11699001600685d7018e3124579818110a62d84080806f0076279c47b8e810416405c00685d7018e312457989e7000a) (q (ReplayFast.packedGroup 6 0x2e2c50d885500d22cec7818cbf151635bc6cc81e7022e062cad3828b118d046e08d831b11e222a23b2c67904cd187e0538b3f1a52029c59f86190c3e3544573461f8c32321c57d8b430c321f8c1a088130e6a1c9c30f87388ebb186464a87ed0a2255ac4e8475983be0e1c46889dd0e491d5e4e78cf713ae26f46b087c71d42455a39dc041014e2cfc50d83a2864f0f1c0538b3f14360c6463b87eb004627444eb89db0afe31cc4de8877217a0c9c31882d48e0319fc02080a7167e286c1a081890fda2c744eb89cf17962e2c67b873b046e547c55c84390e0224bc586473b8082029c59f8a1b0d42054c8608b0c8e732ce40208b4c8e4b04641be81bb1b911c862c694af01c50d1e1a390cc839f073c759446d8b2a165c2368f4300f11c2e491833f0d8d1c166b08771048d1c0e42492588e031c5c89c89e301f645da283c6150a0d1ba614182d9089a1a52076d02d0b2e165407680f708e61a0c7ea46e798e6248453d43cd94562bbc1e6881913ce278444e890b0af215ec1ce935f02c60a4c265426d913a09b2372c7e31bc63afc00a89352b291b868688b248d432b440208adc8a0f25b44f385068b4f169c30a86111426070a2d3ca1b163a18640e142258182029c4f18b3e83fb276c43b89cf171610140fe84228183029c59f8b1d1436204438d872b044a030459c8c6515ce06241d1809315f60d0465a87e31685089658e861b1436186439981c9119e1cac0538b3f004608941668221066614a670e858316d5149e3cc80c5035b10840d68428813702ac36281c903ce026a18acb1d0c3618646398a1b12460b3440a42f381360722049c093163509961268c668047099418c87eb13b621dc31889d7137a0c9c46c8023139e33dc17983151cbe30a40d981c30a9e204446189490852074c0d681db0a52169c6a386110d42149c2a99085161a2cac31b85c90cc11a8635082168a53252419285290d430bc47f885568b4f0c643f589db10ee275c4de863105e630a44088429035a0c9c46c8023062a070c46181db03a606cc72f89cf19ee351c3508c311636169c2d48527025e085c1788dd48d43153c31b86610b922c242a98047208e085a318c3db2a390bce3f589d7137a0c9c18c88d90046101417943278e6231ba011c023004e09c2179c2f50fd6275c4de89d118e61b8474b87330c6109963f589db10ee273c5c589d7137a2744639831908424afc0c68427102230a474b850b0a5609945098a970386230c17981ab0d4109963f589d7137a276c43b8319084220446148e970a56142c1eb8427031a4afc4e78b8b13a231cc625861114362a5c0e181c91186229417981d703fa1f4c19d832701c60992179c7eb13ae23644e88c730632076c37082f31fe11b863cb852b102a085c1ec81b28dbb076c21442bf8e660afc40a45a58b4a4e3207ac0f50b4a2fe236dd32120c5134680a8d8709a10c1e2bd816e860b033c2cb425b81620df212cc25904b60c141838f648daf033c44246d5805200942c746cf999216220b3c0b3030e059a06fc0df000d14f6056924c8a37272428d853c8d8f2fac43c86f70df20cf427084dd051e133a35dc26711c505d60ba83b68d5711643078dc28d3f081c4a6469b8aae01944a646939796403a347cb5d16a22d5c33a876d1c5d1a26340867d8fc638d2333c403042d19764de8fd08bdb036407084ce855f0abc23385ed13ce38ca32cd2af05ed19364e889cf1df62e2c21b41c7a59e1e5c6a541bf89323b4a02bc1a305ba015a0aac1bf038e05521aec3d706ba450c0678dfd0d31192e05387e9167d18d65188bec8c63070c06246218cfe2cea30fccb51675187679b8b2a8c1b093c29845f790861f5c66c45f58ee213222f7cad9158239bc20e8b148a071f4c6038cf70a05179e89f81e31a1a21622f2cecf1b4d17863ac8da68baf0a4414784c88ba7077c4d3873c839719240e545cf8cfe29b22e5c38527111716047859685af03e41c2823705ad168623985a08b7b19fc87f86b68b77449435b4115822a093a2d2c6810d0603aa2d0c7530d71161693b94348ae3065416a456383ba204a2aecb5f170e2d322a2c7752a8d150e8e993410f121e1c88f4541820a21e2298c7290e4e06ca297cee505ee331a290c7d1139e2e2c24f83131e1a08aa287c9cf19ee275c5e58503ab6e16aa279c7d919de08dc3b087050cc913be133822a89bf2ee40be44d595ca15cc573432b980e2e2c19544cf849e06ca203c217036502969378fe080af101c03c4037806e029201dc0570075000601b805700010e2602b8388859b015c16644cd80ae492206dc03700ae036a180c03700ae0c02003c03700ae001a062c03700ae0312265c03700ae2602264c057006e1682260c03700ae1a4a25fc03700ae1a7a25ec057106912d601b8057200901ae02b806a803f015c00f44a780ae00dc79844a1806e015c4db449f806e015c297449180ae00dc65d447d806e015c267447b80ae00dc44a4475806e015c8d74017806e015c00b446780ae2eaa13ac05704e9118e02b94dc88bf015c287445380ae379a223c03700ae386a221c03700ae3c1221fc037239110f602b8b948313015c01b81888873015c696443780ae4f12218c03717e1106e02b8958882f00dc7d34415806e48820a6c03700ae05321f8c0371a9102ee02b803701750f8602b80372875) (ReplayFast.packedGroup 6 0x35444f18193207d016e0098ae7163a2d0c0538b3f11d621241df80b315f63b248fa4013963a2d0c0518b0d005a004c59e864b13ae2f2c02d828b15f61cec5a0921f1eba21243818df51676170430e428b80b62ce40098b3d0c9627446398cb1014e2cfc5a18a1b007a2d043958b6f102a0f64336828a80b72c740098b3d0c96275c5e589d1133e31cc5a1802d209a2d0439d8afb0682016c59587e30b8216d465a811b88fe3f2a02dcb410e0211ea009c0a7167e1fac58e8b4326ae004c59c80a3161a286c08d8afb02721dc43eb8b2b091212fc56886d3046e168402d8bf88237274463993571682286c1e38c8707fa046a009c0a7167e2d045a1884f005a286c34587eb13a231cc0098afb078e321c8f1811b19360feca804013814e2cfc0518b0d0fd6273c5c589d717962d0c427802d14361dc4595866d1c9212243b58db90a1e210422f840d0816148c0094437a4ee11cc35b83670b350f462e0935a84370c64761821b1cba3a5a036c0750bb203dc2ce806d08ed06a61b7836b046e53ca08dc9d113b6046c6398877202a205208dc9d1013a31cc5ec82d481472c740518b3d168600b432240a3814e2cfc3f589cf17162d0c0d4876b07a22cac0518afb01663664573951f1571028e3b5876d167617540168437081a102c009855f0146474c5a080230235028e0168437081a20b402b80a316823c74236c023167110de2ea88431eca1f642fb82a102010f4601687e318f22a4c4218107039a2a2c88e840b15f506a62ea81a9014e2cfc3f589d717963b945a189d9195a273c67b8b8b13a21754251802d143630e45d786c508fe09541e893d5091e117c491832f06762b9c17b82832a3e21f455c804d234a36f21e8ce5916550406080846c84eb04042e2402d9686029c59f87ef014e2cfc0168ae7143627444e78c73196e33dc1e88b4104ea3a048b48d5116f2064e0c98513058a0b521e8c78516560f4458686230caa560c3cd8ab887a300b4573832f07a2213c4e28785165610dc27585671cae2b44126864b13ae273c5e58b8b197e29fc57d813914622cec33a85a310f100b60538b3f07a2271421b84eb26ae2d04016830b0fd500b61e88275163a029c59f863d138a1e14595843709d6188c50d8afb027228c459d802d161a3af43f484890cea275c4e78bcb19ee429467586c90eee05da016c341109e159c01680a324ee31fa13ac0a7167e271417087851656188c50d87ed1a02372408c82750672084a185c9db10ee273c5c589d1121a0ff4185447b9682029c59f8a1b16761c6c6ab923519a2149486543d1814e2cfc59e87851656188c50d83d1161a1fc44eb89cf179633dc8528489217e16b43b9847a87a32cf41e88b4100462ce486083d1163a2d040538b3f14362cf43c2879183122caa1e8c0a7167e2d0c59e87851656188c50d88490f1e2ce433687eb13ae273c5e58b8b19ee015c58e8c311a02307c246845307a22e7457d94611675015e475921f0baa015c2cb430b866e0f1c65f8f810736090c18547858c6e2d0a21bcb43086e2cf43c286371066102c57d87930f222ce23cdc03918611e4e3c7873b16811e460538b3f15f602cc57383371656008c3f58b4113a2273c5c58d9915724b74a8f8b3b18623ed23a8c3bf11d510de3c283fb014e2cfc5a1883308162bec19b8437161a159c72b8b8f15a110de0538b3f09d61e145a188330c6e2cac3a88b3908162bec19b83fb0c46286c25187ef13ae273c6878bcb171633dc65f8d99214a1e4432a8e49091210dc12984310a5636223c8c0a7167e2bec4e78b8b1516045c08c8d99197e274465b8a1b048a29041278ae711824d5c5a083c7013a076c8294751814e2cfc2058afb05f6427c59d86750f222c342448ebb15a21b4c3e287170ea24b0c5a047918ace1b443e54785938a2d0a275c76b0c46029c59f8a1b09d62d0c31b89c516561e143c48b3d16761e445a0871b246a39fc3f54791814e2cfc33a8b2b14361e3c59c864b139e2e1c61c8b8b19ee114a3c7d04d263a2b9c0598afa89d720bc5a140f18ace1b443e1409f854e0a8404f801509d64b6c078478b8e6a070a3c1cc7d0b891dc65a18225909e1b92109c11705ed008e0538b3f14361cac3c180230fd62ef44de8bcb0cda0024129833913a2273c5068c031dca330c6398b8b04260dec20280c5124e1e2c906822504061dc42bf84a508b51e2e1ed8419038614243d347718e56029c59f8783137a3a5c56887a7177a300c0f589f90cda1dc4573820b1686192c4e889cf18e62e2c8da8afb06820dfc1bd8107083208947088c7918d91e0e0538c23167d1dc6395821518a51da620282468047029c59f87ed13a232c45b780230cda080a011ca1b014e2cfc1d18afb0fda2744639872b16f22b9c1a0881507b20efc5b781951962008c60143b193f20ce41bd402388c6082c12f931500450a2e1018570835319b408dd035167102ce1fe83c1014e2cfc32589db10ee108c19889d1196e0d5c0c5811b210610847538d5d121a286c1cd8de503d206a405982e3076205a445c88bb119e07dc0fd82210aa21dbc736411b967a0f0419883950ed20ff432589d1139e276c14581fd196e2e2c43b8d5d06ae32fc5458ea70842004413080b10256046a3b4c0a7167e1fac76089da85172bec4e8800316820cc41e08cb706ae35744ed8877139e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c5c589d7179609346d08483049e0cec089837e8003029c59f800100462b9c0598afb168602143f187eb139e2e2c4e88c730f2a00b40998ab90b9a04dc5a085931676004c42191fd1a79004e009802315ce029c59f80010fd6274465b802d0f2a02140598afb139e2e2c5a181331572173409b8b4122d2036474083d7065e276c43b8c7307f64afc26f8529102d04de3f185432682474c9ca83fb17d24f3c6b9413380462b9c19780a7167e2d0c00987eb13a232dc6999219026503063f589db10ee274465b806107aa3fd40708d950fa60ccc19a8d111a6e115c225818f049e10a446583190441008e5a181370182029c59f8ad100021fac4eb8bcb28c62cec1a080850fc600f45a08023196a2ce209bc0a7167e030456880010fd6276c43b8afb16860c9c51d81338ea22d02060c0c1036e0304099871704f504ce59c813315f619b412f834d014e2cfc00983fd0fda0cdc62989d1139e276c6588b8b10ee0ec46c383c9124504ce33680c104be0d340538b3f0002004c2bf834107ce192c4e889d7139e27644ed8cb1137a2f2c5c58cad10ee046c8e58369019e0e149338ab901fe02e464783fb09a2134c60184e307622334123411b8416134c34b40c180022d0423680a7167e00045a087eb13ae2f2c4e88c73010a030458685c90db204dc8f18afb02660214000802d0fae19fc08d85b4826f1c5c38d8621229d030611b80a7167e00040098b410fd627446398c4b0afe04dc38b80c10e36321c59d8afb0cfe0d0435b84490b22545463b4137814e2cfc0008b410fd6274463991e303761db459d867f026d06ee00980a7167e00045a087eb13a231cc0dd89d7137a042c8f18afb0682021430f823713b232b450d87a1029a20541df836906de0e1406780b9157106ee30d83db103504de57d8085026719f45a1410b8aa61dcc3cf40b983ae0434099408582162b9c05c8b41010a06dc59c408582162b9c05c8b41010a13fc4f78063014e2cfc0098b2b0f46000439684590fd232544e889d7139e142c65889bd171633dc74b879f0e461a5434e8ad11ac22cec3e886730416087c7a888cb21863cbc184408585161c5c0538b3f00262cac00081bb0fd2276c43b89cf1716275c4de89d1189632c459c80850f46286c8f6875705e204dc34b8d870eb104de0dd828b1672042c57380b9168219bc59d813724b10bc60538b3f00021fa44ed8877010a02e45a08fb9077e04dc411428b81722d0413dd21f168506ee0858ae701722d040dbd04d168505a622c8a0c82172d0c00980a7167e000459587ed13a2312c08589cf171602146b9811713b621dc8f68cb101722d04424878f16721cb41f0410b8026029c59f800116561fb44e88cb713b621dc042832f1d4e273c5c58d73022e042c6ba8c4b23da33dc4eb8bcb01722d043d18a1b0386230c0ed84272b5e05346b08b4310921e3c2978b388173029c59f80130002286c3c84085800202e45a0846d0d16029c59f8013165600043f689cf19ee064c05c8b4113ae2f2c4de89d118961e8c2bf8169010a0c4417a82f10f4a1e848f780c1192a4f54365896908ba3bdc2ab4193836e06ec7fd416982d202e45a08001014e004c59f8b2b0fda276c43b89cf19ee1e8c2bf8a1b018218643ab8247042e111c4608dbd0c3605342d383d90db905a605380b916822cfc3f689d118e63a6405c8b410002029c59f801316561fb44e88c73192a11247198b3b0cfe34d457389d711b21adc105823718122b4205cc0b9026f21245a140b981722d0400980a7167e000459587ed139e33dc5c589d7179626f41fd87a3005a286c5a188410f1e487c3b58b390e2e1e84336875706221b143618405026d02e600980a7167e000459587ed07f615fc01680b9077e0f6c1ec83c707ae106457d8ae702d203040c9876b10822d0a0c9c9d7137a1e8400041698682004c0538b3f00021fb44e88c7318960fec64a8e331b6a2cec0678ee319260ed404f88130892029c59f80010fda273c67b89d711b226f450d87170e561cc459c81c3039219fc49486b10d6e1c3413d820b0ed62b4413587a504e20bc419284a912e902e60538b3f0fda274463980b9102d04de223845281730004009857f01822052051c3531a2101362b385c90cbd000659e800115ce029c59f80130fda273c5c589d1121a31cc50d9357168237e40268b0d0146153c09b8b2b0ee2187c57d83c707fa0cdc5459057073a07f40d980b9086904de0538b3f00261fb450d856b139e33dc4eb8bcb1a1e274424494b9097e431447a84ab0966045c2258049050621f2051c04d161a2d0c9ab8b41109e029c59f80130fda276c43b89d71796273c0168a1b02d22bec3b8813916561e8c3848489097e56dc568866d09e62ce2026cb43109e004c2b380a316561e8c25180a7167e004c3f689d9195a273c67b8b8b005a286c32f86650bc6074c55c8f2f1f5a373406991ff235204dc2468b891b620ce401b828312f621f4314804d049a01ea0b4c3c707fa455421140a38ace2d0c42785c91835016e1fe83c1065e27444e78cb7121a2e2c7fa944f197e0d5c010839d01b206c40b48923117215bc1334001967a02cc57d800126222d02000c3d7065e029c59f80130afe1fb46a889e313a2186c30c8cb722d238342c182c500020c52009c0a7167e286c0098ae700b62d041eb8c65065e) (ReplayFast.packedGroup 6 0x9c04d40db804a036a25ec6111955017e02f84bc823b174408e409f813e14a226fc7d109bd03f607e852e8427184470f40c18232084a02ec05d0181043e313810e8b0f21542c3463b8fda125a31ad1b706ed1886a0d800486870d0c2a1400d8baa0032193c6d32019010602083268bdb00942f640438f12010a253c027094d11d6014847488c7009c23144178052105a30fc7e90a51051e3248146837f1a140df40e98cfe03a2166c0270599095e04a825686431a0c190461d8bb23d8a304c6831c59181662d854280df1d2c03745f78c0a00021e6c6090001029e05383cc8353029c0d445f3814e1b822aec0a70ab9150605385408bdf029c34745e9814e17ba2f3c0a70bcd041605381048713029c1c445d7814e41c22e3c0a7194d170e05387b68b5b029c74845ab814e39022d3c0a71ff1168e05393fa8b3b029c9684593814e50f22c8c0a729dd158605393148537029c14d455f814e50122a7c0a727950e4e05383928a9b029c42c454b814e2b622a1c0a7145514fe0538b508723029c1c8452f814e2d5a294c0a716b913d60538b1489e7029c59944d5814e17a224bc0a71649124e0538aee88bb029c560444f814e1baa1bcc0a70dc50dde0538b4886b708a4a6a43438052284c64a8a16817b17ec2ff81b501790c2e246827985ee07160b7840307010266246809927a9051e24b85d11cb105064918efb177215ec127917482430cbc5b5409fa4be2d2a04ccbb50ef5024e3be8099109e399452c809309e62fb40208001013e2c1459a8b4b07fa15cc33681411c8e159c72b8ada813f027c053877d0132213c7328a59012613cc5f6804100022ccc5818b490ae60ff4336814106f2048204fc77d0132213c732809309e61bb44278bed05c2010400087950fda27444eb830b196231cc5e58a0b15f22bf42b9866d028e159c72b8ac9049a2ebc8278db90a6a1dec01d89b28127029c1fd877d109e399404c80410002027c7d280690282159c049810516662c0c5a485730cda248c09089011b320d6c56040938efa026442783fb013e3e9403481410ace399402080010126282c5828af915fa15cc33687ed013a27444eb89cf18e6248c5e583390676071440991950e2e1cd40d987c3049e1b7c2468ac92b6e09920e2c3fb013e3e94049877d109e399457c8069160a02640a08041000218442278af70baa0712049c77d0132213c1fd809f1f4a01a40a085671cca010413c8b3518860d0c5c78093159e0b2e92a8e57138909e63be8099109e0fec04f8fa500d205047328041000215cc1bb844f038a17543f789cf17164aa43089284838b029c02080010ae6159c1fd884f0cd2197c89f81c526ca188c4e2819f1cae35e41c9871704f21fac4e882cb19623a7c1b8444f8ace213c2f186690cbe07844e28dc51af10dde19b85671cc62d2c3368e4725122b6c561835b8dbe013c2f191868283399437681408687398c59a41998cda470a0a0c0a7008200040a08129033228ac0828b33162a2c0c5ae8b490ae60f1c336823f08f6248c43c889d04aa094c08c8117123226144878dab07360e740b08343118206cc0ed82b7083d0d0e46f824f220628520ccc1410332051c2b98201166a2be4a8f812309a906663e8838f0cda287c3f489cf0c9a33dc60c4147828e2f5457a915318b9051e6218b6a8283049405387d30ae62ccc59a8af90fde0f1c4e88c77121a17cc1ce4125814e04945a48a1f089e2bf459687ef0c4a0cdc3264125814e19b409289cf0fda04145999289158104965c58cf710f2339c621833706ee364c57a409f814e1df44278e650132025c31d856129ee20ec3ec865f0cca049404f81e30bd24b5403a859b25de42d41a1409f8efa213c31d883b0fb21f5ca7b81e10282051c7b48dc51e76027c27a89fc824b025c2f1812503c640ec96a819913fa13d4249854c8597273c5c589d123723e3c3e6414f814e2ccc58a8b25178e2d2204cc84f0cfe1df439f870d06b601041658561245e026484f8015081a1a8a04cc0a7109e1df439f835b0596158433f870d0082159427d8e6501e220f4279884100d2188c32b864f0c7a026422e87450da6080402a852916662c545ae8b25195233e42f780cf029d14a610087ef139e2e2c67b8d770561026639f867f0d66026483c435b8e7e0d6a287c0a7132a32843f587bc829311240a44175869205d204fc70f013e1c32103c77b040e26d2279c84f0c6a04e2275c5890b16037423a44d38e2e2d8456e8b550fde32bc4eb865d16b5133e3f5800489672d84259931116b512ce5628b61000a547c579832f09662d348c980cf01ee40fc63d888289672bcc3458795158a2d8419785c7000a426c2ca80cf01ee112481f8b932835123e05388590a3511ee19b916e88ef0104000446d8df2175c37b44658cda469c8da41f983f2489a22fc54b0a7e198222ecb690b2910d669e8d9e868f1a1c1a343cfa4ee11921e4c33102c622749fa40c981922c0a002c00516bd0d8627084dd099d0d4e19182de80b3166c02c84730d5e555a12dc687153502d605a825a864f482c618431585121a9c53742f18b863422145c47302b909ee3ed834506c220aa11dc7cf0d2234420ddc1c908ea229439041b78d0208ea09bcb890b5504ce19a82668167273c5c58d73020e16fa042c1fb12f900b63d68b8480471ca41e789e28027)) (q (ReplayFast.packedGroup 6 0x36b406b43a386d60dbc11b8392873f093443043998d062d8a1a9c68108d61ac218dc6d3046e33b418a86b8860f0dac1b480ff03f10c0e197824d092633b42a5402d8b72471c01642ef8e3e1c740d942b7836e023a0fcc3bd286a07e20dec0cf03790ace31f863d002907ce133839883a317dca568000835f3fa4758952b0c0d050619481c8822b2cc4597871b1669035e29f852f0e320dda065c53f0e3614ba040c5731196233c10b83010b52424408a404386f6094c6c381408027010c24987eb139e2e2c4e880cb00262b7c8dc8a8b020e248c32484768027004c42494610101004e0218ae90102024c5768af10e56124c0658a0708ee1fac5b78c5313a2275c30886150c2e32c463989bd17960b9434a881509c60f640e181b3048e035c0d7801308c506be021849315d202040498aed15e21cac0658c5308ee2dbc30887eb13a232c457189f903d636e48e1847f15ca1f8c31b925281af07244948a9708b6002423140818926010c574847715d6020457080d715e207743f58d2b13a218446588ae31ea6175488a40d788ee010c06b88470f2a2bac2498a070fd627444eb89cf13b624345e58b8b10ee06bc3e9931710462b7c1df801107fa317c65f825307361084194828f11de0c6a0d7c49300861fac4e88aeb08ee270c0e880d795d6124c57480cb140e2bb491280d70fd62e1c62989d113ae273c0f38cb1133e26f41728b8b00be41745f980f31852087c27088cb11be085c127829502c610042bd833b016a044c05f408181022f2c0d74081810206be4eb865c81032ef40d7808109262bac17387eb15be11dc50389d1139e2e2c8dc8cbf13863bec18341af88ee124c02180cb035e089457281d58ae62f520d7caeb09262ba4576922501ae455c70784a51af502060218ae901022b7c23b8aeb0926281c3f589d113b6243449088770ea205d62008163073e0e742108423056e0a4c3e9833f03aa06bc1b0860081032bac2498f1515e1010e2498a0708ee1a2c021879501262bac0ba8adf09ce2bc425c81f315c6430457087eb18ee27444eb89cf13b6185430b8c731a1e2f2c5c5887723c61ca421e81c3125223b44a48081155e0b9c2ac8f110022011c1598034802319d400893a885cf19d43bb8c2e810323b4461812918be0b9c0ed808105670c6c0d642358da60c8c11787c5056608d41a942b386060aca0f9caf109262b7c23b81bf8c22398a0bac04301262bac33a931115e206fc38b87270e5207cc571809315d619d423b8493109e04e437287d715ca39540ba41f389260e5423b856d0c22213c3728ae51b6232543f68d3706760ce44e88c4b18e624848f580da837f010c049849315e22bac33a84771a561844571884f0dca2b9486081758ae62f5457040438926281c576804305de2bc41d1817515d64b4c33a864f0fd6355c69583db07b227444eb850b133e26f45e581df0df2552c77288fe82eb0e8c56f82ef15e2010c2498aed140e11dc37687eb13a2275c6258c73124226f45e580ab1dca18c457181890c22486c6fc8b7d15ca34ac1df81b30fc618dc38b89411ce606fc4218d3d02ea10ac1278213239906fe3f18fa503e61e1c5b481be8c6311dc3188ae5027b1f8c2e0813c8c63273c67b89d71796281c9ea84910c610e8e57682ef15e2281c1d184928c9f2bc4998849285df010c5768849263a208c12e8aeb243e1c5c63d818303460bbc8c98ae5092648d4318d0c115c10bbe33a847715be124c5038ae30ada1fa40e5c9d10e16273a021d22504ba124c3f589d118e62bc40218aed0eea1dcc2498a0708ee276c43b81cb15ca189c12382ef1a56205430a861709330f640e142ef8f321ccc39881c307b618c463b41cb8086489433f8aed0eea1dcc3b586230fc6210c1fd89db10ee32845788a0708ee0e2c56f8fa503962b8c308801f1026091c3cc955283971f8c2e085b5241612641a44043a44a19fc3b5847705de193c57287e30c6e172442191d315e219744e8865715c6072c2da8c791f4a010c935465d8fda124a32bc6110ada1b9a327c2ef0926193c2f185d50fd22abc57189cf19ee3732327c2ef244a1dac24984770c9e1c5c01f865521822b8a327c67f09261c3c81a8ae30fd227446258477075a11246e18611243e2bc21d6c6b10d6e1b644f842efa44a1dac249847715c20bbc32783ad0cfe1c348308d808c9f0bbc5709225092611dc38b803f22721d2450c8ae50fc618dc3278ae30cab359c3f4464fa32614ec92242ef95da1dd491287730ed6124c503847705de1c5c01f91390fd2060c4e889cf18e633dc40988150c2218541ec8ae3038617042ec824715ca2ec455742ef95c2124c23b82ef075b286457242ef8cfe1c3c38687e30c6e17044219477075a0bba325c9cf0cee33dc60384908c9315b42b98ae318f22b92290c1190a4119162b691a7243512de19884b68a1b1e8428687a48c870784657881e8c1717642c3405f80c2017a05ec7d30179140e3e88502897f122425f45eb8ada318a087c1d7021d0d7e03b835e803317ac00c401b8bd6006a093c5eb024d13ee2f584fa8003182c00046078c0e00020bdc17b0001180e301800082e705cc000417982f20002276c4ed000118fe32180008c6718cc000462f8c5e0002316c62d000113de27b80008c7b18fc00044e989d2000227cc4f9000113c627880008137) (ReplayFast.packedGroup 6 0x10641ea87a10f4e1dbc2aa83638386192218fc7ed139e2e2c3564059aa3e0162148c4210846075c327428b8fe2273c67b8b19166e12143128f08835f0ff45804059835e4e1423b805913de0a2c27f83ef07ce0efc18f8849243e4b7438b851d04fa44fc2e087f113a2273c658890d133e2e2c6ef815707fa078e19b839b073a3dec149828f0522058c0b083a7099206cc33d82170ede1bda0d7c05907de0fb40068059035e38c44f7874d05160fbc1f3831f07e6464c892836303c50fce3f889cf05572e2c14fc29f158906be02c845f26ae06ba14fcb071b322cda0d7c05905160a6c2e081278b2a1124310405980b23d4407d81af024d0166475805884c32d1c569829f185101660938059035d07460008fe90c0d06be2ea859680b3179402c41a5a182069484e4059824e430409380fb001a178409385d5063e01640d788250e2e1fc44e889cf196233dc6ef8b3707062c1c60c8442835f07440d7859480b30c7c48980592622049c2ea8595034b1124a0d4135881a006a093c8eb026a418c41292dd0e82547c7a880fb23261c5c039818300ea0c7c1a683f30b2e166c977865b0ca21a9485a81a50bee049c0b58e34824f056422487f1139e2e2c4eb89bd13a22484658916d02ae049c04a82ab0e221dac5a687a10f3e1a741d88ce7057a1a5413084630f9e140428585fe826b23ac09a404387fa0cdc02141d9894a355a09ac5e5063e20949ab871700b2547c3f88b4d158a28cc58c8b5b0c422d5459b89cf13b2044422a894f171632b4545820b160e472c0678fad026a02e40ec84a922ae056c3b7814c82af0fe4580405982ae01622f2c31f0b8217942ca84492836464c07d932c8b7748e45a6428b93de0f9c3ad8473051616ec2cd468f8f0601e222fc3ed07de00321f9c01d068a3d4407d836f06d608a41c9431f87e64b74424800483c717042ca8783216a1a1c386831f1e9a078c22f467d8ca242d42fb46739e8e177c1b743f387e6175c0028477270a487c475803d109209f475789ef020a147c28e867301f222ca339c3fd08ba44fc2e0828109e5172e1f685ca8cbb444c8ef46578cda1dcc617464f83b2053228bc64f20ce0004303851726f1193e2cb859b0ca2145c2fb40e5816a0392324c4030ed10ee60008be507710b7640f882305ba17dc3038bdf1bb113de27b85f68c7f18444d7463d82e618c47b4817a8c6313e4342870c8b8b1f6c342817b077516ae15387890e1d16a649a8f8d2111166677285990cee099a2cccee50d8a1b0c12a84a089af0ca487882668973537c00a86330bed047e9d3811e89371a5434e86730586118a243c119022e0e2206ac543042e0e2406a81b288b701e4218c1730c0d0c8e27b862f0bed0c0e9ad80f723250bfe27885f685fb0acc2fb42f382e60002136c573222108fe197911083e74e9c24d8569002a3acc2db41bd82f6181a0aecced0ace1b44ae582fc8207040c1f840ad893633740db8599047202b2078c4d70a92461a06bc1f30e2e12e4002853f0e52032c0ee80d702ba125c2a18717109e1b9409c84f3037a1dac3bb87790dde03c427a823f0a9633bc31e8492847f122433a86110ada093466b83390676458c2818eeb0232254449082bb239a061c9a741bd81ae032c09c87d7109e1b94279815d03ba14fc38b81bd065e124c6778717060619d438d823f180e502211fc54b092e18442b685430e2e254411f86d1175e13d44c98965000d08fe3678496837b19d409c84970ada21e4479823f092633bc0de423f82721f5c740863d0416415427a41bd9bd2152a06bc15d0a7e06f413680d70a5e1c7c38e80050d16032424983c107fa125c2a184770ada19d472395a1096e08fc47980e104a60bcc706426d837a124c064815d092e14fc6d785ab0a52001423b856d00062404394868b07820ff42a1923d18be19d412995a1096e23cc07086311d0108d633a8e46837b06f42d5935701ad06f606483fd020a057424b853f0a861c5c1918431046a19d42a586d319da4d5c67783990d721f6c340852908920f1c0028477109e10cc308856d04da150444e862312a2243c5d1883b0b1e0e7417f81bc8863032c29483f3a09a0012191c2370a9603240ae84970a7e08d633a8e470ada07ce23b800482bb08d42d4842b08b613d438b81f3065a041418d854b02ba08c4a8f845d12ca13cc2e0902d0b89057618d856124ee0f8c1f2847302ba3daa0f9c53f0cea08d438b842b0b5236b429487270e52116c27a85430c7e03241e383fd0c921b4c67682d7046e0d4c2d083990512117402983f3015e07cc1218285064601e48c9818309e614c4218928883e70ff433a8cbf120224144868bcb073a0e6c37882910d9a121c24181f28c930ff42a58c5f049a24045ed890d28f518fe18d800508ee213c372813909e615cca8f85e887e70ff412982930736243c4818cbe846b14fc38b842b0b5236b429487270e521a2c22d84f50a86124c2d1832f000a11dc427863d01920fcc1fe8003120218fc740820b18be32fc2a582530da608d411085a100f223440c181de8c7f03242a188f312160e741cd81610dea0a4c21e83290a8118f64278477065e1b9409c84f30fae15cc66b867510f2152c47982978da60a5a318c221119e10f22d4c717019612e6294921f000911ae33a848920e910ae38b842a88b71c5c860842b8b56))) (q (q (ReplayFast.packedGroup 6 0x27446588a3302ae2d3402282f9160e071c20083ff0b76195c18f8717042e2cdc035805d295e2bcc2b68320838f0be45838021008a2d345948b5b16321fa44eb8bcb1a1e274465889cf1466055c2dd866d1b220c7c59b81c7198e281424181e706661c5c3f489cf14660c841f88af300ba01aa0e3c7e913a232c44eb8d0f17960c7c59b87170cda276c43b89cf14661e640e3958909062bcc19083338ada52bc081806a8643060c2789556863f19b437942f9804201145948b5b05f22d345ad8b190fd2275c5e58a330b7619b46638a050e2e1cbc3968d9109060c140d9820b03ce0bb48ce80cf0bda472c57942f9804201145a68b2916321fa44eb8d0f146655fc17c85bb0e2e1cbc3968363060b01744898af285f32c64010804500422ca45a687e913ae343c1ca89db10ee273c5c589d1196228cc40785bb0cda13443968799038e10840c686c1247a0d42179c25f089d0b6e21f814d0e5e0b3e34d87a4855701ac14d42a38ada1164863429b8aae05343d342418bee13c427c932100f206f40b98f18843708dc22741f38cfe1d1c1918825097213c499041e38c5a060c30384f102e64c847a8415796aa055c0108b5b07062c640028b290fd2275c4de906f23ae273c5c58bcb160e28cc19b8cbf05ce3b9488882ed06ea06cc1e281fc83a3189c0d58dc88343184c609415782ae00120c1c62d0bed055e5aa8b5b053600840ab81a115e628cc5948b1900ba1fa44e889d7137a2f2c0c1856d054a3d048eb81c91c1e270c2418126830718b40e888250bee181c99083eb07520eaca3b817909d213b400a81bd0d060c84227909482af2d6c1ca8021030606845948b190fd20a944e889d7133e26f45e5891314663d048eb867502ae50220d0c0210341060e1a083e70536008431689130bee181c28c80390ec60d7c16d80ff06d217340c141d1886231ea0d2c0370455068e22584e10902225a01cc03912250686022941a8337564c07f915083073abc1f388250042060c0a286610a3a15a429c85f6830749f4ac981bc82db2bfca018ac882af1c5c63d86f903060bac099c8df0365049e1998132824b150c06b853f0eda11b2080c16328e503de1ff90ec81db07b40be800b05060c644d480c50f42143439e40e5970a38a2066d267179a2282042c0850c5501b63368f5480b30854194405789e20004029c63d02f21dfa01cc17318f5008602988eb243e21240e08021195e068401c85d5230500e60298849038200847188059007201b4029884903820084988805909ce487c4758ead0fda273c5c58f230e2e48ea010c05300ae014c424921f11d611dc01084f30ae603345c0874717521d340d080c917660ff42ec8124819b016401c806d89e613d422e811108ee14fc2b98013065e11aa010c053243e1c5c4248059002623ac0108b810e8e2ea43a681a303421fac5d989cf0bb22e2c91d82a28043014c01c805900a6004c90f871711d60efc42484770fda18144e889cf196e24344cf8b8b00da4c748dc827d02ae0d5c1fe8f7b06f602d41ce81e31f9a00840b184cb0ede15448ab406d80a623ac1df80590026487c7ae87630a3e47d2029c0530bb201b406688550ace190c33440cd800a01b402985d900b22bcc19790c1024e4d6406780f721563d42036c06d0c16014a036c06d000901ce85a92970e2501b6029806d2136033c02c810100a601b4094880f096501b602985d900b20a6c0369063077e01cc8dc80cd15e501b614d8053025201642bf87eb139e276c5c5887715e60cbc036916d160e35cc1e08d6f207e062cad388a301c901b62ec806d1ea20efc066c305207d01ce2ca80ed08e61aa4991405380a6175403988550ace44fc33481a1221501ce00280530baa01640669193019e06940398101a3720d22066c0cd00a6175402c87ed139e2e2c14f859700e7419c03981a307d2399c08040739ea23c640398100819b014c2ea8059019a430417940cd8b2a165c83381d080a7014c988816d019a00120b6c5c10b0d03368b68059063d014e00282ab03e60ee48c985c10b2a014c831867f0e8e40b423981a300f20b3c389819b09f5014e067805300b20e443f689d113ae32c44de88d904360efc0d18e67260e0de417c816d0199086e02c859500a60e444128717249a0074120837905f203345a68b1916b6086c56e43b98fda276465684ad139e33dc5c589d717962b1458c8b5b08722cda0f9c05907720a6c8c985c1019e165423981f3077e4c845e941f387720a6c02c919320ce07cc02c91b90536464c067834995e622c458341f38b821654239902d145a0d249ef943503e50ee6155805905e6464c2e080cf0b2a0ee4224854f104a0efc0b643b99d8a14f2179caf3169a2d5459b866f05a30cbc8e142ab80b20ee43f689cf17160aac16883ef20c50b4602c83b90fda273c5c583ef055601641dc87ed139e2e2c4118f51053e0bcc0b990b526f2181a155c05907721fb44e782d107da0aaa168c2d100b20ee4411882518f610640b983f28833181c0e8937885a301641dc87ed139e2e2c16883ef853e0fb6990851717be2e9c857800085a301643f689cf17160ee4411882505a20a7a1dcd1930c5a419c30342d196322d5428b876305a20ad4762871707da0c7c1fd8af31a2e0ee41969067221a19f42cb43ed8fda27446588ddf13ae26f418f8af316b6) (ReplayFast.packedGroup 6 0x50d49ef8c9713aa07fc00a8285039a16dc25d860922a21ae20abc16502f904be18c80630316064c6148e5f0a1a05dc80a855707fe1a7a031c7750fda273c67b8c1913b621dc4eb88d9137a274462583190316064c10b88c1128e055c03183c3053610a416281db04e2346c09786c126a5055e0d981ab02ae3a5a0e8c67f0e8e1b6476386da835747bc34d4039800a017c007803903561fb44e889cf196e2e2c0e886d91e55074658380e9269a491c57941ab80be00e43a386ed0d16003c2518021101e07cc4898b2916b62cdc57987eb065e27444eb89cf189632dc4de8b8b19ee3fd439288a11832085c4a389a503361dac21f81570e7a155c160419b8cfe1d1c38783ad04c6418a0a1c32f23823bec33c8267022e04da01cc0210072046e5aa820126662c1a01cc05f004228cc5aa8b2916b6080459b87ed13a2275c4e78bcb171633dc7a086751c1e1b1460f92af1dca114c01c876720020bda01cc039088e35d4579403986820f9c01c8913076e50d48a8875b192e4f7c00e84fd0799017e02f8004820318b42da405f80be2c1c5a680211652003c0a187eb139e2e2c4eb8bcb13a2172419b8a8b020e04043368cc708fe16dc615862c8203003c080814300421fac4e78b8b00be2c1c65f8a8b169a2ca45ad85c91e5619b43b98107160e0cdc51989cf1716274448689230ade15b41ba83cb0c5a060c30381a7021a2bcc2dc84f128ae2b146cb85cb00f1017e5a6866d0202050c0f1802116521fac4eb8bcb16b6066c2ae8baf1dca2b744eb89bd13a232c402f866d0ada28cc625892320020cb419784b509d62bcc56283e7023647ea0cdcb4d001e04040a1802116b62ca40f1859f09461fac4eb8bcb24ce19b42b68a3313b621dc4e8892320020cb4197833915e6066c20281d115ba0c6413281ab084d07461f389d9195a2744658811b23960da4067838501722b120cdc7730ada275c4de89d11242312c65880c5010a0674141861308a217f40c3858e828700140108b4d166e1fa44e78cf713ae2f2c10081430cda307a0a1cb4d0286066c002802116b62cdc59487e913b621dc4e78b8b13ae26f44e88c4b001e128c5838005146645b48f683370e4a071e16d872d087d066e002802116b62cdc59487e913b621dc4e78cf7171627446258cb1040235840cd418b878a10a40c5818f1ba1067610b816900c602c20cdcb07000a28cc8b691ed066e1c9478684d102d1050e010810116b62d340028b3716521fa44e789d71796274433692670285064e0c981d1084d050e67b8005146636c48e090010672140c57982f70ece050a0bbc50d059d05a61238217038601ac0b441578a22144c6e1414387ce0d044898f510e9e05cc1209435131e18bc00a4101801e00840808143000a2d545948b5b169a2c1c38c866f02ae444c57983c12836314c05d903e82af0d342cf84a302ad050e0808021028600145aa8b4d040219720a1c101001e128c010834d000a28cc5aa8b2916b62d341008b070e3219bc3f4894f23be27444eb89cf067a32c44cf89bd28b61c8c22883f11196251c09685570ede050a096c15b1d2e0c5c10f4101801e128c01081010b3e00145aa8b2916b62d3438c866f0fd6506c4eb8459137a2f2c7a0879f0d86138c096415796b63d045aa8b4d0cde1c6400287eb18a6506c2ae89d113ae079c65889bd1796017caf586c309c6087c4928990825b26442ab8933129504060108101025a2d545ad8719169904b60028fb714662d545948b5b169a080459b8f4115e61fa4a0d8b8718a61d5c4e889d7139e276c0f3821d18960b9467b887723be114419a812708ea08ac0c991ec8203001448983e7068200844078ec516aa2d6c5a684d3129e082c8e58369070a066a058c9470555003e007800480bb05dc365400f82ae00843f489d1196e071c02e81010162418c8b683bf0e8e2ca40f983e7264215b457994f1158a04b4778800e825b173433f947708d21c34a6f94bd20722e149d385490b6d040602e8157038e1d1c345802116522d6c58c87e913b621dc4e78b8b13ae26f44e8890d196e28cc376880f0162418c1df8fb915ba04b4583819d0ada34441048af322263574080930b01b23bec75380ec8413033c1df89ef046e09ec5458dcf084604ac562419d8cfe1d1c01081830c5a0c843039477033a492a096c02116521fa44ed887720c60efc3a389cf171628cc0f9830507ce15b41528af329e21084211831703ee231cad38d728163055c0e3867f0e8e112400786b10416113c11b8af31cee418a02ec1c700422ca45ad8b190fd2276c43b89cf19ee275c68789d1189628cc0ab8201166e42a4a5c84890372437402e80b110ba52bc25584b1025a154c831814d077e199c46086dc816301740108b29166e2c645ad87e9139e33dc0ab81c713ae2f2c519844b22da12440f9405d966e00845948b5b16321fa44e88c4b13ae343c0ab81c7091243744e78cf7297242a40dc82010cfe1d1c4ed8877179628cc02e844928ee2174a5784ab09621c34058812d0aa61dac831814d19c24f541df8679084a099c104405d966e00845948b5b16321fa44e88c4b13ae343c0ab81c7091243744e78cf7297242a40dc867f0e8e276c43b8cb71466003c358820b089e08dc579805d1aba418c58383bf03e61084145814c838f00845948b5b16321fa44eb8bcb1a1e)) (q (ReplayFast.packedGroup 6 0x4a029c1731b8a014a0cdc19b1699072e31685c90ace198481d860683372bcc0d8866d1466066a0d8c00f16c1066e3f789d10b621fa44e88c73226e32c452593c703660bb45b5833508ea562c7d7418b82f21fa208dc7ed023605e600389d082af003c59383d70b5904ae2fb84f90379049615984f70c0e05e400a41138bee181c8309490817f0b6434a40b3a2222bfa048c3370ada059408480d3017d00f6576832f1f1d00862b68f1a801f003c059802080731be42fa86fa8043024400788491f7a00e4007884901224c7406483fd10460efc23b803d00260cbc2978021092e15b429f8675113612dc1e489a301c20492059c4e7012100e6089800f08ee15b4048884910460efc98e803d2372004c3f6910513a2312c65b892300720d541ab81ed01b219d412e803d001e004c3f689d1023602444248823077e11dc98e91b904fa46f405941138122003c4248823077e11dc98e803d2372004c0108a1315ee1fb481f83fd13a2273c4ed890d171621dc7de839b073a513c05a8d6f16420a4c0b0812b016724341ce8163073632dc3f689db10ee108c21081db05c6230446f824f1f9a03a2015c0d7005614fa051c7ed13a2312c01c8cb1016644d45b5833508ea028a066cefb0eca248a059c7d10fda274465b8c4b0546475489a86710bda08ec1ac4091801e11dc0108091092e15b41bb8543007a004c19780b30dda024c0c5852f019203343368879113a0ff41e0898511e6243c1ab8ea507363fd406c910307c2237c03540b3801e11dc048853f0bae035c01e8013065e008424b856d06ee150c2f98879113e226c480895111e622fc4d188a100720a8c07980b30366070c18482170c9206c408981b906f618041298360816708741e98e0c812300f40078013109211dc01080b30fde27444eb89cf13b632dc4868bcb171621dc0c591b903361f8c9a08e6507f610d43b58157124615b4048900f163d055e3368afd17723a9c6ae81571bc9066e3f789d11962339410089cf19ee2744491838f0cda21d460c864c83172124a3040b3807a003c009884908ee00847db818b0fc618dc9a08e6507f61dac0cd91b924b62c7c3f689d70d2602ca0cdc00f03164d041fd88491cca18dc3f1803d00263e942a480b30fdd062e01e800f002600841008fb7024105f611f8b2081034e545e2404386820e4c183403d801e062c0be804309e6010c00784770042125c2b68543243e41340c5871706ee14fc2eb803d019204141fe892310f2227c44d890112a222fc35580810a963e2423d824504920b2489d811700d102060218021092e003c0c5853f26ae14bc82683770bae11dc2b6803d020a21e44c280c9124622744d0899312be487c38b8543069a097c60c92af0eda3b9450686ff0d2e0204147821e8317212496e4187959a3b442308c4c82fb003c3f1884926ae4d04732803d086646c20adc7ed139e33dc096c767016319d40be40438086413400740638cda02c450686990e5e06ac23180631cbd02c62288475049e0c5c1e181ad0161040e80084748087003c42492dd001e00f413e8477008615b408193331689040e007847700864d5c01e827d243e1c5c081812d0ada39343f68d3713a2275c4e78025189624840c589bd027e1624151910f08a2061c0b28163074e093c18b80b102b614ac3d0412d801e11dc0219357109200f413e921f0e2e184c307819b104618dc1df856d0fda27444eb89cf13b632c40c589bd171633dc43b812d237a2cbc51d84210ece1d5c18b8386825b1fb44e88c4b182e276c43b856d139e04fc67b8921121a32c433791df02ea35ec0e5833f1886114414187048207003c23b804326ae00f413e921f0e2e0d34311819b0ada39343f68d3713a2275c4e78025189626f45c5813f0b120a8c228818b0f8e040c8de8337151602d48f281b909dd040e09f866f129e040c46589470aae04b20c5c18b169d066e0078477008615b49ab8849007a09f490f834d0c26183cab188230a3a0efc33281d30fda273c4ed813f10ee108c21481af237a0c6418b8463129d010e0079357069a11dc0108a1316422c8c58f866f129e1fa44e889cf13b62e2c43b819b008609f20cdc03d001d064e29b820682cf15b46258166831719bc8a9417d93a2248c4eb8bcb139e140c80088690cb1059e490858b02ce443a08dc605140d04066468a1681d30cc41e091071ab901a6228847504ce0e9c3098301221d00e62b6861328a9003e002800f1c6201a400780210072062c42a862d05b901a6007885500d2003c98880210235017e0bc86330c0d00e6988800f800a04048b680e92372003c5c78adc801f03a4007805f00721d1c36c8825269a0efc1058c6515e503a6007805f020200e407486d900b71fac4e78b8b1e5500e60808021149200e48dc8a3316522d545838af30cea44443f5856d00b500e6007805f00720404010817d03172ca45aa8b070ada4cca0bec23704ee1b642e480210c5a181c16e8dd301fe20741d1410180be003c08087471226066c7a6843503a207cc831867f26420fac2378211003211e2080c18b02fa00e402f800f00421b645948b5507062bcc33a87eb065e30e44e8847f21a2172431681830202181c3eb8173212a11bc7ea417d801e00e42e4805f02fa062e5aa8add070650020bec34107ce008436c8277046e0e8c07f8c8f077a) (q (ReplayFast.packedGroup 6 0x5f2023c05908ee004c06f81b52182061404980a7023604e43eb87ed13a231cc65b8b790e2e0a5c023418580b2004c2ec87ed13a232dc2cb80cf22d1037e02c801301be024c13884770cea06e40c240df80b2213c372801308ee06e43ca80de83730d2402c412788ee08fc1388573024d06164488248808f1fbc4e880470ae64c9a023c7ef13b232b425689cf1716275c5e589d116162adc56782e7065e4abc12691111772011c7e68c690af6411410684ee8247288c5978b1102a62b5208dd1b9222215cc0918af8814f2cbc58881851579021e3088d3b023501c6131881913c2242c4f489a30192150c33a80f30a82029c2bd857907660a0c14983a10bf21bea02cc00500e206d40dc81d103622bcc345879514662cdc58c83d70ae612243f48c7713c627444eb89cf13b6185430b8c73196e2f2c67b8877183234fc31382090456091c0438217038626cc298830f00b108261eb8011176a0c3c26641d180e206d457990c10362074459441b980e206c457983d70fd631dc4e88611196e2ca42e08597019e0b8a0b2c6d313c61c5c81685970b2a0e649788f4308e6151c19341278cea4ff200bc017008e092c85c86ca81c3059427740df8246282c06f8af680e300140708071036a2ca40d88a3315e60f5c1048b3704021d743f68d5113c627444eb89cf13b6186c5e58cf710ee08bc5aa8675087a14c44e18977024e123468091ff0372307c314422f8e2e1a2c3ca86ed0cfe0c8c25c94b7099a13c427c8015056a4054319807907f6194c0de420998ba18b40d88af318e634d4303805316aa32dc57982e3065e160c4e140e18362001419a8af280e300140da857f036228cc57983d718ee1fac4e88c73196e000c5bc8b070a2601c45aa8729041101c6070805f0cfe1cfc3bf816b0c6201c2070d0c10b82464c3168113069617dc1a7830320c208bc07085b6822717043168112869f1d840cf87ba86971704316896b02250cd60918b0683c714c494d81b281bf18442b687ed01be34da0dac03d04c6168c0da80930856175c29f8493065e213c23b837701460d2c06486e509e615cc0f1913b1386227469c898511e6112448089a1042a36ec4508d7501e60cd4123434b807a098c2d181b5012610ac2eb8493065e11dc1bb80a300062404a2783fd020e31e427982810ae6117489d84b70bb238221a4c84f03810cd62a185d90baa117427a80d10dd106d601e8004822b06d42fd400f801e0452199c00f2101027e007809e8663003c2474321801e17ba183c00f0bcd0c16007838c85f3003c6384205801e081211ec00f04790bb600785ea85c7003c5ff42dd801e30d216dc00f28cd0b6600794d685ab003ca7442d1801e130a167c00f1abd0b260078ef284e7003c13942c5801e376a161c00f0b650b06007886e8567003c30f42ab801e50ba14dc00f0b390a2e007855e850b003c75a427d801e28ba13dc00f0a9909c60078b5284c7003c294425d801e2b0a124c00f164d09160078b588483003c58b423f801e2cd211dc00f16950846007875e83e7003c56d4141801e2c12066c7370f1500f6007803d143e2d2c57481f3168e1fac4e889d713b631cc65b8bcb10ee42ec0a0847702763b6c0e481f70386231ca268b790a4e0844596857327aa049c5b58355019a0b340688319043b06b436e4211801e00f45a581f3168e1fac4ed887715d2274463990bb143e050423b813b1db6070c5bc944d0a4e273c5c58cb70146170463c86371cb2041c1a5847f06fe3a0461c824d059907ce007803d15d22d2c0a0809303ba51120a0c03d169901b61ee8815058a319202cc923183e026409340578e86015a01ec0a30afe07cc23b8013043a1fac4e88cb118e632dc67282111db6050489b8b790e6a07240368b310b820d7402c803c8423003c05181f300261fac4e78b8b13ae2f2c10886370b8231e472c810708fe331c10283fb1ae500f601e872b108908760f98093109e08740ee823b0dca4a5211dc093002611dc62e866d196231cc601834f124615cc6b58b2e843b07cc42780a300260704108c00f0cda11dc1688b34828319b43f589d118e644dc658872b16de21146488815040608540ca81410ae107ce0d880a30afe19b43f589d1196231cc65b8ce5040e2bcc5bc8d350e6a07cc104c9e505a907ce3f589d118e62de439a866d1962081c65b8edb039201b459b85c106ba08540f9406d8fd601b44e842078e6e2054161869683e70ca47d541ed87b630020f3c33b06720bda0b8c1b306c2237c0b8413b8e62185469540e18276361205dc1950d2e080c16182d4814703840518377000a14bc0078529092e11dc308866d0e56124c697881313ce26244aa8c910176003c2948477239a125a0f1c5d7138104862b680cc81bf037c4e840a3801e03840518ae3163e2c9c9cb8b228147003c0518b4b289a31dc308873881470384090847700261fac4e88c730eaa003c3f589d1196211dc2b68b5928a6028a090caf303624e5c5ad40e182420ddc24b849303c6003c049832f01ae14a423b856d0cda03840f3800f065e11dc2b68e070a51079e23b856d0cda036487383e083c7048400240e187be186c070912c82af01940d9894d049e15642268483095504860908ae31652024c0ab41d387be410463b41d18c2235420cdc6110686062a090c19b01263edc23b856d0242) (ReplayFast.packedGroup 6 0xcdc5c78add18d62d5433a864516520b5c5628281166e43042e08e0b02ca1d849ad80970c7233bc05685b4813b54140018025014628cc5838b2922da0cdc5c78add18d62d543f68675066e0f1c4e889cf013a31cc48689c31716478c1cd856f1f1214c40f783f08157100471340a780061cfc33f8631068a1f72051c003004a4304a8f811307e5026e00185c11c16173c851844e80e31d5c0d5406d88e601dc33f8749001a000c722821b0d6d016e0808a12804b06c40128a33166e2c1c5a6866d078e1fac73189d113ae273c6588c73179633dc10191b523c6363c103805b04022ca409f861b183e03340d989ad01320fc202dc7eb004a000c4e78b8b2a3e0a7a024cbd50481011e19b81110fde27444eb89cf12462f2c5c58cf70aee15d45dd8e8d224e1024129816f05ee1b0c7ba8777032500f600185d504e900965a681b122da00945948b070cda0f1c19b86450fd627444e789db013a32c4639890d20022e2c43b82071b1e0e6c1ce91c51f11009602d8025036100c6001823304521a3a012c5c1160e0094009825f0fd627444e78cb118e624345a6866d040e0f1c64386170c2a1654224869908c60cf409f81e906d9009600185c10b2a1124a8f862d0fd627446588739141a1cac2fb8b5b039642d2009c34d0007011c0dc84770026009413185430b4614bc19780030146125c34587550c2219144f389e913da38dc52d86770cf2240c4de887701b2093c14188cb007a19e4036822109be0124018406da57e02ac024c7730c9100f639887330bd9000e0dc8013004a0cbc023852f0a86098c23b800309e615cc01e837700da279c4f488f7120624ec4ca889d137a3a048b488a11aea19ac33b8679041601c427a848908ce0124085822b090e233c1898a7f04421af4055404989ea082c1bb852f04c61c5c39887330d6e026c06a844911a230142a98881009212ba038c66b1aea0cbc450854304c611c435a86b70db21c5c2a5803106261dcc115406d804a06e40098263008e14bc1978477000613cc2b9803d06ee168c2a190bb16f234d476d871701961cc433f81c90366233c03684f5091201c433b867904ce045c04d8e0d11e62e2c67b83090c4a16ba04dc20b04420bcc3594071913a3adc48d818e80db00940dc847704c6004c023852f065e13cc2b9803d21820dda01ec66d1e91000e0dc8013004a0cbc023852f04c6168c2a18477007a000c1ca813d019614fc1908b790cea1db44f3889d1d962654287857b062e3b9417584d711c5000e0dc8013004a098c0648003120226c4a27403d8372004c012832f008e14bc13185a30a8611dc1bb8c790cda1cac5bd810713ce27a44818995228a22744de8d73042a15ec2bc84e305061922012c1b9002611dc012806d04fa09243f6856d065e27444e78b8b19ee228401e823f18321c940a1822a807b06e401e806d008e091423b8025049215b400987ed041219fc01f868b065e44444e88efb1246026c1e081410b561f8c03882a50c1e090469d85c904ba051c08f407180da06e40098047007a1a2c122802504920cbc23b856d22221fb44e88efb1246026c1e0814107a619e465b8ff513ae26f413e85d30bda072466f88cf04422e3c61483fb00e1026e33c87ed13ae26f4197827d18ca07f481f80d9050603b4062831c80db06e400983d7004a00f4345847700da1fb409d8c7713a2275c4e789db0c22185c6398cb7137a2f2c5c58877142642ec5bc8e8122d20cbc0c7809b1df6129c1268d5280db00940dc801307ae0742012c03d0372004c23b8047004a09f412287ed065e01b411f81270ae6009c01f867f014e090449781f280db011c01282450372004c3f689d717960cbc23b89d11df6267c13e803d00da0f041e983d5028204f4182827104123b942bd8361049e0bbc167406d804a06e4009832f008e1fb44e78b8b1142275c5e5827d007a40fc0fe80cf05e20904036830505b2082477280b7094101b601281b900260cbc3f689cf1716228423b89d11df6243465b827d007a1bb409e814106660a1407480b504a61aea012c06d0372004c1eb803d0d1611dc3f6813b18ee27444eb89db0c2e31cc65b89bd179621dc85d8b79004a070c0c788c3065e3bec1aa809b0632129c21481ad01a2076a04dc2cd013501b60dc8013008e0cbc51383d7007a1a2c23b87ed18ee38740e989d10c2a033c6398b7900da464c266826d166108363b6871b0dfe4abc77282948413275c5e581b90026011c18282d905aa1afc9fe41d188ee011c6d18b2283730014023803d0d1606c45798b5b14661fb41eb832f13a2275c4e789db03fa31dc63281d318e626f45e58b8b10ee42ec5bc88a10e62063c0e481c31dca233c1238221049a43e472f418f8c82149c0c781c2830b3b940c241b58cfe1d2427883230971061606086ca82fb50d4043411b8c5a0bfc22d40df9b3a12f2053c24d13a2273c24f892317161dcc290837e804f470c32587ee804b00940138cde810f017c191801480e31f8c1828ee70cfe00fc2d4405984a63b941bf810d0189011e02382630b46016404980d70a7e004c19784770cea01c42798573230901c602c87e3008e098c2d1809301ae14fc009832f08ee04e4064807100060ff430889011ae626c424b404781be01640098093008e049c3f6404781be0164009809308ee1e540238021010e))))) (q (q (q (ReplayFast.packedGroup 6 0x25c10080d10201025e05480110fd627646568055095a009423b80970276274463980ab0fc60404308856d243634dc09882c11026037406982c70392057c090410180220154a7640d18c2216240988813089219fc38b86b704361ac2054c011004a11dc02a8129008e04ec3f589d1124231cc62580a90c2215b436a8e330026486c3088813058e15b46fc8d3703ee019445389450426038a054c02508ee004402a81291bfe011a011c01101560154012847701a2025c01182010fda27446258c731242016c05486111a6e162490d8b7d02620b0440980dd01a6112438b82c703ee07242de88bb0242136c9a78397017902a602a8023002203443f689d11896016c4ed8877139e33dc4eb89bd18e6009423b809709462bdc58d8ab5078e043c6e591e3190e04ec60c818f0c2e05340bb40238006009423b801100aa025c05586370b92374c01186d91bfe184469480030262204c33f8bf48047009431b87e3002202ac02a847700461fac4e889d713b631cc4de88770152184465a8130815304040128477027601545098af723c60f1c18c8e63217a063c21480a91cbd040602a8011004a11dc04bcb230c22025a068c003015609dc09484a300aa009423b87eb13a231cc06892c71e49034600880d10fd6275c46c89d118e601545058af7159237e45be8dd7049a0afc046c1c30119034658081af20be2b5a056cb8b19ee04da055c0550022009423b87eb13a231cc850861115ee2c7c8da8b2280ab004401280ab015a1fac4eb89cf13b22f2c5c58cf7195a015406880e9095a0e2c0804027866e009a080cab115ea10e457c40e980061f8c2e08c791c164d6c03b853b039e0c1a066c0030fc61c1a02ac003002202b43f589cf19ee2e2c055802508ee0b5c227805505624c3406680ed05f215cc0748d9324c2041c30e85ce81db4e2c00140cd802202b43f589cf17164c3415880ab141605b4564809b097e0be2056d0c10157004401284770fd627444eb89cf196231cc5e58b8b19ca428430a8617015618d405a80d10e56033485e80ad066e070c0e480590cda0ca45b540cd804a004423b866d05a2033406ac449226502ae012847700221fac4e88c732142185c30a8cb1139e2e2c4eb8bcb137a128c01e81e50c6a02cc06891b50155034658083f9016f2a3c63c40b3a722000a056d1b5157502ae0098ce515fa49a433684e31922081c54b846281473bbc3f5409f9916000a04bce631601013600180f90bba3422023ca2703162c8a008c011008e025c3f74047802200940a0809f04ba024c138827d08ee011c0268241066e0ff43f789d113ae273c4e18fcd17962e2c2bd82e70065011e12e809304e219d413e8795008e08fa04fc0030022009404982710cea11dc1c2809f046e1b4c16b85a501ea0dc45fc8249047a496a04fc011004a024c1388675028211dc11d8337013a066411f80d524b6092204ec84f0ace178c72b89c50cbd025e4e78b8b058901fe2b6809e80670cdc7c4837d021a05ba011cacd037e2b22008c02501261e5423b807f006602743f789d113ae273c4ec89db121a24845e58b8b195a21dc25680a3015619d404b82e71cc60f1c00880230c2a185c0ba840681572cbc6cc8abc81472bfc33a80cc802f122460c8016813b0094049807f0066027423b90c10fde273c5c580a3037e4aa2019c00300fe027401287e3109e18dc02680330b8216d470594f70ec202b49ad40338066009403f804d01261e5423b80b30fde276465684ad13b621dc4eb8bcb13a231cc06391e31cc60f1c30b861101562c8458480110a620b9c10b40b38fde27444908c731896009423b8ab115ea2b2457b8df90c2215b42c582a5243634ac059858901a60b1c06d81f103d631a2019c003004a013431b884f0fc6027404984770da653dc3f789d1016e2e0c019871725220342019c0030c6e1f8c8a78f270d022e8c2df80332566103a068c7ef13a224846398c4b15fe2bd457b8df90cea18442b6858b054a486c8008d2b10d2162416380da816f000c2e085b51c161d84793407f813a009404980d100fe02dc09180e9804a11dc33a87ef139e2e2ca0781d5056102de00182370da60e142d28bf9229e430c38b8a3c80ff0344094809d004a1e5423b86370b9a035403f80b7004a11dc0df8f2480ff000c11b86d3070a169403f8e5881b34e4c00140d180060274012809304ee4304068802508ee00843f780a313a2273c5c58e8724c103462f18567109e306a00bcbb1002d031e0c58ab481472744625805b0042028c57c40b7941602da04ec0250126077404e80c6809b18dc427804c818f009423b87ef13a231cc8f1865515ed02de0c58af6813b1fac012884f0382000c04e80c7072627444e78b8b004a024c7db8477281e15cc491832d016e49840459108818f1fac01280931f6e077423b89d118e6031c06880d58006176442787e30c6e4e1c4df85b4818f000c4e88c73004a024c04e81dd018e478c05bc00318e632c40ee8afd15fe300c6c7820b077e158204ec7eb004a024c0ee8fb7016a11dc4e889d718e62f2c05b809d01a3478c066caf903aa2bd204ec84f0fc618dc2e08c790b6a02747a281cd294502de4278567059502d6a8f80028147273c67b8aff025a2bda04ec6370b822a0c6e08e58812f2c2c0238ab2804b06c4a828003013a009458383c722da) (ReplayFast.packedGroup 6 0x10c0278717002a029c0948103015202b40ed81cf036a07540a683bf008e1adc38d846928ee03ac81c8da31641005623b827b0c5a173408181830c0e017c331865f02e6145429c813d036a01e400a814501a20a640bc82de809f025c05a8043009e064469587eb0c2202c44e889d714262c8c58f8efd063232c463989bd11b22f2c74b8695253a138c13784a9219506460278097016a097c0aacd2b0163010c30886150c2e284c5918b1f0c763bf44e889d7139e314c6588c73137a2f2c5c5820709c6070c0bf86490761013e05a809700860ebc308856d05561bb409480470e561cc43998a1f0fda31dc4e88921010d00b63f180a9009e00b412d87871a7a3e940aa8478812f004402180e31a56010c23b80b5165209ec31680110b9a040c30d818300be198c32f81e10ffa145429c813d00f2005414c83b5277a0bec3f689d10162064404b86a0832304ac05bc0b7068d02c605480b12589038e23b81030e2e0aac08d82a1020201140524087825234dc0c8806503922514452821301c501265668189159d011634385c4808700440228093010e010c138884f027202d437287d705b608fc0ae867500910806246803682bb178c2b3815d0ec207843344043808a004442786e5016a08040498103010e024423b879502521fac4e889d7139e312c5e58cf700b6001c5668b1b1da22c8412693ab222221a4364833b05ee03043138f8a8007010c00140138026126a0fcc1f90005086e662800282bb057400142198636000a10ac673000508261d1800283fb0d6c00141ef98d6000a0f2c3150005076e90380028377004c0dd41d58b4a000a0e9c437000507463c18002839f09dc00141cd84ea000a0e5c5df000506a60d4800281eb03d400141c196ca000a0dfc689000506f616b8002837340bc00141b5ab7e000a077c0ef000501be0378002835f0a2400141ad8b9e000a047c08f000503ae075800283570d1400141999c16000a073c01301cd065e5c1800283270ef4001418b9d12000a0c0c3cf000505fe009846282f354fc00141759c6a000a0b6d5cd00050596ae5800282c305fc001415faaca000a0add4fb000505366e78002828f2a7c00141438ac2000a0a0d39f000504fe0098350827b49dc0014137a4f2000a098d151000504be7f98002824f324c001412199de000a07dc0fb000503e607c8002823f0da400141198026088a08bc013043d044e1b78002821b0dc4001410786d6000a081c3410005038e00980e282030f8c00140f787ca000a06cc3670005034611c8002816f08b400140b38462000a058c233000502b611b800281530e140014087802201140498477109e1b9405a8201010e092413e827102b608fa043c0450022213c37280b50402024c23b8087011707747db87eb1a5627444eb86110c2a185c658892317962b3458f8b21253a358c7a9833b198610b410c4087800601140498011016a213c37284770f2a04a41c2800300220d043f4819b13a22c7c0458b20808b06c400180110682011404887950252021c5198add16321fac054818b1652029c25f8b368153000c0088341008a024404387eb139e2e2c4eb8bcb16322b74519824d097e2cdc2e6862d01522d549d582e71eb211fc24185b7020e0e041bf8405034902a600181b500a602a408d40ab80060d0433f82592b9a1112034c12900d1029e00185cd01f24e1c1818473294102460018385046e169406c4087808a1e54094804d010e0242034c61100d102460018011008a013413b809102d62cdc1008a3315ba2ca43f7849f0ed6029c5aa80b1080a046413240918006159c2f186d10c5a110408e87d721b2572c03c40458362011405587eb13a232c46258c73016a2d3456e8b19165237e4abe809081571e5409480ab0166021a055c045002202cc3f689d118e62b745948df90002025a054d27705420ef204bcb4d18e632c40ee8b551eae16043378fa110d2040a022c1b10006547c02287950252021e5198b2902f2133a034c56d00d101160d880030022547c04b8001008a4fda000c0030682014c000808709e2161204bc0030022547c1c2804f0dbe178c2b389cb09b211fc21d83f503063d840de8229050e090c6dc8b4c8047008c513409188ae32c4126866d185a36e480084830431022615b800280ff279c4aa90a680d33184014818a80c7000c4f1808918a501564a88c4b1dd621e201fc611102251e2013c0030b824e2c8c983310b29008e61d8dde8023008c013825d002208fc5f181408067123417b81811d2900963f789d1139e02b449140118046009c12e8011048a050413e802508ee00fc12087f113a2275c4e789db137a2e2c43b80b704920a940348333066e024477d81210066072480a810a807f000c0118141004a11dc03182490fde15b44e8805505360cdc36c89c3124609c4335803f229d01a60b08613078a065a031cc79020e0b4a013c011004609140a0827d004a11dc03f823f00c6009c12040638006008c03f823f002200940a0824504fa11dc25180b504920acc4e889d7139e276c6588c4b124226f467b88771832018c11d8277025e07ca031c01319ee30642b9866d0d5604fc6d8833f00c601841e294af01ee01a203fc0250046050431b85cd0fd6273c5c58a8b020e38a202ac07f08ed008e0018011004a11dc02a80ab00461fac4e88c4b18e6)) (q (ReplayFast.packedGroup 6 0x4abcafc40698c2e185434b820702fe07ac0f488790ae617c437d8b2e80bf011c23b80130066097c00a80930fda275c4e78d2b137a33dc30a861700be2aec5a38b2d1762372c2a28c192bf1017e3f689d1196233944e789d7179631cc33684771a56185c30a8b8b002a1a5c103817f038607ac43c8573156e01645984047802600cc12f80471f6e15fc3f68d2b13a2273c6588c7319ca20540ca8b4d0406081c34b817f03d621e405d8573166d011e009803304be2cdc69587eb13c606544e883bf1962339402f85730c2a0f640e488cf008e2d3202fc011020605ac7a3906d02f605f2009c013009a005400887e30c6e170409c919301024bca009c03300d22d340198d2b0fd627446398815032a32c4672857f04be017c30a801280bf31cc40a83bf0022167c12f8103024a017ca1a82a70cd6348c38a81fd0c0604aa034cfb7169a17043f589d10292165202fcc73102a06546588697040e080c0bf81f70afa07ac491401381aa004a019c01500661cc4399872b1576287c02f8b2d0fd2275c4e789db17962e2c67b88772bfa11dc2b98bb1183202840888b89091a009419c833b08360bdc188914a80bf00cc3ca81dd009a57fa019c1dd0dda0054019847701262afc5138b470e6e19b40268b310fd215cc4e889d7139e248c6398bcb171633dc60c8bb1007626cc04c811106720cec13c8502809b0044021c10324161f8c34281cb232500ceaff8033002a1fac4e889cf19622e2c67b8ce500862cdc5628e25022215cc3128627004a47fc19c833b0615010e00881dd02be010c03a81dd0e2e170400681d10b2a42d481c404380f203ec8c9403383ba57fc016c0010021005603480b1139e33dc4eb88d9137a005411f805f010e00b4021824504fa04a42a2803303e609cc25f8dd70ee601341204033805a06f40194069802200b40538015008601a4019c043002a1fac4eb8bcb00be09242b68087005a09140088103015202b40e78033029a090409780cf04e20b640ec8d10810f021c058c0150565021e00a8087047e1c5c01981f300be00b4021824504fa04a44eb89cf097e127c46c8cf704821dd43b98dd7009b0134025824910f61d9c10b4087802a1c5c0198043005a0044034c0690fc6040c65a828a806700b400a8011020602a405681cf037a06d40ea86b7029a0924224947708d2033c0758d1104ae15b417e82da805b005402187eb13a232c44e789db10ee00b40f980b1048a275c4de8e9704e61dac29580e5047e2e2c5e5823b04fa0934601808714be330c1078405067600ca072c015047606c43f1863710860fec043c9df141a142404340b1802a00b40f980430fd6276c43b89cf1716275c5e589d10476091413e872d0e5e021c1fd8403080a19b412680b1175e330c11f8773091a069452f40b18cda08145d74087802a010c122831904fa00441ca8fb9031a04fa016c087005a017c12f8043002a1fac4ed887713ae2f2c4de89cf13a208ec122827d01da09242b68097996219b42718c03141a21e4800845106720ae414188d10c92361c08b402d805a021e02f8015047e15cc02187eb139e33dc4eb8bcb0476091413e866d24ce21e419c833b016a09243b3806f85ee140a016c015047619b438b8043055600543f5805f00d2004407682490ada091411d872f0e5a27444908c4b139e09f4094900110f20ce40dd8613295e162c16e84c10ba2188c0164069802a06c202fc015009f11dc0d840478fda2744639881507b232c44ee8f90806f03e408181d30351005600a8037009e02d402f804700d2284c58d8acd0fd627444eb8c73137a127c0a98773152d01a602f80370ca9013e01b825f016a013c0aa805f816a005402f404f8022040c01b8068809307ac0bf4037802a00dc02787ed13a2312c490805b00de008402380970e361cc43998c77010e0122046cdf9011901260218037009e01bc04b8c77002a1fb44e88c4b00b6011c02489d711b204a458d8153016101be00a804f00bf1fb44e88c4b00b611dc02f8b2903122cda02fc04316b5011e0218129008d013e01b804f002a010c026844f00be1c6c091806f02a1017e00a804315ae289c5988153162500de0278717002a010c0088103015206f405681cf036a07540a686b7019e112423494770fd203ac4e889d72072312c5e585db1c721632011ccb1004631cc15586ed168e2b5c59880fd0e6e1cd401d8a5f0cda09344d986c90a6a12343bd803705d20bd40c681c8809f005402180b5075e013c23b86110686017c39581891659017e00a81290335013e02195fe802b0044021804f00be029c0728d2b0fd627446398815077e00543088187165219fc089c7e302e900562e6810308ee18b400a81830c0e09ec331851902e606d403c814501a2044a072c05f0022013c0818069947a076a02fc05f0022013c05385cd008601a42278197023a06fc31b80e4823b04a40088043009e1c5c00a80a7008e1cc438d805f0fd627444908c4b012e31dc1638b290ada1b5404340698022013c25180690fc618dc08e40698022010c0278717002a04a4053805f012e31dc3f589d711b202c42b689d118961b5416380690e620f6c0e4887f0096375c56e40b1858e284c5918acd07b61cc4046c08d1bad025e02181290c22185430b881114262c8c56687ed0e660c644ed81f710ee231c10e405f8022) (ReplayFast.packedGroup 6 0x1dc0688136802702b436982190b421d8407d81468013001c00881ef00122ca4003873f03de004412c816d0b8206642cb808901a20f42004c16b0155001e003801304921fa44ed887713ae2f2c4de89cf13a20024122801708ee15b411d827d004609c41558fd1012d008e0038013002e0024122801504ba09243f489d108ee15b411d866d16d600a44ed8877139e33dc4eb8bcb1a1e26f46258cb104fa008c013823f18320c7c0e38775033900a62b681a08047001c11d80130492005c00482450fd227444e78cf713b621dc23b856d0cda2dac01389d7179626f44908cb104fa008c3b982c9170e14cc296824d200212d42fd4023800e005c0048245002609243f489d7005a167c4e889bd196211dc11d827d00220e5410b82470052008c03084a3033900b65e59267047500a665881fb010a05a445d861302cd009e3368477002a097462582a30ada004413e8395034e020c51a8d3d047e1f8c31b884307f613441489001067204fc0ca84ea8047001c00982490ada005412e87e913a2312c658823b04fa0b7417694af01a601ac05f40138012001c11d802300260aac1614023800e08ec00482450fd6275c5e589bd13a2267c6588011072a097c009827105560c148eb8b9d17e6300c12982eb1eb6045a009c007047600240d884770cda091400a825d0fd6273c67b89d7179609f4026823f0ae62ec45b5926706720cec0374009800e002413880110026005c0118225047d008e003801504ba09f42b981110fde00944eb89cf0672140c19d8bcb19ee2ec432c4017800e06c2009c007009d002600380930361001e0048477000e00440818013002e07747db80a30fd634ac1df89d113ae184465889bd030e050c105869704c1005e009800908ee001c00a86ed002e1fac4e889d713b232c463989bd179632b467280231a56205430a86170c222c8c55a8b1f159a0f642718a0d1d2e0b940e181c9152e12a412388a503ae039a011c029075d005e0088009000e005408187e913a2273c6588c731716005c40a83bf008600841058aa3076a300c1fd8abb15a62cb412690188043040c0a14017800e00543f489d1196233944ed8877139e33dc4eb8bcb11b2004c0048477002e008455d8ad3168e2cb4a4f8dcb02762ec460c914b2bf20724128824b119e046468d4021800e002400b87e913a2276c43b89cf1716275c5e5801308ee1cac011401780220054081920b0d0a1a1c63c839302c1004e0048477000e004404980130116213c37280208027002404981dd000e005400887eb13a231cc40a83bf196233944ec8cad13ae2f2c46c899f08ee34ac30b86151f6e040c1ec83930286070c031810704162aec5698b45019e402407980b9048d002600880091f6e0774003801502062d341c9806280131bb4009802d002600540048ac5000e1fac4e889d7139e276c65889bd19ee21dc6728017166e2ec456e8b4d2bfe2d6c18c904f185204ec062914b0385005e0048007002217040cc8259004e00f405b800c802700540048ac5000e004c59b87e913a2275c6588c4b18e626f46878ce5002e2ca42b591eb15ba2d34aff8b5b209e28a40388e96802f00243f489d119623394639857f169a57fc3368815017634aa009c0110206046c31681010542011405281250306019c09540098026002400986ed002e00b60148b28802f0044029811b02020a840c940138f2a004400a800700a21fac4eb89cf11b2343c5e58cf7002600b41c9801700661d0c0c04017802a2b745628b37002e2c62019c5d50ace073412d877f0f0203c2016c10300ae014c09e802d0325004e0088007020617040cc8dc504b2464c2ca80130d0e0d1c15494b701b23f82016caa30285004e0e881cd00f20a84039400780220e54009800708ee00b40ee803301461fb4695819513a2275c3088615133e2f2c5098b2316420f640ef88e7041900ce0098007002200b423b8fb704be04e43f187ef13a2273c6588c73133e07742b1806906c900b600384770dda00b4014c56d0c2200441ca87e918ee31844e883db07b200a46258c7312424734409851100ca07dc4a288bb240a10bc06f402d8026001c049847704be00545098ab516460ebc58f8efd0fde04ec5b78c5313a2275c4e78617196231cc5e58b8b040e070c0bf81eb00b1001e0038fb703ba004c12f87ed1a5627446588c4b18e620545a68b29032a160403e820718a601245b540078026005400387e913a2273c6588c4b18e62e2c67b8ce5005a2b1459b8b290ad647ac01986190222170c8d495ff13c60f640e481b304020c22019c7e913a231cc023402d8026001c004c6ed00221e545948001002a1fa44e88cb119ca275c5e5892118e6312c0088395004218448e6921b018e37e41ec85891026034c28880db099a01940fb8009218a46cc4a288bb097a14cc01940078026001c59487eb13a231cc0168611008f57fc409402d800e0044081802d13c60efc09282a70c5a01140fe812a805b038c00840078b3e1bb40098795005a1fb44e889d71962312c63989211796339459486110ada486c40982c7000e47348538df901a6144426684eb039239348d9868d08a207c4499814b0d9100ce27280bc8027011c23b80130066097c00a805f1f6e1fb469589d113ae273c30a8617196231cc4cf8bcb19ee20540348abb165a2d145d88c1907b2))) (q (q (ReplayFast.packedGroup 6 0x1b1c0878c19067a1de415d8389051e138437d4015800200740098019002e004442780930a7e19d406b84770da602b400a810502721f5c090816517f21d4c0a3878d033e062c41b85c6803b00040038013092e00640088477002e13cc2b9884f012614fc33a80d7003a152c11a80c902721f5c0ae84f50912368466b850300aa266419c89e1239a35f40d1881507b211f200ec001000e004c24b8019002e0044049853f0cea035c04886d3015a02a419680f5021a169c1df917e8027000400c90c109ea004423b801709e615cc049853f0cea02d422e8111083a11ec2a580130191006e00383c70802058c1ce4019800e0004004801108ee005c2798573012614fc33a80d706ee006424b8611029e006c04e845d0222005419d801d13ce25544818961082a16246e68a3518320c0422881c4803b000400389d3092d00560008015000d006e0038001001211dc24b86110ae614fc33a80d70a96093400d89e71312240c4ca889d1e9e4abc60786c906760ce4228848705ee10141c0401b9026001a00cc001000e00241bb801108ee005c2798573012614fc33a80d70f2a02d422e81110036006427a848908d623d419d85030672257c4c289e1126e267c6d5881901e60f641ed81568037002400380010022024c29f867508ee005c2798573016a1174088847b06ee035c30b8615003213d4244846b11ea458c19d85030672257c1b98255130a245c4cf81711ac63d3c07983d9057a113420f81d707110066008884f0ace17540cc913e802f00040038011109e024c29f867501ae11dc37280c9078e005c24b88150ada15044f040178692004200ac63f092d00460008004801f268c95540098002150a003c2630003000423b8007002a00441ca800904fa09740078249002e09143f7802913a2275c4ec89db133e26f45e58cad10ee006413883050cea2e7401691d704aa132416786fd2b1e0bba00cc009002e091400a825d001e1fbc4e78cf71716275c5e589d1000211dc124856d04fa006411f8a35183204449a98b89004a1234800833902de0a0c06286c48033001c33f80010226004200bc0090002024c00c8017047d0066004800f049200043f789cf19ee09c423b856d04fa04b200bc011044a0002007c0090022000400380150206005c11f920b001e06bc10440178012000400a825d08ee001c2b981110e124304120400f800e00440808022801300440008477001e002400b80150fda27446398019077e001c081820901fe064c14680cf13b621dc4ec8cad133e312c25691cd156a2c8c5908ed103da0f64016871b0071006640b803f1029005e00a8011000200240078477000e040c3f789d113ae27644ed8c4b18e62f2c6568877095a005c10480cf01fe47340938ab516423e9495781ed005a148c10b8026802f0054000800f0022001c09e80f7109e04e42b286e50fae436426a913e8013003c008800108ee001c00a81030cfe024c3f689d1139e27644ed8c4b171632b443b80090412033c07f812707f63e94291811300b6473455a8b2307ee07b4016813b257e095420340098002024c00a87ed13b621dc4ec8cad13ae2f2c4e88c73000e19fc007847700220efc09e921b102e205427f874914262ad459186170e6607240c78009015a027c35b8b0928ee11a40168599207202ba007c007002200f40088001004200543f689d118e6011423b800702060124104801701f602b4860800f081a102c7d292d5138a006c00e8019093a0a740c9807908e6156c10d866517ca20c200dc0fb0112023c00d8130801f008402380110002011400380150fda27446398049002e4304026847713ae07b44ec8cad095a02b4081820901f6273c67b89bd133e32841da83b7051a07fc0ac800f0ae6131c5d884c50a0e18946e581c3048e0b84027919f00f211cc10d87170a89013e78b8088801f2cc4597800f1305013600a8abd157e2adc91a8ab280930efc40a871703a5011e0088001000e004c00b813d0ea604e43eb81d2802f00440038001002a0e4c00b8477020608240a180fb0166011c0fc81350185011e23b8103076a0edc15680c3012a006a022c0110002001c081920b007b07940d7859a8043000400380150022040c0498033041203ec03681ad227201e406882a1002e0b7c13f8020806704f407b806c800300040d8402783c614c451c4001804e00043f589d7179626f44e8899f18e600441ca8a33283e2d545ad83831a5620545ce86ff19a2366c0ca82eb0a0a04ca013c0070022040c01987eb13a231cc6258007002a0044081803d008a009c5944045800209ec00380150022026c2e08023015a4304080874b1fde06dc28d8140807b19fc081811b02020a846918f12806705ac65a4009959a005455a87eb139e2e2c4eb8bcb253a313477286cb0cee099c0848b88800300243f589db10ee276465689d7179627444cf8c73000e00540008a33158a2d5433a8df9255e400401680330eee30e4772852d0916183437b4033842e091c2988d2b13c6186424c402d802a004408181d7080a02e421183bf019e0822000c9d118e6312c00a801102060004013d21b077e125410440099652009c00487eb139e33dc5c589d71796001c00a801100262cdc5198ac515ba2d549d5824d073e3d6403d81e6804f001c00a80111652004c1c98017004717040cc83d0802f) (ReplayFast.packedGroup 5 0x7406240158002002400380130eea1dcc39887330a96002c24b84050c92085c0e1887b1bf2012c4f388d71bad003e0038001000a19fc00584970db2027c0e087170892004423b861100fe204a005c003000200240098007000a002c29f800d0a9643040de84f508ba004423b8015001e13ca00ac001000600440058005001a152c86081bd01d1003600380030002004c29f80cb2ba5002e00380030002001400585910206003422781ad01f603dc0d4400da1820012005c0010006002c002867f015a06f422e800d09ea004400a84f30032032408180330412047c07d81ad00da44e403c827f044e022200cc0090026001c233900a802b1704066400d8db211c40e0400b8002001c00180050cfe1c5c0058591002a00dc019844f072606b41a980ee801700040048013000e1cc43998717000a19fc05681bd013e06dc35b845d09ea06ac224801108ee482c27985730222122423388f5211a246c4b1879d0f2e154c6878bcb0c8e452c25886cb04aa00d2002c0090002001c0098377000a1cac336847700320e5400684970c2218fc697881306760ce4228845913ce27a44f082b9001626544de89a305ca2444473894509c60e2400e84e50eda475c106401d800e18442b68115269d003600180010012004c003800508ee007429f802109e602d422e800d09ea003e1578592801b004c000800700120ddc395801d0a7e1db4208854b00421754251800508ee13cc2b9866d033200c400682b5001e32c4639892313ba00ec468400f8006000400980070012006408083770e56007429f876d042219b44c989b909c600ac87b830d21960b7c00789e880430004001801d000a00643f1808101da170431b92f32325007600980010032040c1bb866d003a13cc010854b06320934011820b0286040407b800d016a13d44b2845c8047001c009872b0d2e330413540218002004c0038009000a11dc00e84f30ae60ddc336872b04be02d422e8111004213d4244846720ea458c48d89e70a060dcc95f803b130a23444ee40218002006400285d5016a040c0cc800d00620a84080821518fe0eec1da89c520763e9441690ce803b000400280430033000400380130012001423b83770e56032408291b5078e0ff49be846513ce27a44f0937f131226544de890b1806138c1cd81e904d1005e0e18177064a14942fd40158002000c00384710baa032c0dc81990019004e00180010a5d000e000801108ee024c29f80d7002e13cc2b980190026007422e80150042032409c80030fae17a486c813c8043001c0048001092e18442b98675078e20546ac89e713d227844f680dd01a625544b0889d1346)) (q (ReplayFast.packedGroup 4 0x3b349ea805c801f000400380c9020a0f1c1fe936f190d00360018001000e004c004800b092e001434584a3001e032c29f800d0cea152c0e7845d002211dc2b686110c7e204c19d833913ce27a44f68955134621dc0798cd109c2137414184170c92163c95f847d0521003e00180010026001c00484a30016125c002867f001e152c2c8824d002211dc089861109e6005440989e713d2240c4ca89bd1d2e30a42a2852b002e08ac189863f04021b2200bc4051a4d005600180010012001c00980050cfe1644008811309e6040c005804108ee152c18c84970e2e1ccc3988015003206cc00e8017065625444698917239a30f46eb401d8002004c002867f0016125c3b587730eea1c3426d8217003a191c43b89708033004c00080070a960c6400584971bf200bc8a540158006000400380130012152c2c88011000a19fc08987310e6613cc081800b008211dc24b8015002e0cac4f088d30119005e0098009049a0c642018017120626545d786cb030a2e2200bc001000e002400984030016125c308896d1376279c3d28df9002d005600180070002004c0048717000a19fc2c88011022613cc081800b0082152c126876b0ee61dd438684db002a00644818995074a0e043e8833901821b2200cc001000e0024009801108ee002c24b896d003e) (q (ReplayFast.packedGroup 3 0x2c24b801108ee15b4308881313ce25540078103001202a40a686d702b500260038013001200040088477001e000c00584970c22204c4f380050cfe003427a845d08ce044c279400f802600040038009001a13d4001800b092e184440989e9137a151408589e1121615b40648105001e15049be801b03ea19dc07040038006004c0038001001a002c24b80050e2e032c33f80150a9600442278319049a11dc35986b10c22082c224826b11aa312c85340158006001c0008009000a032c33f8717001a13d40058497015a1adc2249477002211dc30887130e1a0a343b5800f022613cc24490a7082625443128c0719ee) (ReplayFast.packedGroup 2 0x1c00080130016125c00684f500060024008800508ee152c308881313ce27a44aa88d7137a375c74b84a9214d002600080070026000c00684f50016125c29f80110eda11dc2b68611102643944f38955132a25a470740058002001c00280ad0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466245 : (runProg 6 (evenMask 217) (s2466245,get4 s2466245 0) p2466245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h51 h52 h58 h59 h61 h63 h64 h91 h105 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466245 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3097,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z832 65),Z3904,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z295 7),Z3357,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3987,Z998,Z998⟩,Z1748,(R u121 Z2522 121)⟩,⟨⟨Z471,Z3574,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),Z2729⟩,⟨⟨(R Z632 u69 69),Z3757,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2122,Z2836⟩⟩,⟨⟨⟨Z35,(R (R Z3206 u122 122) u125 125),Z35,Z35⟩,⟨Z868,Z3926,Z868,Z868⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2355 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4009,Z1039,Z1039⟩,(R Z1798 u115 115),Z2570⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,(R Z1952 u110 110),Z2758⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),Z2181,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3944,Z896,Z896⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4029,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,(R u51 Z2613 51)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,⟨(R u121 Z1249 121),Z4138,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1997 71),Z2781⟩,⟨⟨(R u71 Z717 71),Z3833,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),(R u112 Z2250 112),Z2904⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3969,Z952,Z952⟩,Z1720,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1869,Z2693⟩,⟨⟨Z590,Z3719,Z590,Z590⟩,⟨Z1300,(R Z4167 u63 63),Z1300,Z1300⟩,(R u112 Z2045 112),Z2801⟩,⟨⟨(R u112 Z778 112),Z3873,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1506,(R u112 Z2266 112),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3101 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3908,Z840,Z840⟩,(R u27 Z1546 27),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3993,Z1002,Z1002⟩,(R u51 Z1754 51),(R Z2537 u115 115)⟩,⟨⟨(R u27 Z477 27),Z3579,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1156 71),Z4102,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2742⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R (R Z2138 u44 44) u58 58),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3242,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3932,Z873,Z873⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2406 u48 48) u63 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3427,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,(R Z4013 u63 63),Z1048,Z1048⟩,Z1812,Z2579⟩,⟨⟨Z527,Z3635,Z527,Z527⟩,⟨(R Z1214 u96 96),(R Z4122 u63 63),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1967 7),Z2762⟩,⟨⟨(R u7 Z688 7),Z3817,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R (R Z2193 u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨Z162,(R u112 Z3293 112),Z162,Z162⟩,⟨(R u27 Z903 27),Z3948,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1693,Z2425⟩,⟨⟨(R u65 Z408 65),Z3473,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1079,Z4034,Z1079,Z1079⟩,Z1841,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z569,Z3690,Z569,Z569⟩,⟨(R u121 Z1261 121),Z4150,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2003 71),Z2785⟩,⟨⟨(R u71 Z726 71),Z3840,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R u112 Z2254 112),Z2909⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3326,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u28 28),Z3973,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1725,(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨Z448,Z3531,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R Z2697 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),Z2060,Z2805⟩,⟨⟨(R u1 Z798 1),Z3877,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2273,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3178,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3916,Z850,Z850⟩,(R (R Z1582 u91 91) u96 96),Z2335⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3997,Z1019,Z1019⟩,Z1768,Z2551⟩,⟨⟨(R u27 Z484 27),Z3596,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1172 32),Z4108,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2143 u44 44) u58 58),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3246,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3936,Z880,Z880⟩,(R u1 Z1649 1),(R u112 Z2411 112)⟩,⟨⟨(R u1 Z370 1),Z3437,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4018,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z538,Z3644,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4128,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1974 7),Z2767⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2202,Z2890⟩⟩,⟨⟨⟨Z188,Z3301,Z188,Z188⟩,⟨(R u51 Z911 51),Z3956,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1701,(R u112 Z2467 112)⟩,⟨⟨Z424,Z3495,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,Z2685⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,⟨Z1275,Z4159,Z1275,Z1275⟩,Z2014,Z2790⟩,⟨⟨(R u71 Z732 71),Z3859,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2258,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3333,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z3977 u63 63),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1733,(R u57 Z2496 57)⟩,⟨⟨Z454,Z3548,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2704⟩,⟨⟨Z613,Z3741,Z613,Z613⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2810⟩,⟨⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2281,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3920,Z858,Z858⟩,(R u32 Z1589 32),Z2346⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4005,Z1032,Z1032⟩,Z1783,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u27 Z493 27),Z3615,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1181 32),(R Z4112 u63 63),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1941 70),Z2754⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1449,(R (R Z2167 u105 105) u122 122),Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3940,Z889,Z889⟩,Z1661,(R u112 Z2415 112)⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4023,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3653,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4133,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1988 71),Z2776⟩,⟨⟨(R u7 Z704 7),Z3827,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2219 u105 105),Z2897⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3312 u96 96),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3960,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1710,(R u112 Z2471 112)⟩,⟨⟨Z431,Z3512,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4045,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,Z2689⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,⟨(R (R Z1293 u28 28) u58 58),Z4163,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R Z2035 u48 48),Z2794⟩,⟨⟨(R u32 Z751 32),Z3863,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),(R u112 Z2262 112),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3981,Z988,Z988⟩,Z1743,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z463,Z3568,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨Z622,Z3752,Z622,Z622⟩,(R u27 Z1339 27),(R u57 Z2081 57),(R u51 Z2819 51)⟩,⟨⟨(R u65 Z824 65),Z3900,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u96 96),Z2294,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3098,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z834 65),Z3905,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2317⟩,⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3988,Z999,Z999⟩,(R u51 Z1749 51),(R u121 Z2523 121)⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2732⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,(R (R u27 Z1348 27) u59 59),Z2124,Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3929,Z870,Z870⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4010,Z1041,Z1041⟩,Z1799,Z2571⟩,⟨⟨(R Z521 u91 91),Z3627,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1202,Z4119,Z1202,Z1202⟩,Z1958,Z2759⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1455,Z2185,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3945,Z898,Z898⟩,(R u65 Z1682 65),Z2421⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4030,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1838,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z564,Z3665,Z564,Z564⟩,⟨(R u121 Z1251 121),(R Z4139 u63 63),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1999 71),Z2782⟩,⟨⟨(R u71 Z720 71),Z3835,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),Z2251,Z2906⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3321,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z3970,Z954,Z954⟩,Z1721,(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨Z442,Z3521,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),(R Z2694 u115 115)⟩,⟨⟨Z596,Z3721,Z596,Z596⟩,Z1301,(R u112 Z2048 112),Z2802⟩,⟨⟨(R Z786 u96 96),Z3874,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1512,(R u112 Z2267 112),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3102 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3911,Z845,Z845⟩,Z1575,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3994,Z1003,Z1003⟩,(R u51 Z1758 51),Z2541⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,⟨Z1158,Z4103,Z1158,Z1158⟩,(R u6 Z1920 6),Z2745⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R (R Z2140 u44 44) u58 58),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3243,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3933,Z875,Z875⟩,Z1640,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3432,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),(R Z4014 u63 63),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2580⟩,⟨⟨Z528,Z3639,Z528,Z528⟩,⟨(R Z1215 u96 96),Z4123,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1968 7),Z2764⟩,⟨⟨(R u7 Z691 7),Z3818,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R (R Z2194 u44 44) u59 59),Z2887⟩⟩,⟨⟨⟨Z163,Z3295,Z163,Z163⟩,⟨(R u51 Z905 51),Z3951,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1695,Z2427⟩,⟨⟨(R u65 Z411 65),Z3488,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4036,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1842,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z570,Z3691,Z570,Z570⟩,⟨(R Z1263 u91 91),Z4151,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z2004 71),Z2786⟩,⟨⟨(R u71 Z727 71),Z3841,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,(R u112 Z2255 112),Z2910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3974,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1727,Z2488⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,(R Z2698 u115 115)⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,(R Z1318 u122 122),(R u57 Z2067 57),Z2806⟩,⟨⟨(R u1 Z800 1),Z3878,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,Z2276,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z3917,Z852,Z852⟩,(R (R Z1583 u91 91) u96 96),Z2336⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3998,Z1022,Z1022⟩,Z1773,Z2560⟩,⟨⟨(R u27 Z486 27),Z3602,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u32 Z1174 32),Z4109,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1426 u91 91) u96 96),Z2158,(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z88,Z3247,Z88,Z88⟩,⟨Z882,(R Z3937 u63 63),Z882,Z882⟩,(R u1 Z1650 1),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z373 1),Z3439,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1824 u44 44) u52 52),(R Z2589 u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3645,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1225 57),Z4129,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1976 7),Z2768⟩,⟨⟨(R u7 Z700 7),Z3824,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2214,Z2891⟩⟩,⟨⟨⟨Z189,(R u112 Z3302 112),Z189,Z189⟩,⟨(R u51 (R u27 Z913 27) 51),Z3957,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1704,(R u112 Z2468 112)⟩,⟨⟨Z425,Z3508,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,Z2686⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,⟨Z1277,Z4160,Z1277,Z1277⟩,Z2017,Z2791⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,(R u32 Z1492 32),Z2259,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,(R Z3978 u63 63),Z981,Z981⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨Z457,Z3563,Z457,Z457⟩,⟨(R u7 Z1129 7),(R Z4062 u63 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2706⟩,⟨⟨Z616,Z3746,Z616,Z616⟩,(R u27 Z1333 27),(R u57 Z2076 57),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2283,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3921,Z860,Z860⟩,(R u32 Z1590 32),Z2348⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3403,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4006,Z1034,Z1034⟩,(R Z1795 u115 115),(R Z2566 u58 58)⟩,⟨⟨Z496,Z3616,Z496,Z496⟩,⟨Z1186,Z4113,Z1186,Z1186⟩,(R u70 Z1944 70),Z2755⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3941,Z892,Z892⟩,(R u65 Z1670 65),(R u112 Z2416 112)⟩,⟨⟨(R u1 Z382 1),Z3446,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z4025,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1829,(R u51 Z2606 51)⟩,⟨⟨Z554,Z3654,Z554,Z554⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4135,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1991 71),Z2777⟩,⟨⟨(R u7 Z706 7),Z3828,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R Z2220 u105 105),Z2899⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3962,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1715,(R u112 Z2480 112)⟩,⟨⟨Z433,Z3514,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,Z2690⟩,⟨⟨Z583,Z3715,Z583,Z583⟩,⟨(R Z1294 u58 58),(R Z4164 u63 63),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u112 Z2039 112),Z2796⟩,⟨⟨(R Z761 u48 48),Z3864,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1497 32),Z2263,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z3982,Z992,Z992⟩,Z1744,(R u57 Z2505 57)⟩,⟨⟨Z466,Z3569,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z625,Z3753,Z625,Z625⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2083 57),(R Z2830 u63 63)⟩,⟨⟨(R u65 Z826 65),Z3901,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R Z2297 u61 61),Z3088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3099 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3906,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1540 27) 32),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3991,Z1000,Z1000⟩,Z1751,(R u121 Z2531 121)⟩,⟨⟨Z473,Z3577,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),Z2736⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2126,Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z871,Z3930,Z871,Z871⟩,(R (R u32 Z1611 32) u64 64),Z2393⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4011,Z1043,Z1043⟩,Z1800,Z2573⟩,⟨⟨(R Z525 u91 91),Z3629,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1210 u96 96),Z4120,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1962 7),Z2760⟩,⟨⟨(R Z682 u110 110),Z3810,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1457,Z2188,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,Z3291,Z141,Z141⟩,⟨(R u27 Z900 27),Z3946,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨(R u65 Z402 65),Z3471,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),(R Z4031 u63 63),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1839,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z565,Z3670,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4148,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2000 71),Z2783⟩,⟨⟨(R u71 Z721 71),Z3837,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),Z2252,Z2907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3323,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3971,Z957,Z957⟩,Z1722,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨Z443,Z3522,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),(R Z2695 u115 115)⟩,⟨⟨Z599,Z3722,Z599,Z599⟩,Z1307,(R u112 Z2051 112),Z2803⟩,⟨⟨Z792,Z3875,Z792,Z792⟩,Z1513,(R u112 Z2268 112),(R (R Z3050 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3104 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3912,Z847,Z847⟩,Z1576,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3995,Z1004,Z1004⟩,(R u51 Z1760 51),Z2547⟩,⟨⟨(R u27 Z480 27),Z3591,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,Z4104,Z1163,Z1163⟩,(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3782,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2141 u44 44) u58 58),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3244,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3934,Z876,Z876⟩,(R u1 Z1644 1),(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3433,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4015,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),Z2583⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨Z1216,Z4125,Z1216,Z1216⟩,(R u7 Z1971 7),Z2765⟩,⟨⟨(R u7 Z694 7),Z3820,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R (R Z2195 u44 44) u59 59),Z2888⟩⟩,⟨⟨⟨Z164,(R u112 Z3296 112),Z164,Z164⟩,⟨(R u51 (R u27 Z907 27) 51),Z3952,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1696,Z2434⟩,⟨⟨(R Z417 u105 105),Z3489,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1844,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,⟨Z1269,(R Z4152 u63 63),Z1269,Z1269⟩,Z2005,Z2787⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R u112 Z2256 112),Z2911⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3328,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3975,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1730,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z451,Z3546,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2700⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,(R Z1319 u122 122),(R u57 Z2070 57),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z802 1),Z3879,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2278,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3918,Z854,Z854⟩,(R Z1584 u96 96),Z2337⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4001,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1774,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z487,Z3613,Z487,Z487⟩,⟨Z1176,Z4110,Z1176,Z1176⟩,(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3255,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,(R Z3938 u63 63),Z884,Z884⟩,(R u1 Z1655 1),(R u112 Z2413 112)⟩,⟨⟨(R u1 Z376 1),Z3441,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,(R (R Z1825 u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3649,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4130,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1977 7),Z2770⟩,⟨⟨(R u7 Z701 7),Z3825,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R Z2217 u105 105),Z2892⟩⟩,⟨⟨⟨Z190,(R u112 Z3304 112),Z190,Z190⟩,⟨(R u51 (R u27 Z916 27) 51),Z3958,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1705,(R u112 Z2469 112)⟩,⟨⟨Z427,Z3509,Z427,Z427⟩,⟨(R u70 Z1097 70),Z4043,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,Z2687⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4161 u63 63),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2023,Z2792⟩,⟨⟨(R u32 Z742 32),Z3861,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1493 32),(R u112 Z2260 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3979,Z984,Z984⟩,Z1741,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z459,Z3564,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4078,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2707⟩,⟨⟨Z618,Z3749,Z618,Z618⟩,(R u27 Z1334 27),(R u57 Z2078 57),(R u51 Z2813 51)⟩,⟨⟨(R u1 Z811 1),Z3898,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),Z2285,Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3922,Z863,Z863⟩,(R u32 Z1595 32),(R Z2351 u48 48)⟩,⟨⟨Z315,Z3408,Z315,Z315⟩,⟨Z1035,Z4007,Z1035,Z1035⟩,(R Z1796 u115 115),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z504,Z3617,Z504,Z504⟩,⟨Z1190,Z4114,Z1190,Z1190⟩,(R u70 Z1947 70),Z2756⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R (R Z2169 u110 110) u122 122),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3259 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3942,Z894,Z894⟩,(R u65 Z1673 65),(R u112 Z2418 112)⟩,⟨⟨(R u1 Z385 1),Z3458,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4027,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1831,(R u51 Z2607 51)⟩,⟨⟨Z556,Z3656,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4136,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1993 71),Z2778⟩,⟨⟨Z709,Z3829,Z709,Z709⟩,(R Z1480 u125 125),Z2221,Z2902⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3318,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3965,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1716,(R u112 Z2481 112)⟩,⟨⟨Z434,Z3515,Z434,Z434⟩,⟨(R u70 Z1103 70),(R Z4047 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,Z2691⟩,⟨⟨Z584,Z3716,Z584,Z584⟩,⟨(R (R Z1295 u28 28) u58 58),Z4165,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2040,Z2797⟩,⟨⟨(R u112 Z769 112),Z3866,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1499,Z2264,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z3983,Z994,Z994⟩,Z1745,(R u57 Z2506 57)⟩,⟨⟨Z468,Z3570,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3754,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2086,Z2834⟩,⟨⟨(R u65 Z828 65),Z3902,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2299 u61 61),Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3100 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3907,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1545 27),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3992,Z1001,Z1001⟩,(R u51 Z1752 51),(R u121 Z2532 121)⟩,⟨⟨Z474,Z3578,Z474,Z474⟩,⟨(R u71 Z1155 71),(R Z4089 u63 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),Z2738⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2135,Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3210 u110 110) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3931,Z872,Z872⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4012,Z1045,Z1045⟩,Z1803,Z2577⟩,⟨⟨(R Z526 u91 91),Z3633,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1213 u96 96),Z4121,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1965 7),Z2761⟩,⟨⟨Z686,Z3816,Z686,Z686⟩,Z1459,(R (R Z2191 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z161,Z3292,Z161,Z161⟩,⟨(R u51 Z902 51),Z3947,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1687 u105 105),Z2424⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4032,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1840,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z566,Z3689,Z566,Z566⟩,⟨(R u121 Z1260 121),Z4149,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2002 71),Z2784⟩,⟨⟨(R u71 Z723 71),Z3839,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),Z2253,Z2908⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3325,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z3972,Z963,Z963⟩,Z1724,(R u112 Z2486 112)⟩,⟨⟨Z446,Z3524,Z446,Z446⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),(R Z2696 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3724,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u112 Z2054 112),Z2804⟩,⟨⟨(R u1 Z795 1),Z3876,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2269,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3915,Z849,Z849⟩,(R (R Z1581 u91 91) u96 96),Z2334⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3996,Z1013,Z1013⟩,(R u51 Z1763 51),Z2548⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,⟨(R u32 Z1168 32),Z4106,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1423 u91 91) u96 96),(R Z2142 u58 58),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3245,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3935,Z878,Z878⟩,(R u1 Z1647 1),(R u112 Z2410 112)⟩,⟨⟨Z368,Z3434,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4016,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1822 u52 52),Z2586⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4127,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1973 7),Z2766⟩,⟨⟨(R u7 Z695 7),Z3821,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R Z2196 u59 59),Z2889⟩⟩,⟨⟨⟨Z187,(R u112 Z3298 112),Z187,Z187⟩,⟨(R u27 Z909 27),Z3955,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1698,(R u112 Z2466 112)⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1846,Z2684⟩,⟨⟨Z575,Z3703,Z575,Z575⟩,⟨Z1274,Z4158,Z1274,Z1274⟩,Z2011,Z2788⟩,⟨⟨(R u71 Z730 71),Z3858,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2257,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3331,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3976,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨Z453,Z3547,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,Z2703⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,(R Z1320 u122 122),(R u57 Z2072 57),Z2809⟩,⟨⟨(R u1 Z804 1),Z3881,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2280,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3919,Z856,Z856⟩,(R (R Z1585 u91 91) u96 96),Z2339⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4002,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1777,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u27 Z490 27),Z3614,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u32 Z1178 32),Z4111,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨Z656,Z3789,Z656,Z656⟩,Z1434,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3256,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3939,Z886,Z886⟩,(R u1 Z1656 1),(R u112 Z2414 112)⟩,⟨⟨(R u1 Z377 1),Z3443,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4022,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,(R Z2592 u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3652,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4131 u63 63),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1978 7),Z2771⟩,⟨⟨(R u7 Z703 7),Z3826,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R Z2218 u105 105),Z2896⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u112 Z3307 112),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3959,Z925,Z925⟩,Z1707,(R u112 Z2470 112)⟩,⟨⟨Z428,Z3510,Z428,Z428⟩,⟨(R u70 Z1099 70),Z4044,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,Z2688⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,⟨(R (R Z1292 u28 28) u58 58),Z4162,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R Z2033 u48 48),Z2793⟩,⟨⟨(R u32 Z745 32),Z3862,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),(R u112 Z2261 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3980,Z986,Z986⟩,Z1742,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z460,Z3566,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,(R Z2721 u61 61)⟩,⟨⟨Z619,Z3750,Z619,Z619⟩,(R u27 Z1336 27),(R u57 Z2080 57),(R u51 Z2818 51)⟩,⟨⟨(R u65 Z821 65),Z3899,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1531 u96 96),Z2287,Z3086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3925,Z866,Z866⟩,(R u32 (R Z1608 u28 28) 32),(R Z2353 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3410,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4008,Z1037,Z1037⟩,(R Z1797 u115 115),Z2568⟩,⟨⟨Z507,Z3619,Z507,Z507⟩,⟨Z1193,Z4116,Z1193,Z1193⟩,(R u70 Z1950 70),Z2757⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),Z2170,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3260 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3943,Z895,Z895⟩,(R u65 Z1676 65),Z2419⟩,⟨⟨Z391,Z3467,Z391,Z391⟩,⟨(R u6 Z1071 6),Z4028,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1833,(R u51 Z2610 51)⟩,⟨⟨Z559,Z3658,Z559,Z559⟩,⟨(R u57 Z1235 57),Z4137,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1994 71),Z2780⟩,⟨⟨(R u71 Z714 71),Z3830,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R Z2222 u105 105),Z2903⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3319,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z3966,Z951,Z951⟩,Z1718,(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨Z437,Z3517,Z437,Z437⟩,⟨Z1105,Z4049,Z1105,Z1105⟩,Z1866,Z2692⟩,⟨⟨Z586,Z3718,Z586,Z586⟩,⟨Z1296,(R Z4166 u63 63),Z1296,Z1296⟩,(R u112 Z2042 112),Z2800⟩,⟨⟨(R u112 Z772 112),Z3868,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1500,Z2265,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z3984,Z995,Z995⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨Z469,Z3572,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,Z2727⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2117,Z2835⟩,⟨⟨(R u65 Z830 65),Z3903,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),(R Z2301 u61 61),Z3096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466245 ok2466245)
