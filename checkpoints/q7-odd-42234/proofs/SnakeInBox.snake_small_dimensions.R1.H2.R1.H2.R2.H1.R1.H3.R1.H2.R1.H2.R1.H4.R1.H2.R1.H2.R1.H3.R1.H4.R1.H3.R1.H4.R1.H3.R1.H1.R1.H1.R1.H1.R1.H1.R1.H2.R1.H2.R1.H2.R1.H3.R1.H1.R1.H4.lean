import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2448725 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 1333091880732508168) (lf 8412670172895966150788) (lf 132507192090831)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 4228243499) (lf 1728595) (lf 1153058410315186392)) (node (node (lf 18143619768329) (lf 11274879016) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571364) (lf 827491) (lf 3260687)) (node (lf 88521290481808) (lf 139100905971885) (lf 13355938164155175485482) (lf 3490115))) (node (node (node (lf 172037) (lf 3539321) (lf 172037) (lf 172037)) (lf 8560118009301034123400) (lf 181424519471170) (lf 1657386792662171696)) (node (node (lf 82814444134824463330082835) (lf 16107044871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 186922681532436) (lf 140754468831420)) (node (node (lf 7969822186296669536392) (lf 136351522422836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716906541208) (lf 59930162520101) (lf 3277083)) (node (lf 15235080355) (lf 139650796044446) (lf 62129722712165) (lf 3342673))) (node (node (node (lf 1122313) (lf 1187973) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 5167996997) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 589841) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 5570617367) (lf 141304291885304)) (node (node (lf 837756402579759250) (lf 16107044936) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 130307497435301) (lf 3260715)) (node (lf 125905424130211) (lf 6644342851) (lf 110016382146554406048989228) (lf 3440993))) (node (node (node (lf 1417373) (lf 15301910628) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 14027448523) (lf 2039929)) (node (node (lf 117110136348821) (lf 2080785) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 120410617757850) (lf 3514795)) (node (node (lf 14832345237) (lf 2080986) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 132506789388457) (lf 3506487)) (node (lf 3154452519) (lf 46734412128323) (lf 139104396091565) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 128105521160359) (lf 4899528771) (lf 140203773485263)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 680003) (lf 1153058409375531192)) (node (node (lf 1261025489527685128) (lf 128654135607336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846777897163456660) (lf 876643) (lf 3178773)) (node (lf 2885984291) (lf 1135011022429913244) (lf 130307900334283) (lf 3342661))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 129206509478091) (lf 141303419363565)) (node (node (lf 14161191059) (lf 16912449543) (lf 14161191059) (lf 14161191059)) (lf 7583703081) (lf 117112149942421) (lf 141304358953151)) (node (node (lf 32437539397651) (lf 116560715481146) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 1603340847750594596) (lf 3227941)) (node (lf 1351717) (lf 4228358177) (lf 68726792478821) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 11275378728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417261) (lf 7315497029) (lf 811059)) (node (node (lf 83417800140907063963435012) (lf 1785873) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 417811) (lf 16644776148) (lf 3162371)) (node (node (lf 1946378261) (lf 14631469140) (lf 1946378261) (lf 1946378261)) (lf 855787295844221098) (lf 1062975421309026468) (lf 3211569)) (node (lf 99517413531813) (lf 13356277955) (lf 139104396091627) (lf 3539297))) (node (node (node (lf 148437156888582) (lf 16107217008) (lf 148437156888582) (lf 148437156888582)) (lf 12685025453) (lf 16040714439) (lf 3080313)) (node (node (lf 7822230220957683957892) (lf 102264782405656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387137825643986964) (lf 139103053766861) (lf 3211529)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 1117024664621449384) (lf 3440955)) (node (lf 385063) (lf 55530505183301) (lf 9298240007368016167084) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 13826056326) (lf 1080995317913600174)) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 14295916691) (lf 25502392380)) (node (node (lf 119307280490633) (lf 17047027752) (lf 119307280490633) (lf 119307280490633)) (lf 170428463464486) (lf 7181459491) (lf 3375385)) (node (lf 6644097059) (lf 516155) (lf 131407411765419) (lf 3457353))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 120410416439491) (lf 141303419347177)) (node (node (lf 12013756563) (lf 10200743953) (lf 12013756563) (lf 12013756563)) (lf 132503030833321) (lf 121510330671253) (lf 1153061708850118846)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 130307766132963) (lf 3408169)) (node (lf 29140078370853) (lf 175926021685296) (lf 68726792478765) (lf 3408215))) (node (node (node (lf 630829) (lf 12483338298) (lf 630829) (lf 630829)) (lf 3288703013) (lf 15906480331) (lf 2023635)) (node (node (lf 99516071190675) (lf 15704342545) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 121510733439179) (lf 3227907)) (node (node (lf 10805813403) (lf 136353669906516) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 7449665575) (lf 3424565)) (node (lf 6641602578041397330052) (lf 14161600707) (lf 130307900350669) (lf 3457381))) (node (node (node (lf 1302663) (lf 16912523388) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 62127843418185) (lf 141303956299961)) (node (node (lf 204823) (lf 125354526933016) (lf 204823) (lf 204823)) (lf 101716973740197) (lf 1135028616763703500) (lf 3195149)) (node (node (lf 12819095703) (lf 138554169589866) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 1925227) (lf 3375425)) (node (lf 95668720124038) (lf 97926681079912863791333380) (lf 9298240007367613317292) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 1477220814650114056) (lf 62129856946257)) (node (node (lf 5570207763) (lf 15301640199) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 1744981) (lf 141304224653501)) (node (node (lf 119309428072601) (lf 14631206964) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 15772442819) (lf 3522841)) (node (lf 12013838499) (lf 140200551866543) (lf 1071986469458493610) (lf 3195211))) (node (node (node (lf 1122439) (lf 1089543) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 981897982156300482) (lf 132506789224625)) (node (node (lf 29138736029715) (lf 12080021521) (lf 29138736029715) (lf 29138736029715)) (lf 1080961228892078224) (lf 990909030104334484) (lf 141304359002361)) (node (node (lf 102815008776339) (lf 14227767368) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 125909316706469) (lf 3522857)) (node (lf 88253503491431971867082756) (lf 1597507) (lf 68727060930637) (lf 3539287))) (node (node (node (lf 1679505) (lf 14228168788) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 14832738501) (lf 1728691)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 837768498751226002) (lf 120960977617098) (lf 3350935)) (node (node (lf 10805813397) (lf 15705260138) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 196819158614054) (lf 3359031)) (node (lf 8412526040113757855876) (lf 8338874188302428700867) (lf 139104396091621) (lf 3408231))) (node (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 132505178595533) (lf 141303956185305)) (node (node (lf 86871620378758) (lf 138548666662936) (lf 86871620378758) (lf 86871620378758)) (lf 99517816152213) (lf 1135028616360984732) (lf 3326221)) (node (node (lf 2214830105) (lf 17047617648) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 13355938164705535475786) (lf 3506497)) (node (lf 26940786663433) (lf 125908377247941) (lf 7584210991) (lf 3375473))))) (node (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (lf 1333091880732491784) (lf 1026937276964839556) (lf 132507192090799)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 4228243495) (lf 696403) (lf 1153058410315186360)) (node (node (lf 18143619751945) (lf 116559507521576) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163571348) (lf 7181475939) (lf 3293455)) (node (lf 88521156264080) (lf 139100905971869) (lf 131407546245347) (lf 3178821))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (lf 8560118009301034107016) (lf 181426532745291) (lf 1657386792661942320)) (node (node (lf 10134659219) (lf 16107233392) (lf 10134659219) (lf 10134659219)) (lf 7583703087) (lf 119311307530437) (lf 140754468700348)) (node (node (lf 7969822190145161576584) (lf 138550545711156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858458792) (lf 55531981545509) (lf 3359011)) (node (lf 12013887651) (lf 1144019321196232862) (lf 68727060930667) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 10200743941) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 7315497035) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 1187912) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 581655) (lf 141304291885296)) (node (node (lf 981871590655615122) (lf 16643981384) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 1062977070778040516) (lf 3309867)) (node (lf 99517413499043) (lf 5033746499) (lf 110016824881924623630434348) (lf 3473761))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 14027448519) (lf 3080313)) (node (node (lf 6641530511650192507012) (lf 2080913) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 121510733455565) (lf 3547567)) (node (node (lf 14832607389) (lf 128658162139236) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 136904835899561) (lf 3522871)) (node (lf 3154452519) (lf 55530505150531) (lf 139104127590605) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 128104447402121) (lf 598087) (lf 140203773485231)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 679955) (lf 2072701)) (node (node (lf 1261025489527668744) (lf 131952670539816) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228276247) (lf 811075) (lf 3195157)) (node (lf 6644080675) (lf 1135011022429847708) (lf 130307900137643) (lf 3375433))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 120410282221763) (lf 132507192107185)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 121510599237829) (lf 141304358887615)) (node (node (lf 155033018785810) (lf 14631256122) (lf 155033018785810) (lf 155033018785810)) (lf 94902964506261946789871642) (lf 1603336999258325028) (lf 3309861)) (node (lf 29139809902627) (lf 4228259873) (lf 59930565189709) (lf 3490133))) (node (node (node (lf 684626317392527492) (lf 12080021509) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288703019) (lf 14027432139) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 1786001) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 14564360344) (lf 3187075)) (node (node (lf 2214830101) (lf 125358553464916) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 1062977070777794724) (lf 3309873)) (node (lf 125905692598437) (lf 13624713411) (lf 132507057873101) (lf 3375461))) (node (node (node (lf 1302673) (lf 16643981317) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 1071971074416656582) (lf 3080313)) (node (node (lf 7822230220957885309060) (lf 10201137176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3227913)) (node (node (lf 12819112095) (lf 17047519332) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 131957033566376) (lf 3522875)) (node (lf 96218610196643) (lf 55531042054213) (lf 8855504637150434525356) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 44535120453641) (lf 1144046262788145326)) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 14698569923) (lf 208915598770236)) (node (node (lf 119309428007061) (lf 102266661453876) (lf 119309428007061) (lf 119309428007061)) (lf 170428463464470) (lf 15772459235) (lf 3408153)) (node (lf 87650737709102135901454371) (lf 4228341807) (lf 129207851638955) (lf 3490121))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 129206509461699) (lf 141303419347121)) (node (node (lf 14161240211) (lf 10201735192) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 990910679573217476) (lf 140754603131070)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 128108474425541) (lf 3424553)) (node (lf 55528357437477) (lf 175926021685280) (lf 68727060930661) (lf 3424599))) (node (node (node (lf 9887797121271134814212) (lf 589829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094042157) (lf 14027432133) (lf 2023603)) (node (node (lf 117108257235091) (lf 15704662122) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 121510733439131) (lf 3260675)) (node (node (lf 10537361557) (lf 138552693194836) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 196819964149830) (lf 3473717)) (node (lf 8412490009117514285188) (lf 15235342531) (lf 130307900350637) (lf 3506533))) (node (node (node (lf 1433735) (lf 2080773) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 7583965261) (lf 136905775456473)) (node (node (lf 188435) (lf 128653061865496) (lf 188435) (lf 188435)) (lf 101716973740181) (lf 995415378645057692) (lf 3244301)) (node (node (lf 855771900802187414) (lf 17047568490) (lf 855771900802187414) (lf 855771900802187414)) (lf 68723570810909) (lf 61030211084387) (lf 3408193)) (node (lf 1384489) (lf 117111747289283) (lf 1957999) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 1477224663142154248) (lf 62129856946225)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 186922681647172) (lf 141304224522429)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 15772442787) (lf 3162395)) (node (lf 15235063971) (lf 140200551866527) (lf 1062978719843958954) (lf 3244363))) (node (node (node (lf 1237127) (lf 1106053) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 1053955576194228418) (lf 9445818464107210014928)) (node (node (lf 29139004465171) (lf 12080783412) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 990910679573102740) (lf 141304359002353)) (node (node (lf 120407194820755) (lf 1785928) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 130307766132933) (lf 3162411)) (node (lf 88255274378863047984037892) (lf 4765294659) (lf 68727060930605) (lf 3318163))) (node (node (node (lf 1286277) (lf 1785861) (lf 1286277) (lf 1286277)) (lf 7315365933) (lf 15906480325) (lf 135255098540210)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 120960977617050) (lf 3416479)) (node (node (lf 12684894365) (lf 16107913328) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 196819963920422) (lf 3408183)) (node (lf 1368103) (lf 1613893) (lf 132507057823949) (lf 3424615))) (node (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 114912791199888) (lf 141303956185273)) (node (node (lf 86871553228934) (lf 17046896664) (lf 86871553228934) (lf 86871553228934)) (lf 103916265447589) (lf 663585) (lf 3162383)) (node (node (lf 270365) (lf 138555109113976) (lf 270365) (lf 270365)) (lf 139100906021045) (lf 13355938164705535475754) (lf 3522881)) (node (lf 26940786647049) (lf 954875284410613892) (lf 7449960495) (lf 3408241))))) (node (node (node (node (node (lf 548899) (lf 3539313) (lf 548899) (lf 548899)) (lf 128104447402149) (lf 1630279) (lf 140203907735759)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 7449468967) (lf 5704933443) (lf 1153058410315055288)) (node (node (lf 1261025489527685140) (lf 14631108648) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 828761849185206420) (lf 6778806339) (lf 3326223)) (node (lf 1335331) (lf 851282596235411612) (lf 131407546245323) (lf 3195205))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (lf 1400875) (lf 113813212455107) (lf 1657386792527724592)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 119311307530389) (lf 139104060407996)) (node (node (lf 7969822190145161560200) (lf 17047126068) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136351858458776) (lf 59930162274341) (lf 3178789)) (node (lf 15235113123) (lf 139650795946142) (lf 62129722712141) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 10201636888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053944579064430763) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 46732801155093) (lf 14227767313) (lf 46732801155093) (lf 46732801155093)) (lf 483379) (lf 188021991850006) (lf 141304291852528)) (node (node (lf 1286173) (lf 16912449608) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 1062977070778040484) (lf 3391789)) (node (lf 125905692565667) (lf 5570617411) (lf 110016824868412175078228012) (lf 3490145))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 16040730831) (lf 3080313)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136125476) (lf 139103053766869) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 131956697071716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 136905372803241) (lf 3359035)) (node (lf 335911) (lf 55531042021443) (lf 139104127590573) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 581699) (lf 1144046262788374734)) (node (node (lf 1450129) (lf 589831) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 14698586323) (lf 25502392428)) (node (node (lf 119307280507017) (lf 136350717116456) (lf 119307280507017) (lf 119307280507017)) (lf 3422871575) (lf 811043) (lf 3227925)) (node (lf 2886000675) (lf 1135011022027194524) (lf 131407411962059) (lf 3408201))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 129206375243971) (lf 141303419363561)) (node (node (lf 12013723795) (lf 2080775) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 121510599237781) (lf 140204310388927)) (node (node (lf 155035032059931) (lf 125356808634426) (lf 155035032059931) (lf 155035032059931)) (lf 11584834534455804051498) (lf 13134568224772871192612) (lf 3326245)) (node (lf 55528088969251) (lf 4094042145) (lf 59930565189677) (lf 3539285))) (node (node (node (lf 756683911430455428) (lf 12080685108) (lf 756683911430455428) (lf 756683911430455428)) (lf 3020251173) (lf 13758980293) (lf 203416228479026)) (node (node (lf 83418980840616371454885892) (lf 15301640209) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959840787) (lf 136354006204568) (lf 3195139)) (node (node (lf 4093911069) (lf 128657088397396) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 7449894983) (lf 3375413)) (node (lf 125906229469349) (lf 14161584323) (lf 132507057873069) (lf 3391845))) (node (node (node (lf 1433745) (lf 16644087928) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 1712209) (lf 141303956300009)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 139103053717709) (lf 3293449)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 136355080077480) (lf 3277117)) (node (lf 92370185240710) (lf 55531042086981) (lf 9298240007368015970476) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 1477224663142154308) (lf 1144045712696787118)) (node (node (lf 1812111379) (lf 1785863) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 14698569875) (lf 208915598770236)) (node (node (lf 101715631349897) (lf 12080185396) (lf 101715631349897) (lf 101715631349897)) (lf 170427658059798) (lf 15369789635) (lf 3424537)) (node (lf 11208532131) (lf 516143) (lf 1071986469458690250) (lf 3539273))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 129207314800843) (lf 141303419314385)) (node (node (lf 7748434236364146507923) (lf 11274616849) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080961229026328720) (lf 990910679573217428) (lf 140754603065534)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559987) (lf 128108474425509) (lf 3457321)) (node (lf 55528894308389) (lf 175926021586976) (lf 62129722662989) (lf 3473751))) (node (node (node (lf 1286289) (lf 1089608) (lf 1286289) (lf 1286289)) (lf 7315267629) (lf 14832771277) (lf 1859795)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 121510733373595) (lf 3293443)) (node (node (lf 12684861595) (lf 17047388244) (lf 12684861595) (lf 12684861595)) (lf 4094124085) (lf 196819964149798) (lf 3506485)) (node (lf 8412526037914533249156) (lf 14161633475) (lf 139104127639757) (lf 3539301))) (node (node (node (lf 1695879) (lf 2080901) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 7583965257) (lf 136905775456441)) (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 1135028616763703452) (lf 3260685)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 61030211084331) (lf 3440961)) (node (lf 26940786663461) (lf 125907840311491) (lf 7584211051) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 1477224663142137864) (lf 62129722499121)) (node (node (lf 5570224147) (lf 15704342535) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 186922681647124) (lf 139104127525053)) (node (node (lf 7969714099905612644488) (lf 128654940913716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 1053967672365564066) (lf 3195163)) (node (lf 11476983971) (lf 105015844126878) (lf 1071985919098699946) (lf 3342667))) (node (node (node (lf 1368199) (lf 1187845) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 1053962173398221003) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 12482723857) (lf 46731190509587) (lf 46731190509587)) (lf 434227) (lf 680007) (lf 141304358969585)) (node (node (lf 120409073901723) (lf 15301640264) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 130307766132901) (lf 3195179)) (node (lf 95119098552483) (lf 5033730115) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 1417349) (lf 1785989) (lf 1417349) (lf 1417349)) (lf 90673421238059478307651620) (lf 15906611405) (lf 17114800375)) (node (node (lf 117108525703317) (lf 16912449553) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 120960977551514) (lf 3449251)) (node (node (lf 14832378013) (lf 16644784248) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 1612349146315407398) (lf 3424567)) (node (lf 2751782947) (lf 46734143692867) (lf 132507057823917) (lf 3457383))) (node (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 131955422773392) (lf 141303956054201)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 23622975520) (lf 3211535)) (node (node (lf 270361) (lf 17047683192) (lf 270361) (lf 270361)) (lf 139100906021037) (lf 109411845445267746617638954) (lf 3547567)) (node (lf 1333091880732508196) (lf 1026932878448541828) (lf 1648379043718709294) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 4899528771) (lf 140203907735727)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 7449600047) (lf 5704933395) (lf 1121531562716496056)) (node (node (lf 1261021641035644936) (lf 125355600674856) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846776247694688404) (lf 6778806307) (lf 3522835)) (node (lf 2617548835) (lf 1135011022429913260) (lf 131407546245291) (lf 3227973))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (lf 58827831877675) (lf 120410416455883) (lf 132507192107241)) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (lf 7583703085) (lf 121510330785941) (lf 141304358953199)) (node (node (lf 1269787) (lf 12482838586) (lf 1269787) (lf 1269787)) (lf 136351858360472) (lf 1603340847750594628) (lf 3195173)) (node (lf 8338730055520019054755) (lf 4228358193) (lf 62129722712109) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 11274616837) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944579064422562) (lf 7315529805) (lf 811091)) (node (node (lf 46732801187861) (lf 14228267092) (lf 46732801187861) (lf 46732801187861)) (lf 417827) (lf 136903762026649) (lf 141304157634800)) (node (node (lf 2214830107) (lf 2080840) (lf 2214830107) (lf 2214830107)) (lf 102816351084699) (lf 1044961022799544484) (lf 3178801)) (node (lf 125906229436579) (lf 97322144410151951708749891) (lf 132507057873125) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 16040714443) (lf 3080313)) (node (node (lf 7822230218758660702340) (lf 98966247473176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136125460) (lf 121510733455517) (lf 3178761)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 136355549880548) (lf 3391803)) (node (lf 319523) (lf 46734412161093) (lf 9298240007368016167116) (lf 3441003)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 13356253318) (lf 1144046262788374702)) (node (node (lf 1712273) (lf 1105992) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 14295916739) (lf 208915598770236)) (node (node (lf 119309428007063) (lf 138549740404776) (lf 119309428007063) (lf 119309428007063)) (lf 4228177943) (lf 7181459523) (lf 3277077)) (node (lf 3422871587) (lf 1564735) (lf 131407411962027) (lf 3424585))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 129207314784459) (lf 132507192074417)) (node (node (lf 14161207443) (lf 2080903) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 119311307415701) (lf 140754603131118)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051482) (lf 1603340847750348836) (lf 3375401)) (node (lf 55528894275619) (lf 1441185969645944864) (lf 68726792478797) (lf 3359063))) (node (node (node (lf 368669) (lf 12482723845) (lf 368669) (lf 368669)) (lf 4094009387) (lf 14832738507) (lf 2023651)) (node (node (lf 86321931657363) (lf 15302008932) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 16644776088) (lf 3219847)) (node (node (lf 4093878293) (lf 131955623329876) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 7449894951) (lf 3391797)) (node (lf 125906229502117) (lf 15235326147) (lf 139104127639781) (lf 3424613))) (node (node (node (lf 1695889) (lf 16912449541) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 5436448841) (lf 141303956299993)) (node (node (lf 1677910035) (lf 14630977560) (lf 1677910035) (lf 1677910035)) (lf 103916265447603) (lf 139103053717661) (lf 3178765)) (node (node (lf 12819095707) (lf 136355146301546) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 136355549880488) (lf 3350935)) (node (lf 95668787273862) (lf 97926090784102505085681668) (lf 9298226494919463764140) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 128105521160329) (lf 12101424440460528091144) (lf 1974385)) (node (node (lf 3422724115) (lf 1785991) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 981901281160872082) (lf 141304224653533)) (node (node (lf 119307817394313) (lf 116560312827956) (lf 119307817394313) (lf 119307817394313)) (lf 170428463366166) (lf 15369789603) (lf 3490073)) (node (lf 11476967587) (lf 4228341807) (lf 1071986469458690218) (lf 3162443))) (node (node (node (lf 581639) (lf 1105925) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 129207314768067) (lf 141303419314353)) (node (node (lf 1220629) (lf 11275477032) (lf 1220629) (lf 1220629)) (lf 1080961229026295952) (lf 972894631594852500) (lf 140204243271870)) (node (node (lf 120409073885339) (lf 17047175226) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 130307497681093) (lf 3506473)) (node (lf 55528894341157) (lf 175925887369248) (lf 62129722662957) (lf 3490135))) (node (node (node (lf 1417361) (lf 14227767301) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 15906513101) (lf 1859763)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 120410684874907) (lf 3326211)) (node (node (lf 14832345243) (lf 15302606948) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 1612349146315407398) (lf 3522869)) (node (lf 8412526040113556504708) (lf 15235375299) (lf 139104127639725) (lf 3359079))) (node (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 12396716465226405969936) (lf 136905775325369)) (node (node (lf 83573018345606) (lf 136349643374616) (lf 83573018345606) (lf 83573018345606)) (lf 103915996995733) (lf 1135028616763637916) (lf 3293453)) (node (node (lf 2214830105) (lf 138554572243056) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 61030076801067) (lf 3473729)) (node (lf 22542605918217) (lf 125908377182403) (lf 62129856929839) (lf 3342703)))) (node (node (node (node (lf 73733) (lf 3506553) (lf 73733) (lf 73733)) (lf 8560118005452542083208) (lf 1663051) (lf 1657386792662171728)) (node (node (lf 5570256915) (lf 15704580202) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 1531270608053633044) (lf 140754468831452)) (node (node (lf 7969822190145161576596) (lf 131953475846196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 1876069) (lf 3244315)) (node (lf 12013854883) (lf 139650796044462) (lf 1941613) (lf 3211601))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 12483436602) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 679959) (lf 141304224751857)) (node (node (lf 120409073868947) (lf 15704342600) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 128108474179749) (lf 3244331)) (node (lf 99517145063587) (lf 5570601027) (lf 68726792429613) (lf 3408225))) (node (node (node (lf 1679493) (lf 15301640197) (lf 1679493) (lf 1679493)) (lf 11879686315) (lf 8707854109071898132676) (lf 17047683319)) (node (node (lf 117110136316053) (lf 16912621692) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 990912328639266970) (lf 3482023)) (node (node (lf 12684861589) (lf 16913219708) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 136905372803301) (lf 3473719)) (node (lf 2751782947) (lf 55530236715075) (lf 139104396091597) (lf 3506535))) (node (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 131955422757008) (lf 136904835801273)) (node (node (lf 13745439023113) (lf 102265856147496) (lf 13745439023113) (lf 13745439023113)) (lf 103915996881045) (lf 1859683) (lf 3244303)) (node (node (lf 88521290514576) (lf 17047715964) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021021) (lf 13355929156955920744490) (lf 3391811)) (node (lf 1333088032240467976) (lf 1026937276495052932) (lf 140203907735787) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2448725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c46d8669102a1b943eb875907be147c047808d00b2015c55c85f30c8217bc58e8b218816156258fc35507652c760d48b1d11c617cc35a4b1d80da01ac1c7839d163a22ec1bd82cf0d4612b41834b1d90ee20f403f82bd13ba0c4a2abc08f011a022426385651166190c10e8223081617cc0ed831b0aae22ec3ee82bd01e21b7c3af831496370afc1aa82e49633280c4614b178b3e280258ac6150c811bbe377805296270dac52c4b1186a62962587c98d10312c3633188da96172c144614b0989062c1e062849c960b0fac2934a3b9476149a4d9c6cb13652c0e2d4868c960326343d34afd95fa207a57fc64511ad2bf651e849c95f72bb446d4af9818a0b9a57bc5030b522bd61f58af38a4e2bc64c687ce95df168c576c68d15d7290c4144ae987d6149c51cca3909352b9e51585288f2f208c3cb4389879611342004387871201841c34ae5891a136a571c6a30d4213bc53d4ae188ae114c2a14adf93ce10e256ec45907f52b6e22c840095b3015c02c808f0bde19124e1c4eb13852b5e1c883b295ab291424f4ad390021e42568c59f0a852b3620b8667103a1b7c3c88853141f009400f8a0e9587199c5308a31102d2a66136806695130c74342474f863a1a0a20bc86b1532105c42580f11086008c0108acd057a0ba43a787530eaa1b6c36f86e10e621f443d58a890d122a4c42f85631586211a544c4c715112b3e2ff89f0959b008c010831f108e0af4174874f0db61cc45614a99953221aa565c82d0d192a6620b884b153221bc35c887295330dac54c4ac9906a1f2a54cc02300422a62563c36b0d212b0e011801f15852b1640d87b294cf20d43d7441781e2210c18e8417158a21cc32e8685098e215c4298a610f4a1b6c5334ac58d0619744394417882e19e443986bd10ce03c4421831d01da20f441b8023003e007456388470552080c39886db0f4a298442b80df15892b1e2b1885f10a62a4c53e8a66958b0134090441781e2210c18e8025003e21cc35e865d10ce1a1c263885710a6298423a87a50db61e342618416958707940ff4ac1940e1f2a55fc5650d852af60e685610a892abe1c18381155d2aee2848ab98816154a55bc5130cb52ad606c813f016928fe0118021057a28fa559c5130b8e1512558c54909620c1a557c5df00cd2ab6012801f15411c1603486d90e092aae1b0832e95531f5c41a878a954f195c2cb4aa5827e1382538ca9310bd299e3c68731004a008c00f8a7103fe1074423847514cd2a8e15e82e8954311d420e4a9f82fa042a54ec13f06a12a6e2ed80668e731b8c39c473390361cca54cc2ed152f2a443484a959476280a549c0250046288253dc5df14f52a464c58750951f262c3d34a8d8a02154a545c5010ab12a265308856950f29fc3894a85852e01f2541c77307652a063b98a7f90561d3a538c025003e29c420e847510cd29f641587cc94f717840334a798f8e1c5a53bc759106a1dc253ac6dd103129ce3a3871b90461c6a538c56503ca211a537c77514db1b7440c866494d70b3c1a5471d904a1c72534c5b31401299e2b2886694cb0dec1a54a61804a00845304a6387f2019a530c483093d297e1ad86908e6b1b7c39a4a5d886a138252dc5e500cd29663348a578d22295640b8a53905620a2528c6db10521a42527c74f0db61cc40ff4a4d93461d32525c7cd0aaa1b6c3ec4a19943207fa524c9df05c9291e21b84e08eaf1b8c3ab4a458f4a290e36d8a41902e199a51fc669102e20ac3a782e8947b1b843d54a3b893e28e63e888010f5128de3d58a358f8e1d52519c78d146320ac3d24a2f86361a1a516c52b1457274c3a94a29940e2052513c9e10cd1289640c8a2390361ff2510c5010a55287e3c8880110391d963728764943b0aec3264a1b804600841744a198e6a1b7c40e8668942f207c20c8a158dc21e4a509c5cf0d412846284864c941f102c20c49df8cd2277c3a747418e421fd43a04a0d857e0d841724a0b857a0794174855914131d34503c8350fad281622c806694070fac2954a018a0214a24f3c44f13cd27fe1de844108420fc43cb88230f0527f62a3854508b6177403349fb8a8e151422d83fa93e711a44f949f9847e16724fbc5030b4215ea4fac5030b5215e23f1c827106a1f8a4f9c29b00f927c632e86bd0d5d27be228826500cd27b622884de93d707f43eb89e9906a1cba4f3c4510d3d279632c833d09b5278e30286bb0d5d27863e689df9056205a4eec0f31325276e3af89d990021f724ebc0b70939275609f84da93a71b7c3e849d181e20c4a4e7c1e50621273635086a70cb5272e36d874f05cd27263278594938f126c37287a2938b15242a1856303a12676372899c9353001c0db89a8938713a403349c186fe266a4dfc2d505ae006a4dec5970b3a09c422880669377197435c86b293731bf44dbc0530d9f1b3c37849b58bea15524d9c6c9000d26c628c84370b3526be28c851b003526b606389ab800e26a602986c910461bba4d3c669134b0c4440a89a3906a1d624d0c6e5133f2054331499d8fae154a4cdc5d70baa019a4ccc43509b1265e2d9899586d61a3a4c9c1e703d2264600380690d9a209437e498f8dfa01a24c6c68d13171b7441649898c9a199440388351029261e1e783cb0b290be60e382d305f2006c1fb84b6930b06fc182498381be12da4c0c1cd0a8d) (q (ReplayFast.packedGroup 6 0x1afc46f40eb820e234c28180b701d622cc26688c71186120c1f58a949703289c50144cd816e133446f8503098e12b446d8663102e1b6c3e685290b3e168446b8b7711c5133628185a9099a231c2638b80899b1a3441686dd0f4e2dea075c4cd01d62e125c3c31b0d052e164698503020e237c5c1caf10a510bf623a85f50c3d03ae26682fd01fa041c46985030a3e238c0758b81875e236a3bdc483131103ae02a88410cba1ae435184ad01d6039400a801701520b4c3bd4b158a0614a2266c2fd01fa234c2cf85a90b42237c46b8b150d7e1a9425684cc96ff10ec2704b1585fa167c46985a911be168446b8b75011e0234037806d16292dd635d86a085fb02dc46982fd11b62dd42cf85a90b42237c46b8669102e1b6c3d288e316ee12b45bec8c716f7120c24e4b7982fa0eca5bbc6bb0d3d2dd617e88db020e234c5a1c503075f289c29442fd86a603f428f88d3011e023402a8841075e0bf42cf85a111ae1afc3228b430ce612b407580e505ee005400b80a90ef7147432d46e38dc61dea17ec353075e206408388d30a060bf429487cb0dca1f5c461840b0ab2154c2fa88d70aca2dae0f288b6967f07942aa42fd820e234c28185290fa21b7c3a982fd0d06290e32e88e285fb0d4c05b82fd05da22ea40cc6b911c50ebe08388d30a06237c2d486d9105a1b743e7852883eb120c1d7849c820f234c28181a9020e1b6c389875b0ee61f642ab88db1486206445b81b5117607d41678305060202dc1a9837b11be16a459f8b6911652cfe26388c71186120c1f5849f075f2a3c34941f58a0606a440c88b7036a22ec45f81f5016e0ebc45984c7118e230c24183eb093e1e8c59ec6e5100e2cfa1d7c8b7117e2dac0fac1a901160224182830905760d4c1c88313062203b40fa811b075e05f44594a438aae236c08386db0eb6290c45d831b116e2cf445f8b6f87222d0616289ce967b155c46d88d3020e1b6c3ad8a4311760c74459831b116e19fc33e8aff0ff61c4c0d4851f011a0b3c0788b4d016e0c1c1bd8ad911ae0aa42f788c2965b1e4436c4a438cfe06a40468089036a22dc18f821d1166076c15e8b289447187c23a88c2943b0fac550498b858a0c4a40cc08d0112086411181db0aca26d446b479193161f3a365c4750c3d17be23a86248aaf290c083c8d3101220a42ab88b70bde236c08386cb064e0d4c33488190dba1dd440a86e50eb206d445d850314460bbc1a981a916820dec32588bf07221c5e18881f507611b2e2f788db0aae22dc334881d0dbe1e4440a86e50eb22cf40da88bb105220240d488d30a061b2c45980df060e230c15d8659059e287445f83911606232c189831111be13040fb84e516ba1062365c5ef11b6155c45b8669103e1b8438b88150dca1d6459e8499036a22ec0d688090352234c2818877107a2dbc18382bb143a122424580f1062a001c5a681f70d920424365814b16592dce1f4852696e30f7c203841896df17bc46d8b6d8cd2207c370871716d702dc5b4c0f116992d9e24489b2969b05f40824107967a17bc46d8557116e06d445d81a916c222cc3348815103e1b9437087590e2e2d341808309057602dc078831503ee041a5b2c0f116bf0e441894b4d86a606a42ab88b7036a22ec59e8b61116617bc46d8829169a2d7a5b1c17d15ad2d86045808900d621ec06f830502360b4c07d4b5f9446234a59ec5ef0aae22dc0da88bb105220243d288d30a06231c2418a1d0352133424d849d0a4a02dc182830716820d4c59e4b4182262d041834b5d87b612e25adc59f0d492d662028b5783ca15625aac8c3160a231a5a8c485090e26aa5a6c37b117e05f433588190dba0e443ba83b296970b44169801a8b57140c2d583ed0a4d17be2ab88b7036a22ec40487cd0f4a06a42f78b4b11a62d345a888c696a71d6441a871096a3234c28185270b3e16a42d088df11ae2d0c5a7c4e511952d362818483143a127c05b83049697234c281867d0cfe149c57fc08f011a167c2d08afe968f102c2624a2391be1b662d4868e8bdf230c29283db0aae22dc0da88bb035a20a440487e50352234c2818877107a023c04683eb07d20f7c46384c71166010c51188d70bde19f433f86430be603c40be81090e221b943ac8b45059215e400386d90dad2d160f283148bdf147c035805900ae01545a28481168e232c2f784e50d7e1a8c25c837b01b205045724b498cba196a5a2c51f11a6140c02c8057168a28742f78b4106012d1e465868d11be13945a14b45943a0c1418084ad06a62cf45a1c6bf0d3d288e2ab88b707d6231c26388b30086149423a8a2296830dec45f8b3f858a1932511c17d14452cf634788de96771ae434f4b398d3e237a511c0f1055204243128a230e292cde28185a10a4d05de0bb80c102091b3641286cc966b05f41db4b3382f626e64dc8068966303c426246d988421b643ce4b2f84ae09441db4b2d8e120332594c0f10629155e46985030aae235c2d085f516512cae55484149653230c4cec40b08ea187c4ce87f8964b0af41894557964a155a221c5810af6110c2104b278b522652592c8d31052238c35d8b0311bd2c8e18d82228aaf234c047808d0aae167c32086450be6159446d88c30a0619a440a86e50fae2ae258ec0c105cd155e3e688d30a06155c29349a193421f5a2abc8d30a0606a446183eb118e) (ReplayFast.packedGroup 6 0x1f3e40d87ce8e2b206c38a4a0b836a282a627c3b314ee0c4a2c9c59309c1313615e8c47158d312e4168c4990361e3a623c82d0eba0c4a3b1c77d0ec5311646785130a8530de52f8c36988701ac02a8c418162050261fc5f50aa530f63318a1f943e105261dc36b05cd30e628085b316092d2e420887b1696196a61bc1a5117d30d64ec87b498670b6432d4a2387660ec40be82a911660c7c45b47ff90021ffc5114c31859e2ada617c8bf185b2bac52f4c2b8552188a614c8010ffd309e1ed88c3184b102c23a84148dfb01b403786fc98470b4c32d4c218bb2023c04686bf146b157c32247ab8f5628d417346fd8a261842378c0690dfa209415386f100a5307e1f58a45948a126a60ec40b1519306e2d08b14892f005400c84968aaf234c2d0855716293066187855a981f19241884c098626277418846ff8dfe01a25acc5f317de2ae2541c40b166126fe05b80ed023526be2ec8b748f9b11d43e2c17d09f91b9627e86dd8f8e1f120d2c05900aa069427b46db8b461a320d2c8df0dca1aa41c7887b00b2015442084f9091a069432d82bb137e0b3c1a188bb09c20dac1e58691105220b436d86dd0ee6205c3a883b305ce05f405b88b3096e131c58641a58dca1aac1c787cd13e2236c33288df0cae015402c84f910f6210440b86db105226bc469868d0d2216a41a988cf034a145c28a834f027e006a4d7c8170db620a432b848d11be21ec42089af027e13842c98ba5069d1f3632b805500b213e424688df10f6015c42088d70d8e1f344d78513027e233c27085b30b260d3c1a9838d0d2a300c41488b30db605f454149e9802e04fc5bf47cd91a617d42d1868d10521b6c3fd8a228dcb01bc036805900aa302437286b90d7a197435b84f709f2184424688df10f6016402b88410f9a0d2415d8657137e0b3c60788bb0b3e17c41b583f70d2a20b436e875105ce0b9405b81a9096e19e42a347cd90f621042c785870cb6303c4df46e598120234044806d10f6016402a884111b627a435d88df09ee13e42468c190bfe1adc327865306920d2c11f84d5027e006c0f885950cce167c31885c7102a205c46786e50db614043eb87cd0a52149c0d483db043a0f645ac88b6983306941a482cf162622ea558c6dd016e1d4417341a591a601b402b8243034a068c0cb8667102e1b6c414868d158e167c2d488bb1562233a4f4c8db11ae27a4605c8d30bea198c40a86e50fae2aec4614c058b4214a23f1c7e30af527a64f48c090ca60d2c46d864f0d4e0d2460584d51809305e0e68326981701bc036806b00b2015c02a8143002a005c1218439180b16542cf869715da237a4f4cc0900da01ac02b80550d6e27a41a4834b1816050c5ce8015180a196a605c4d3027e302c32d4c1194aa1a524f4c8db059e0b5c16a887b108226fc32c86570d6e17cc604806f00da01ac02c805700aa27a434b8c1109e6050c1a682430b2207c433288150dca1f5c60b83f708220f6260bc08d0112015c42088cf03ae14042aa81e5182b22dc609c5670439304643d8841137e01bc0368611181f196421b89b1068e13824f4c87b108226fc32c805900aa237c27b8c0f086e13843328347102e26c436d859f13d1303e037806d0c21302602b80550d363024167838c981b16cc2934c098d3601bc02c805509f213dc2468c090d7a197435b865b1816005c09f84e106a2164421d4c0b80de01b443d8841135e1842604c69b11be0d4c603ca5911b530162c782429807022c044831d098e2f72600c1a90a512ffe240865a97fb167c2a24bfb86c21a425fcc6db10522b1a5fbc6630b3e2c3a5f9c7d70b522fca5fac7d717e71b94413868c97e3234c2ff864097df17fc28488d297db1b6c4f4c8290d19201e32681ff13d2201a5f5c6650b662c3a5f4c50116ad2f9e503882697cb19242aa4be38d2206d45f0c8330eae0b925efc8350ff12f7606f812497b7294c3df4bd98f9a28025ebc5f50a12154a5eac391117d27e628d89f897a70af41724b89880a2e225e4c0b717911b8637087c4979f0e3c5e7862097a31ae431185f3172d2f3e2f986b0979b03641834bcb8646037c1934bc987b612da5e3cba90cb52b260da8a008eb32b243ac4bc58c2616525e1c59f0a4d2f0606282e88ebb206c3ae4bbf90361f6a5dec1b505ca28ac5014bbb947a126a57ecafd0cd12ee602c805509f12ede1aa832e976b046c26546e18bde1b844014bb380ae21040cc81d097631edc3e38760975f044c08780b4975b0af45d5c6e5100e19325d4c015002e14725d3c0b7173d2e961a986909747157c46b81e5055208025d0ca6710292e7e5228b7a973b01ac02a80b302852e6e15e82e69733015442080a901d12e5e32e86ae972b0dec1ce46df811e02342ff85c90c8113364698503020e1b7c26685290f961b943eb88e3011e023435e86430be62e4e2a98b918816230a266c5a1099a235a5c7c2a90c411b7e471810711a6140c36f88df0b522e0a5c2c48307d6126a36fc10711a6140c36f85290b42235c4618a03170a231a36fc7cb0dca1b7c57f88c28fa3120c24d46df8cf2015c28f80590bd61a7c36f8b4f118d1b7e3e886df0f52120c5c6c49b17170fac4614b898be6154a5c2c8e3020e234c57f86e50f9628042cf85a911be2d3c5bb4aff88161af432e88d30a061f5c2a98a958be61aba266c5a915fe))) (q (ReplayFast.packedGroup 6 0x12600f8048819300840644caf84c232ba56ec08d19c1115e04784568dbf1aec36f4adb805a2b7223ec02d15b5103e047847c807f00fc2074411807e10421ffc02d07fd013601c804c88ff023c23f447b811e11ea071c02901c5039e01480e681cb00a407240e9805203a2159c08d05650ade04682b68573023415c4181811606020c1c08b0305012e01c804a93e700fc4f940f9807603e207bc03b01ed07be01e81ee81f700ec07d43fb805a0fea15ac08d0569076601581d882ff022c0bf41ed807a07b20f8c03d03e11006016840087fb00b41fe4403805a100a0ebc02b03ad074e01581d283ab00ac0ea41d180560742658c02919612e362268b8c871300b41c44ce78ac61a1a672c1bf0392090a364c5010a16143400381bb0d92208c3924ce38c920b1c0dc852899c3097c15a4cdf8a2617442a24cdd82c613e466dc0650719284621a859a901320ac4048a1099b310d42ca4cd78c7a11943224801886a11aa3f4c8010fd13046608866699ab162c26f475190361d423f2c82b0fc9334e32e86b099a317442ca844d0a85333e2e585cd00cd33364cd86a0999708dc1a446fb8df601a2664c2650485331e2058c90998b11642a44cc386e61a42660c287050a0c4265fc0c106e60b9a37bc0530f761bda65ec6470a4d32ee2d1868e9973010414f82228f1f206c3c7841a996f323430f46cd8d9a001a367c0530d9e1d22553caa706911e1e4098786996b09ec13c831099670d4c1a44785904a1e12658c0a502a603a2657c19703ad32b632b85130a2e090c1a44829905620a43474cab84c20d22654c5f30d6d329e0f3850d0aa9329611f834899470b3c1a44ca187b614aa64fc1a905c9327614f8c9b83b6086264cc13d02e532466488552992f158c3414c958b66323a5efc61f0faf2f7c3eb4c938a122532648c6470989323e3108c8d8d1e322e52987fa99130d441a4815513792f1e03486fb0dcd2a6e2cf86248bd3177454d45e78bce01942f440b381662f1a643c0690df61d1a642c06300c217aa641c48d09ca1a8c57283a189b209c40aa89e700cd0e7e1d08077073d320614a824298ff13bc276806698fb018c032838498f711d42fa85a30c3d28a63328a290ab131e6182830102be039263bc35b125d27ee4fd802d0a8d115e22b847a95d314045744c75858a31ce1c8831098e315945c34c6f90121932636c3eb1275319e0e08544950b00f45424c618c0e0e643584c5b805200b425b4c278abe152a515c1b514562b225ecc017003230ca5e8c4db09ba0f5421d46fb90461bea515ca2b05c92e361e5843a9583154c560852695ff00a40af8a7a955f2184557891a944700a401684b8931b1b1c35747f190461fc23eec82b17b11ece46584e505f21ecc46d47db857e0b923d9c8cf0f5f231c280848310ee01fc41e8663148a207440a83e5100220d45c887dd0f5e31842ac47a587d61054519849a85f30be447186b911961974359838f131a235c27288c715fe120c3d987d90fb620ac40d87a514462e3446747b3931a235c17c88e30d721974359838f18b62bfc5e8881b0f652f4651188cf0a022e4a511c7fd0eea197435c85cf0d420d4c51186830ac6230c45b847505522f423d9c8cb05f21394463898d11ae238c35c8c5b11861ecc3c7848310ee01fc41e847508161054262855b07ba277257fc06d00de184447189c78d722e5a4c6c2f90d7e238c36f88cb05f213944638c21119e120c46183eb138e2bfa17cc2f911ae309c461898d0abe233c2668acf11c5263647188df011e023435e89f10c8a167c4c687db16b1309e17c88d7184e157c4718c638cba1af43404c2791be233c28088c30816309c2a987d9105620a447189f10bfe314658188d2988b167c3464c278be627c447142f980da01ac17c85f318b6238c32e8c669773167c3c9c2a90c490be65dc8c5111be232c246884110f6230c23a840b18de233c3c987d90fae20ac41a88290ff21e2c36d861f184e234c2cf851311c6150c2a4865d0ac60be432d47939186102c63788cf11be2ee44658c51091a210443d855309fe31b44158829188a1a343c98c630cda167c2b1865b0a920be617c8bb298db1ec46364c6f91be16cc2808bf50aa531b643b807f107a156c2a986470a1631864ee84c498bb14046064c4591be2ee44658c5b188a1e4e3488c2711861e4c3c784750f8e206c40187c10c460eb427e4c45988a318424686db0d1a234c2cf85b3119e144c2b188c30a9222dc2058c5d18d707942ad4c5d88ea31744598c03176631a6521865a98c3191c34685b3119e158c46188b718bf11d420585530fae20d43fc8c2a98a3237c5dc84ab098e22cc46184750816317c3238c5118b6154c3eb88350f7a1f12628c08d011219f433c8c45105a206c3c787db0836156402181db18a1311634686db0b3e16cc62288d298bf2ee4461840b119611d426388b30956237c246806d00d6317c415882918ba318433c866f18c6154c2f988e318cf0694632c39d0d6d318e27f85010d1a2b444674c618816316c630855298bb1f5c3ee883510021ef43c587b518b93186036806b09fe1404467868d0b3e15242a186730ac6196c5d988e3059e0e743594c5f8f1a1ec43df8c5d8836131408084fc98b717cc5cb88e298b3134432d4c578b660fac62ac68d18a72a3c24d47a790361e9a628c221116d) (q (ReplayFast.packedGroup 6 0x36a637d86ff0da20f843774da3833a09026b5c73103f907760ee8d6a9b430d546c341dd872224446d1897d11c222b443982bf06aa120c0ee8d7f06ba1f6c17381a9035602fc6d08da9110e25aa6d4c4ff1b4e15142e7850912e5369e2af8d2f12f136861aa82bf0e062eac3b487a31b420cba0eec355057e1d343aa8a7f13461d9451e877306260c4419783b3076203cc0ee8147054a36866d0812a9b4b1eac5bd4da391c222b443982bf0cce205c5188a7f0ece35fc1ae835516360b9c0d580bf1b420e44095832e9b431c7c39086d107c21b5a6cfc3eb0936191c5014d9d84fa0a140fe4d958cce205c5188d949b370f043b54d998cce205c5188afd094235841f686ee9b2f1bec37783ed0941365637d86ff0dde0f843688d93890e02fc57e43e1890a0f8424d4d9194ea1da238bc8151042268c37187169b1f02fc24f4d8d86aa28aa6c5c3eb0a5d1d060958741045936261f584a09b0f03145bc8d8595020b9a6c1c51b046a165a6c0c4830e0535fe15f835f1afb031c1734d7b8026003c01e4d7985ce05241974d778e7a263a6bac5130ba615226b9c043083935c62da84730c3d35be0da89df0fb535b60da852e9ad725844bf88e3190625526b4c0cb0e1a1bfa1d0c6a30d3e0e8426d4c8389ca1a7c2468a231905359e28689909acb14245d5435d857e0d72526ca4d110d358e63684a0985711d46154d61890a121c4d94d5f8b3e17ba6aec5c300a61fba6adc1b51aad35662fa8b8e9aaf29f453f852b17920ba26aac1e303be26426a9c5470a8609bc0e84d5195c211ea1aec35d1a9f06c41724d4d85522cd256fc5cf15be31fc34f4d4b92da11d449f4adf8bca144c350826d04c615242cb859b07ee119c56f4d498a26173c34f86a10a8611640b184f29a8f0aa41d84d4581960b9a6a1c5cf0a85350620589469a7f19944ae4d3d891e0fdc1ec4d3b8b4e26da69cc50912c51b4e06586d30e1d34de368873f045934d616287029a6711d420d4d319196004c00780110f3134be154885c9a5b0fc400387889a470afc2808d229a5719743594d298a1a26ca693c59f0d3d349615f8d238c9a1d5c4434d2187da126a68fc71d131d221e1aa88869a3b0b141884d1b8462166268cc39106b60ec268bc23f1911345623989b89a2724bc688c391065d295640987c7101e199c52a86d89a1f17a40338d0d87f21522685c2950532069a684c23f199e165a683cccf0b2934162ce88790481340e47a8c7b11d5340647a879311c933ee67d8cff92e616a44b54cfd8bea15e267dc97319ea25aa67cc0eb119d33de28085a90a4d33d62818526995f32bc4b685a912c933ce23a804308352fa64b58be9122133c628d8cef85a2196a676c62d0c621652675c48f0a32196a674c2d10cb6066c1804ce386060c2416881d2809b02240264caf8b4616cc4b14c6f8012002c16c4b6381e223ba56ec5190a36006a457c4b702c212ca455c2d30922196a447c01505a6223a449c3610b66224c453ca910d1d228e0318140913f00ac014830891371dac2ac84c189820c52438c19710e1225e18e8b6311e9224e0da8a0c911f0364182830304da074a445c3fd0965221e15f81b505c9220e1c883b090ff144c24683f710f710dc1ec48798b2a09942ce487184c2074242ec2c507220794188883b94ee0ec241bc1b3140120d615e8ce2803721a400d482390b2208a40dc8711035204e4368812902321d4408480f90ca203a406c8551019202e426880a8feb21143fa47c790c21f1a3ddc8490f751ede42887b68f3321743cc407d908201f23c0c8410f011dfe41f877e8073009c01c402f907200ba3b7c01d0edd20ae0158cae904b0a2456e404d804e0132025c0270095011e0408046808b0204022404981020122023c031008d01160188044809300c4024407d907601f2009c01300f90046008807c801f003c03e401b9146006a411c8930035206e455801a9027229c00d4811915e006a407c89f00352036447801a9017221c00d47f590fe006a3e3c89b00351eee441801a8f6f222c00d4799912e006a3c0c87b00351dfe43c801a80e701cc00d407180e2006a01ec03d003500e601c801a805f00bc00d476f906e006a03ac075003500ee01d801a80a71dbc02940078ede001a396c76f0e5901a63dd80688dab1eec36a46ed8f761bb237ac7f50de91b5e3fa86d68da71fd436946d190261b42394c8130e511c36409870c8dd7204c375477d904a1e6239ec8250e791c9e41287268e172094385473b90461cea381c81b0e051dae4158c6e878f20ac1e3425d905609723b3c82b0ecd064e41a819281431df405047458efa1daa38cc77d0e311be63e386f88e471f1c3db464d90221932383c80f0c991c0e405864c8e03203432643c78efe0f1a37cc781078d09763a2825c83271c8c0c940a18e0e0282034c70300d11bd6380806880a71be402946f38de6014a36bc6f500a5001e36b80068dab1b5400346d38da6001a368c6d1000d2e0e2d98b829583140456049dd806627724c9c035132502ce05880b293d312544f446c980461b22514c501145133462898cd0955f17645574ad9811a2b62670c5f5157529961678a648557021415540cb8042032a066c021019906e601181b88377008c0dd43f1804a0fc24ffc02513fd0fbe01283ee808f007c0234045803e011223bc08708ed) (ReplayFast.packedGroup 6 0x140447088ad10e637e434a882d0f9e149a6fcc5010b7a1bcc37786d1091239746c6c76b0eb528b64bf836b0a020f6c15e8a2d05c907fe280851f057a2384456891103ca06d451087cb0faa281c4d1873917d2155418a81ff081633040788df894970af416d86750ce2194c3278a4b12fe39ec18f891103ca39d41b582e50ea61d3439a89d913460c441c78391126e36344b585011456167c2d981fd0aaa25e414f85f30c7936362a38d53038a21c41a483511a8305541c64a4b857a19d4338864f1cde244473a8a4b126e35042cf8e291d0236344b54e8191c621d46d889609cff1f642aa4e2983ca0af41a982e50e9a268c6394d41922239d415e86a10a860d4c172875313b235045f44a4b8ce2238c43a8a4b0d421a7c1be89c312c1292e7378911057a238c43a859f14960d4c1bf8a2b14b625aa525ce6f0c9e194433b867505b619c432988e310ea1a8c7148e7f12aa25ac4578ae31d0633344bc8a4b12e539be33886770ca6194418f8e6e9c53167c24182bd05b6238c43a89111cfe25ac2808e29159139fe2a38a5b10e239de0ab834e9ceb06a40da8e7e9cdf0af416d88e310ea23ec0788e6f1d0224dc74287130eb60c4c1c78e7512aa39dc08283a905cd3a1647d8e6f05b6238c43a8a3114fe0b9c1a986a10d463a0c58489549d0712dc63f8ded04ca0d3a740c2bd07220d544e5c31313961d6a73fc54712d539ee328867711f639bc07882bd05b625fc73c874d1cee268c4aa8313096e22bc1c78ded1cf639f61c889369cf7194c1a5835104c60e3273cc2bd187539de241874d14ce35042624e75896e12cc6f68c7f1ce70d2c13183509ce320b44cb4e6f816e031425b89549cdb0af41b58a2a9cd70d6c6974e698c3e28965128664949717d4281831d063e24944888c1b03ca292a733c27f031a08aa664ca6b069e0a4c6644e65839a1512731c36b036a396a730cb8f1cbf29f43fd4e5d9c9e1bea72dc7cf0ea239662948e578c920b9272ace290a4d26a60d789a886e30dc42df868e9ca700dc4dc4bed97da1fea728c7d70c41393e18982830629101e24484070989393605c82c305cd298e25a84b702c6298a725c973136b14244da4e498a7a14fc22f4d058cae3412723c011002600ea722c4890d99390e014802d0975390628088609b83021c0408dc0948320245204e3f816e374a71ec4890ed538ee0628dd29c730624126822c9c4b38944174e3783522ff271ac0bf0da138ce3a288329c6328f43834e2f8906240a716c3c907f9306e0da8c1a9c53274c3804e259852187a705c0871c15296e2f18a5a9c3f0f9c20a4e01806e00cc2624df98df61b9c0234d6d87da16d46b64df5910e255a0eec1dd124936fe6db8dbb0dde16e43464dbb86ca1a426dbc3630b761a3a6d3c3db0fa134ce0be83b495af14340ef8554910737e42cb471787960e4e22683fc83f737b425c41dd83ba37740fd895517f620b41b0891109061e9c15f82e7017e35fc47088ad10e6126c38183c11b6e36fa0fdc9111b9625f41b082bf128e2384456887303f6131c47d8cbf02fa0e4c2378bfb17b613f21c9ce011b76263c1c98d3283f738345068361057e0b9c05b8947122212dc5fd83db105a20cc62486e3110607ec20e84fb15ad077648881dd12fe1c5c35f897906aa0aa471289110d7e25e415483551c3e24441aa87db03520afc17380b70d7e25e46fa89551c521dc42418d6512e6173c2898da70a8938ae20584149c532444713c2a9110537d64888e0d1bea13944b04e2592d6388e70f88869c431bac3794e1f94fe1dcc4414e1b9c0e10526fac2a9097212d426388fb166a1dd46248df49acb0afc6b24cc58a26331470d4e1d88e6112430f4e1b8a2615242a2862d1c33261c1fd4e17844a049c1984717922225f415f83550cca205c53f8b1b07221c5a6fac3db1bea251a70ac48d09ca12d2709c475120138461fd85489c1f2a441734e0d891a2582705c0850c4538260438d149c0f299c3c54e0588ea188a701c5950d2e1362700c35f06ba26da6ffc3551a8d37f62e385429bf71524438859a9bf321c42a24df7818e2dea6fac4751ae537ce1aa8b789be311c42d2861e9bdf146c32d4419808610626f6c153014a038a699c2bf06aa2de419787670ee500c601b80311a6622326f5c5cf0d4937a6332881513462d0258ec5cf0a910d7e15f835f1639368615f8da09bcf07e42ad4de5808a106a0eec1dd1249269e0f289a69bc7112c23d4de186b62de26efc8bb001e004c008880a9b73205c6bcca5314bd07766dc81dd072235e46eec75710662fea6edc6d70e420c4c6ecc09b025535e66bc82bf06c20b9c5fd882710661d94371832f16f2025406587091baf1c6c0954dd58816106a6e9c9df05cd374600887ba9b9f1d4c56984149b9b00444094d79857e0d84661882d104e1d443b28d789b97199440b8dc994a62fea6e3c001019537162848702953f008400f8a9e9b8710bc23d4dc1883a23026dfc7db06ba36f60d589aa9b770afc1ae82e70dae0254390812a9b7307744888bfb105a1d443d388e1115a21cc15f83610fb635fc1ae82e7035602fc24187d10e060f044d986ef1b6f0f9c4a34db5890e02fc24e4db393b21c025dec501177907760ee89249b631a8c35085e51385141628385050d9907760ee897e9b5f2c1c6d6c485090e1b326d5c5130a89)))) (q (q (ReplayFast.packedGroup 6 0x2c0048eaf103e1b7474988591d0a0aec40a89a307560c4c0768311102e29fc518875510ca006c41f88390052009c00e84fd02ea05f40bd884502363aec65a82a9075a212418c880b05ca061c6d44ebb801a002c0048eaf102a268c40e8c2910ca006c15d8657107e20e4016801d0056188c3128cc10b3e263c2a489b70b6a2182742c3ab001a002c0048eaf10421b8c432801b054e3a141d843ab80160024006886500360eac75cc47510190eae43a8653071e1adc2f9800d0016002475788650036207c36e881d1852188c1d584fc9b5b06bc6d64e85801a002c004835706ce3a1275bc2a31982188275ac35b0d1d3ace23a84fc8eab03cc74988590576003400580090eaa204c757881513460c4c6c9884d059e0e444284e93801a002c0048659005a00a425c8e9310363a5e27287989d273abc749881690cb21d4757881714a62192511c23d0b2d219643280090016003435d881b158e3a5a432c8650ca6288a758c17d0fe9219643a85f3001a002c00487551026194c15d883f107200742ff88650a12199440e881513b2268c2aa85530d660e3c65381e9062603cc5164b43836a2d0a757c00d001600243aa8ead8cc6204a755c1b5075d3a06740817e9d5305f4753ca6f076501f6303860500f93a966b0872503713a4e5298e929d470aa40f28e510aa93a8618f86849d3f0aa474ec1e503f93a6e28389aa9d2b229c1734e8b88161c1c3918b309c830fac2808a3a98df06d41548e5b0eea0ec23e2c125024205a40bf47558012002c00687550f8a206a62dc1e50f752ef603d839c8f8b194c32c800d0016002443a87990d72271c359829b0f8a0e6c1a1807d08ce13823e2c6530d721acc4e3829b1c8219641ce8c6f00f205bc35086110b0a13823aac7550cb2016c006800b00be002434584f709f2316c26388550fea2ef443088751c82006c2d984750d1a20c436e87c49c831af47204e8782fa2f6e1b584fd17b61a52720c6530cb2003402f89f1159e1acc3038605087601f4646c16f09c12ef63298657005a003400580090056151c2a485630abe19e42cf87bb0036102c0218475083631243fe861f0be6288e3578874913f16cc00d47558cb2288c42c800900160034745881b0906195c016802b1c823a1c422889f10160dac64688690eaa21842af85468eab194c15d800d001600245de8683063e1eec42a81b507d61d541724bbd801a002c00485650f762ef442a4c8d86d621646468e9b10c1323632b800d00be00ac7088e950b3e323274dc5b31d35227e02e805b059e0c741c5889e9d37120c41f8839003a0dac34a882d0f4e396c5bd849b1b6a06dc0d780c71d330fb41f289aa9d0f120c006800b001203c40be8e870f5a20cc5838e9794be3a12720c00900160034745881b0cb2288c42c848305763a4c416882f18521c0c43a86bd0036390474ac657005a0034005805f001200ac70885470b3e158c42a85ef05521eea749c00d0016002452f87b7059e3a46563880a9d1f1a44746cbab104d3a2e74588749d0719640bf816709b531be329800d0016002463782ef1cf63a0c3fa4e8b8d721a8c3298659001a002c00489c70d661e6419a829b09b63a260b7839c9d0f0aec006800b00121c643b18105062603141c88e85909a0b3c3db4e8398de227c428839106a60aec0be8c4f81e2313a740c16b0d6539ee35c8029004e271c359829b073a05c40b5811a9ceb16fc1b68694962b06dc58a4e4b8ba617440334e2983ca142c18a80f30da1386606f83029c0f0d4c1834c35898a30d42ac4bbb9552106a3dcc1e501e2102c0218b310f6a1ee439a87190ec6080408483ab062d292e20580431662381c20d4a2d881a2642502c3810706019a0ffc6a10d3e0e041c18a04819f19d43388a4b07b6033c5dd88fb063e24440f28a2d03fe25ac70c894695331a8434f854502c62a6270cc95507b6102c6fc85590ab614242f9897319a2173c70c4df98fb228c43e84d41928e1424205876b0fb215625ddc0cf149619c407883db057a28b44aa8483018a37e424f87a30f5a268c38c831307520412516c8e319062582067ca4b0cea19dc328864f12fe28b44b580cf0b3e15145dd88fb07b60af416d88e310ea0c841b581c1039637e44aa83f907ee019c40880d7096a139c4b04bbb8c9e28b44b58675019e167c2a281a912fe0af416d8653063e244443881e506d60b943a689a306220e3c1c8893706a20d241368d40819f28b44b5897f057a19d433b86530c9e238c47088ad10ea21cc71489791cea1cc43ad87730fb21fec5dd831f122207941b582a9062a0c44725885d03fa188410083b701da03cc1c78395126e06a40d585f3008205d4644854519be345c4c7811d04ca1b3403383b9019e20425ddc97f1776251a73aca53132a25fa714ca2d12d625fc16d86750c9e251c2058bbb063e24440f28e2910521f62737c7d112a938a62ad85590be614244b985c711052eee20582bd11c222b443988fb01e220a43ad87b1062a393c262840703ce122c4c8482986d620a23aacbbb0ea937e624180c50f56127a516c97f14960f6c15e850103fe0c7c47d836b145a38a4173875313a6149c4bf8a4b07b607fc18f88fb01e20af41b58a2d1c520b9c3a6875514f2299c0db81af11c222b4439894708162cc40bb848b1bf138a60db81af06d60af406080b901e2) (q (ReplayFast.packedGroup 6 0x2de202dc8750012002c006802d109a016c16287b710da017440d4c4f805a21341d5802900560c1a436c3ab005200ac42ac37b060d0176004800d001600b442683ab005200ac42a882d106629d4371866510da1974182830706360c741a987bb0fea2cd40be82a9076621a41c7805c90ab00b442680cb875600a40158ebc80b700b442683ab0052003400580090056016c1c887b7060e0d4c1bd881b0d2200b44268009001a002c02d83ab005200ac1838353060a21d41c7882d106629d4371866510da197418d831d0f761fd459a82a910d2017635e86b280b700b442683ab0052003400580090056016c3ae87630eea2084332886d060a0c1c18e835316f21fd202dc00d0016002402e877514ea3ab402d831080fb29443b9405d862603b4016884d075600a4013800d00160024015830706a60ecc0ba811d1d61016e016884d075600a4006800b001200ac182831b18b500b643a8c4f108a0b6c0148027001a002c004802d0f6e032c32e8d4f00b61d7c614805d073603ec08e811b063e19f442a87bb0d5e003400580090be601f4615801a80bb0b6c004800d001600b43db80cb1a9e313c4228029004e3a0408e805d02353a06740805b0ec62084065865d00120034005802d0f6e0b6c0b68efb0d65017632e805c9d030b6c004800d001600b43db80cb1a9e197462788450052009c07d811d0236017633e86b280b70b6c004800d001600b43db80cb1a9e00a46278845004e016c08d811d063e1eec33e82bd1a560e3c4e7405b8196197400482db00ba016c07d81711dbe3bd43594d4f8cba0eac02e805b02fe05ac0b38ef71d0121660768ee0825b0d9c6a740cb801a002c00488130cce20544d182bd1dc60af4006800b0012204c333881714fe032c42c8d7d102a268c41086e3025a0c446de81e71d993b9e1cc83489d9b20fc41c801d1b2936f61b382e51a8b09441d8412d81960034005800910262164016812d01e60c3c333881d13b2205c518883f1072130c4c787d1107200742ac850d07821b32096c2bd0cce205c53f8d7d090620544d1882114ce28c441f8839003a0c54262898f0e3a04b41ae87d10776264a1aec0bf0141032e006800b0012204c333881514ce313c15e885506ba0e5476680cb091603cc5a340cb8cce2084371881f0dba205c53f883f1072263c24c883f10721c2c6a28c87019535160bd83a91a89032e3858499001a002c004804f019636f4173404f809e0da41db8eb305553b3616d81f306460024006800b005a1edc1ae838f189e21141d5805d00b600a40138ee701da046c0bf816706963b341c64ee78012003400588130cce20544d18b45857a2d121aec00d00160024409835d1cf70da40bd8ea686bb1264006800b00120d746dec36b1d9a206a1aec2bd0cce20544d1831301e62084371881714fe313c41f883905ce36f41d8402d989e211415e883f10720034005800907220d541ae8823005a131c40986671d4e205c40a882102f629fc4d186e305ce0c4c1d880931b7b32d46b4402d80120034005835d104600b46de8812805b313c422805b0052009c004865d005a1ae47408ee69b7b0b6c02e805b06520e141aa8391189e211401480270cce3a9c40a817513463b7c08e435d86520d546278845057a0034005800906ba199c436865d10aa3bac3ad8a3114a629fc6be87db05ce02fc5fd881b1cf60c7c3dd87d107ce0f746de4eeb989e21141ae866710da215432e839106520af4006800b0012347418980f31dfe206c7758e7a9dff120c1aa883f107200745fd882d104e20cc3d387510e061d9437188650fa21f6c0c8832d07ce0f7412689aa86bb0e44006800b0012205c40a8a3114a629fc4d18d1d1dfe0d745fd881a86bb19741aa87db030e0af417380bf1afa0ca46278845107e20e4006800b003a002473d831f0f760d740f08da89dff0d5440b8a7f0fb60e4440a89a31a3a061c15e8d7d10421b8c41f8839001a002c00e800910260ec41288cb51b293bf62ff86c69df70eac02e805b001a002c004834b071a1ae47564ef9958e206a77bc34b1deb1ae41c64ef389fe1c0a710ce2100893bc639481ba9ddf0a6c1d24eed847a0e641a84eeb863e316a774c36b07613b9e08e8ee581f605c43594ee3872a07a41884dbd907e20e400e81b1836236f26bec3691af93b860ba811c963f0e4458f4edf857a0eac006800b001203b407d816d062605c41c8834b0f6d3b760b480fa9db70f943684ed98a121c1a76ac36b1da9313e62783950012002c0068ed910360dac42a8e4301e20af441f8839003a1d443ae8ac51c9a0b9418a8407030e2642627c0090016003476c881b06d605f415e8c4e9db3003400580091db2208c766cecd0f313b66078817d018a04143898a3116111eae06287ab16113b5e34286810ac60c82693c50107d6349c2934ed5818a3b4e17387511c8720b4563405f8b661a52016c05b005a00a402f84b71c86123427b4e7f83ca39fa768c31513461ef25d0c66717421312767c02d005615842a54ecd805a00a4765c4e51d93123425c476d8dae1db2763c5bd0d193b161de84209d871d8c18a4ec18ca21aba75fc50b13b93af65d283069d77276c68e4eaf871e1ada0a6c3b5029a0ec2749c2a31982188a742c4450fa121963aa83b302962dea3aac14f16f50eae006800b0012219400d8eb9001a) (ReplayFast.packedGroup 6 0x193c34082f900da01ac02b80590d461a7c29885eb0b061ac45ca82f90d46193c342869f00ae185c02c86810a6217ac2c186b1071e233c2cf83530caa01b4035806f1bbe31bc15e88b7063e22cc79c8d871e6d3ce61e78eea9e6f12cc4634f35858a36ca799c0af01f53cc6045808900d63cbe0928123014603ea796c4d91a613cae06f84b49e5317441fa859508d20f62573c1b515ce221a651c37b19453c9e2d085788983192c2604393930e0e4a792c23f0b353c76182830102be3c72791c2cf06023c861bb837900cd3c7e1688517060a0c042a2854702be116c78ec27100cd3c6e38287f69e330e6411e860b0fdf1adc2e0c64f0b2d148611e83490536165a287c65306960d440b1826300cd062e12c82e100a61bbc3b587ef0a42062c2e0850f13653c5e28b85489e2b11740b180669e270b3c70c4f1186fa1a82787c6a30d3e0dfc53d4f0d93360e0c3514f0b897215041834b738b7a2dca297c025004614ba784c0cb058e1b42783c0530fde1702782c0d901c2050a781c8b30022004c00787f49e030af418840e78152039a77fc5f512393bee47e891f1a5e244a77ac1db0ac6233c461856511ae3bd42b2805700b2158c4e385f09deb167c28085f30aaa3b365df87fd0d953ac60468089043a19fc10c4b6d87b62db425c4e9780da01ac0378e4a8c370f6c036806b00de186c05b84b91c971234698461b8cd6207c53c817d098604120ffc59f0c361a941a983b6801300240ff4a0580122812723c0091c8d296e0048a5a9b6300247254ccd8012333254cc0091531298e0048a62874300241d04daf801236c26bdc0091af5343e0048d0e95bf002456f4d098012342268bc0091a2d01ce00480729a0f00246834071801201c201dc009007501d60048074807b002401e4c7f801231fa2f4c0090bd132260048c88999f00246674c79801231e2571c00915c529ee0048a7a938700244e149ef801227ba4fec00913f9271600489c480cf002403349bd801226f24cdc0091335270600489c08f3303140be8869021636bc37480488c67058c0ab834c85fb3a5c77a86a305fa204c35c881085fb002474b8ef50d46196475887991dd612e401e8ecd0f8e167c03980390cc6205c53e8a0103520bf403080e110162b243dd821d0c660ad217ec0090cc62074614880d1d62167c3c08a7b1336006c17e880e9deb002432c8e971d621e6477584b9101a3bd43c08efb02be0bdc00d899b01c6203c26388131def26846704ecd9dea1e6474b8eb10cb23bdc26386791dd63b343514ef79d2e3bdc35187991d621e0477d85669d9b12e40af8ecc9df719642ef8aff07fa12e277bc7991d6218c42b34ef58f323a5c758865909663bae22d83fc9dc3289c59b479980123a5c758865900ea173c2f1843b09b21e6261fc3db0a12102c5958c3e9dbf205c53e81f89d9f0f6c0fc4ecd85ee038a758ce971d621e6275cc26905693ac600480710d4a196426d89e51d5b05540a04ddd84c209026cbc5e10d41316e0ab814294930af45244c4f8b92006c62788130b3e316c0048ddd189e204c2e4801b0b9e1f1c3c0899b0b3e199441086e3102e28c453e8383028a00bc3bf876f140206a418380b701b603843fa882302fa2cbc2fc8d969bbb313c40985c90036167c4088009059e194c0388073073a32a462dceb91cd1313e004878113360e0c2eb88110d721a8c4e18798963b0c0c183831b03a52abe1f683e5135121b62808aaf106e2c746274837940220dc4364c4f9aaa263c0fe8255136d2c760f18d9d0aa92abe0d9886d835a26aa434c1af05820ba2430c0f1020921466ee8a0c909b1aec35842ed86ce06dc1764849854a06cc0fe48418546382241fced50c962c1a41cc5010aa90eae1b58ea885071aec359418f89061312080c6090d6d016e35b862d0d6500b63eb8622805717d4014c2a906d6323a013ca530ee50036141800c803b063c0c382e4801b09e41d8400b8a262c72004c3ab108200a4006800b001200ac016884d00b6204c0138869003a2184183835302022124767859f155e304440d4101805a21341d5802900560c1c1a981e510710076006800b0012007440640cb8592121c3b5401d801a002c004805b1026199c40b8a7d0202032c00e83e903f3140429340cb801a002c004805b1026313c08080cb0cce208437183b1102e29f41288a008203032c006800b0012016c409866710421b8c62783b104aa0ecc40a89a3103a2b4c016884d075600a40158839003a0fa422385bd083a206c0fc886d10920c144288319058a1fd40808312803b0034005800900b6204c62788390196199c41086e3076600741d84839801a002c004805b1026199c40a89a3102e294c065802d109a34743db869110da206a00ec17b04f220fc41c801d1371313e016884d075600a40158e0690eb05f4422c47709f9009e006800b0012016c40980cb005a213401480270056199c40a882113461b8c627835307620ecc14f82a902ea05f442488450632046c10c80ed03b60c5a065c009001a002c1c887b7005a2134436805b1026206c333881714a6032a30ec4fd0c3a0eda3bcc6e50ef1016e43a805b075600a4015802d109a0c1433e867718b63a061c786b29a9f01f41d94c5b801a0024005802d109a0eac014802b060a0c6c3dd81e5063a1fd407883170eba1dd4183805d86a6))) (q (ReplayFast.packedGroup 6 0x111c27e4f778b52140c36c852906a606a41804f758b6e1bba7b9c49509261e027b8c82d13293dbe03580551ede005411f81409edf01b402b8781027e09027b6c5c90d3d3cc6263831f1e613dae05b82e701be22ea367c6cf05553da6142898e9ecf01bc02c848d0922123c21c89f90f013d961b786909ec70f9c24d40a38116022402a81250246028c07446f185461bc27b0c5bb054e18827afc1db1e013d762418a449eaf264c2ac4f558a861524107856e9e93124c32d4f478c92103478449d5892a2752796c1c7060d3af61ed85429b131a34568c3db15a11ebe21b87ae9887041c26d865b059e310a637c2d50f013156167830698a310dc26c4c378a022c12617c2a9179f2f3c1d84c0b85520eda177c2fb05de151c4fd83cd0cb52d6e30985968f5f06143c0453186f62d6a1b9c2c516bd041e29888cf06e6236c08387ae9727061c0dc4b8b84aa0ec230ac66313c214aa083c0590a623cfc08388df0a621ecc32a84b9119e12cc075851b0a321e040698373099d14c608388df0a2614c430a88d706e6302c46d4615811e0234036806f0bb218fc32286bb0c2914c61b988db020e237c27f808f011a14c4331881d13b22e2c46b88c30816154c2f988e30d7619025c5c4ff06e6236c331881d13b2144c46985f51725041e465837311b601bc02c8107119e144c28a85170f0227a4617410786e6236c33188e3102e294c083868c941704fc1a74107820e1a2c2d988d7186e2fc2083c0590caa041c50588c709663cfc32a8f5494171954036806b00de0164637837311b6282c24c88cf14da20b432a806d00d601bc3468d310b52136c4698c5519612c662d485289417362445981070caa12d4463837311b601b4035806f00b2120c3338afd102e03145188a531176126c6288b8b1632144c5054b19918e2c645c5c5151716233a6c4c08b020e195425a88c7011204740768d8898a3145c28d8c51119d36261b988db09062e445d041078caa01b4035806f00b2041c637c5130a2a282e21d8f2c83171c34064410786e6236c036806b00de233c083851b0a321e043318091102e294c5058ddf18de231c763818a95e70d84173418b86e6236c331881714622dec063848310ee01fc41e818b155e2bca0c5c0c714fa13fc43b807f107a149c29585b3031531be037806d00d6041c28d8c6f0a321e0432a84b9014a2b946984c6f80b23cfa505c1070a32146c3c0865500b2282c7a48c558a32146c58cc781119e2c644634c058b66235a58cc37311b6198c40b8a0b14a6195c57981a91d792bce1b988db0cc6205c53e84ff1631282e32a806d00d601bc05284db1a611bf60f88218820f233c1b988db09fe234c08385a9075d18a62d98af286e70dcc46145838b4631521b9c373119e144c469858311ae1bf447189c71e8d162630f87fd177e33822c1c373119e157c047808d0b063d3c321458386e6233c20585130abe160c29b859f1842237c28b85150f0231bc17c84ff00da01ac03785f30c5216246ef8995105a2efc2a945898caa193c3a784cb01b212e22c1c08f011a01b4037863f0c8a1af430a437398de0be427f806d00d601bc02c851f06e6235c2c18f57118602dc67c840b0a3614643c080d91bbe16246028565141622da2c4c06f00da01ac2c1805905f231bc28f8f5719f2146c28c8781014a19542c48f52980b023c0468d890c7d160e46388c306e6235c63784cd06e6235c6028c6f0cf213fc047808d1eba160c3204f5d86e6362446b4c0586e6235c63784cd090630146c4c5ff11c53016047808d0c7e167c57445838b3e172457a88de86e7147c63782f90caa01641b988bb1e7e160c46384b919f2036428d85190f01160e2c188df0b66230c27f8af48b070dcc45d86170a3e0be4327806d00d6015c02c88190d3e1a8c2f5858306f6238c1ce86b086e731bc27f8d8906e630127acc67d0cf2088a602c8d3020e30121b9cd8905b6147c63784ff10ee01fc02b883d0a3614640eb87810122230c2058f591eba237c2d98b7314d2149c56481b7035e0f7c45b86d11d621bcc0ed83730ab22f9c34a4f5d85f2206434f4f598a36015c16d851f03ae31bc036859f15923d6445b4d899186016417c851f1b123d5c46387d3142a3d6e1f58c249eb307c47584f578caa3d2679f84b89b131f4c50a8a3d0f96281c16d851f18de13fc02b8cf90a36075c4618d89098e22cc20584750ab2106c0ed80431d6222da6c4c8c3016e36244634c6f80b2195417c8c6f118e12cc1e78f4907f93d5625983cf096a01b4035806f00b2144c28b843b0f0202947a9c4df1a613d4601383b298df31bc7a88f49119e31bc7aa88c309fe2bd47a94f559e92233c63785b31ea7206446f4f4998de3d247a8c8d71e9f1af44714f4b827e137a7a4c51311a63d2c7a44f4d83e208727a5c81918dd3d264618f4791be3d1663d87fb1e83294c36d4c6f98de238a560c40b158131be327868105f2195402c8c6f11ae157c46788c31e7e12cc4638f4111be3d0e34f86270d5d3d0627f8af517e3023c046859f0b522fc26c3c5ff11a531be327861718de1bf43574c6f8c9e1a143408c6f1b0e22ea79ec64b093931be4678c6f11be193c34282f90caa016479e88b7063e22cc15e8ed5118e12cc79fc3cf07f93cf62d984ff036a14a479dc9d31e6f20bc4ca4d878c2e0c6c2b54c6f8c2e) (q (ReplayFast.packedGroup 6 0x236c5b088d711be19ac40b8b9503fe2bec2df85bd0b52234c0838b0f19da236c33588170f5e294c31686310b2e147c02b869114be0d4c45f823f059e074c18347af94a628c40fb88b310ee01fc036806b107a01bc05b80df01a2231c7b2849d0dde35843d78d30972b294c5188a7d03ee22cc5b088df0632230c280869114be0d4c45f8f13118e280c1f581a909422e4605b830896db037c25c4b6191be01b4035806f1bbe0dac6034b0f95f6238c047808d0b3e16a46c3863e83ff236c0ff88df0cd626ac58741ff83fe230a578c49101f521d643b807f107a02fc43483ed07ca2abc52483af06ce3a6a434ca3114fa32f23cfcd7d10ee01fc41e886905da36620ffc8db03fe235c28f87b308ea1a7c2cf879f116e28943c9479f8a3e1ecc46d86a306a6015c0ff80590d3e17ac2cf88d708ea07dc459806d00d60154037879f118e21d46ef866b102e207453e8a7f1852187c2f985010a4e0f6c1c28f67057a3dac25c48758f3e231c28f87b30d3e167c0fb88b306323e045b0479f944e147c3d98d2683ff230c47186df0cc6205c53e88d30a06147c3d9869f0b3e149c58283db10ea231a0fbc1ff0f3e237c4d58af103ed26ae47185b317e2235a445c5b31cd91e7e0ff88e303ee274c40e866311b619743ea86e302fa147c3d986a306a63a041d941ff83ee274c40e88e303fe1ae458641ff83ee274c417881d11c6237c33188db0d7a235c2d9868c83ef140447181f711ae1e7c46f888b13561af446d866310421b8c0ff88bf16170e446f041ff83fe238c3cf888b0a0207dc46b89ab0d7a236c74b8615034a2db24d5c8df11c62fc4294488b835207dc07e88e310ee01fc0be888b0ca6197446d80f10cc6207c4108a790dc6041459780b7135622ec1828307064e0d4c0f98ea7076e2b6413d8c869357222c3cf88df11c6197446d8663102e294c4d589949117238c0fb88d703fe1e7c46f888b1d2e05f42ff810700da01ac0378b0b0cb62d546ef836b132a20cc3718eaf07652d560be82cf117e0d6c1c88f510d1d2c2e0fb88d711c6222c2ff81ff020e01b402b806f00b2167c2cb8595135622ec5858439003233ac16782409617041c2468437169526ae0fb88d711c61e7c46f8bf10d7a236c33188210dc6205c52985bd0b7e05f403f883d036a0dac66189aa95b30ecc1db827b055526ae1d983b7136e09ec3a482aa91171e7c46f88d3111616a417c8afa91171e7c46f88d30b52147c0ff85010a4e0f6c43ace9719f11ffe5298b028f3f07fc0fb88d70a02238c28f806d00d601bc3d986df0d761a7c2cf852707b6392c67c41ff8a3e07fc3d988c3118e07dc46b88e303fe1404582859f16ed07fe46381f711ae140447188df03fe1af45f88b0a8c3b238c28f808f011a190c2ff8ad883ff231c0fb807f107a236c3318817103e28c452986dd15da16fc2de8f65136e1e7c5c2887483ef14040fb88df0b66149c1ed8a690352185c471810703fe1b1c17c865d0c3a196c44588b7135612cc3ff49ab811a02247ac488b836a0aa445d82cf117e0d6c42e461d890207dc46f85b314d2140429381ff0c2e1b1c17c81a901fa01b4035806f1356377c56488b71116076c30e49ab8cb203f44d588b706360c140548e9718f126ae24087b911851ffe4638af5118507fe0ff88db03ee2fac46f41ff8a0207dc46f85b30a4e29a40d480fd00da01ac03782f903fe377c56481b7035e22dc44581db11862dcc1ef840b0ab21f645298a7f10ee01fc41e836b1c9a330c4d541ff83ee237c2d98a69035207fc45b81e51ae6230a0ffc8e30cba14040468089063608640ed88c30816156454a8ecc83ef238c28f87b303ee236c35c869f03fe167c28080fd00da01ac0378ddf1592280429388b703521ffc445c51f00aa016475888c307d6231c7bf888b01c51ffe471865d0a02041c03681db03e2067c32d84810c3b03c45c88c348c37197404680890d063bd410c41ff82fa238c28f87b30d721a7c35183530b3e1974036806b06f622fc5ca83910d620ecc2f987ff0eed07de33188210dc620744ec851f0f66140430e8b5502fa07dc2a981ff0b3e1a941a9837b17aa0eca0ffc5010c36149a0fbc61d0cc62084371881f14f220744ec86610a3e1ecc30b8501011a02240be81ff1402149c0d483db0c36156474b81db097202dc08581f718292d5633188210dc6147c3d9806d00d601bc6ef8b55182605f40ff4c1380de01b40358ddf0c3a198c40e89d90a3e1ecc30b85011592280429388b70352304c30d85589827198428f808d0112076c6094b558c3a1264331881d13b230a4280887700fe20e42a98d7116aa149c30f8621077611d413c83ef1ca71bec3c14b558cc620746148d7113b214042a9883910421b8c40f8a790a3e1ecc03f883d0b3e16dc3528353001a2de4729830f02ed187633188210dc6207c36e851f0f662d542cf86a506a605f430e4b558a022d5265eccbd09353e2e15e831499f312cc67c84b89f130fac3144d7382fa11d403f883d00860aa410087370e6a1ccc53c8a150eee1ff40858d7308362cd469986250c46053c1f4825b050e394a7b7cf6f15c9141e28381870a513e1e2d086209f0b140c2d083ae9f073b3c2594f8183521f7633187dd102d3b7e76f86629eff12ec25a848f07f93df615e89d09117005c248888a9ef7095412d83b69ef3) (ReplayFast.packedGroup 6 0x238c0fb88b303fe1ebc07586b911be1b7c6018ddf0aae20b42668557105e30a441687cf03fe1b7c47180eb0d72237c35e88d70dfa147c02b80590be21ebc17c81f71166041c046808900da0c7c46184750a0228042938c7b0c3e06a41ed88d30be608642598f6705d9155e037806d00d607dc45981ff0dbe300c6ef88e30aae03aa36fc8e303fe03ac35c88df0f5e231c461861d8a022bd2266ce63116d03ae3d781ff03ee22cc036806b00de03ac2668ddf0dbe18742b288b711862b243e98a3d0faa131c5c288c68fab140407588c311be1ebc3ea8af5118d1f563d7806f00da01ac2668ddf01d61b7c30e81ff0aca22dc56487d50eae06d417c851f00b23dfc05b8aa28dbf01bc036806b099a377c07588df0f5e07fc17c81f71166235c37e86df10572bc43d9c2bd016e0dac74a46df81d6237c36f88d68dfb07fc0fb88b3098e1b7e46388c30c37120c62b44cd8f5e07fc0fb88b31806231c46184a589062ba2075c1ff11c6129436f86fd0cba041c32d81f71166022c044806b01d61334799811c81d707fc47184a50dbe0be434f86fd0cba041c32d80eb0d02189c76044a583fe238c17c86a306a61bf432e81070cb61ebc0fb88b300da01ac03788d70c36377c3d984a50d0a0c7c41547b380de01b403588d70c36377c0ff88e305f21a8c1a987af0cba1ecc415c8b7036a396c3ba87fd185d1ece47181ff0dfa1974083865b03ee22cc045808900d60c7c799811a8c371bf447181ff0cba041c32d84810f5e07dc459831d1806231c46183eb0c360c140d48a391b15186e0ff81f71166238c32e88c308ea300c46383eb05f20c7437e81070cb6120434f86a30f5e02dc17f849f0c361ea445b8c290f251ebe0ff82f90b3e1ebc4d58b388f5f07fc47186b90d7a301446f46fd83fe0be447186fd0f5e0bdc3d9859f0d4a237c2d989ab0d7a235a3d9c6fd0f5e02dc0fb88b303fe300c46388c3090639023d7c1f7116607fc37e831d05a61db6045808900d603ec08d46fd8eda07fc17c88e30d721a8c1a9869f0b3e01bc036806b1bbe0aec28f805700aa1bf41c2476d83fe238c46f87af0d7a235c2d9876c8f5f237c4d5876d80de01b40358ddf0576147c02b836b0eda22fc37ec2d503ae1bf451588b68dfb07fc0fb88b3011a0224036831f0df91db61b582bb03fe07dc459808d011201b475a882d0ea2221c17288b703520c7c10c819f03e1155e35c86bd11be265c46b44a5894a2e62176cda30b2d07fe2ab87af0a3e015c176876d071e0e4445f81ff11760dec65182cf06021e7e0cb81d283ff238c0ff87af0d76235c17688b70552236c331881d0e6a06d474e476d85da22dc46d85570cc620544d1881714fe07dc459808b011201b4035806f0eda377c15e81b5062626fc174476d91c607fc3d788db0cc6208437186bb11ae0bb445b82a907620d4c2ab88171462147c0fb88b300ae338c05b80df16f90bb63d788db0aae198c40a89a3102e29f43cf88bf1056076c17683111e020aec50e88bb03520dec18042ed8f3e22fc2ab87af05da22ec1bd82cf0eda0c02176c8e303fe1ebc1ca882b03b6236c2ab8663102a268c40e8c29102e29fc35d88d70a3e1ecc0fb88b310ee022c044807f107a0af418a80ed023602dc17682e706a60da41d38d1515361a92415c79f117e155c46d8663102e29f428f808d011201b4035805700de08640d48a1d10920e3c3b68ddf03ae20ac52482d519651db60d488db0f5e198c40b8a7d0a3e1ecc3b64a1d8f5e147c3d98649057a14a429888ba90eb0dec3524849811202342ab821903521e7c45f87af11b6198c40a89a3102e29fc53e851f0f6607dc459808b062603b408d80b705d222ec3b6c37b0ed91e7e3d788db0aae198c40a89a3102e29fc53e851f0f6607dc459808d011602241c882c506220c4c0ed80ed0432046c0d48b1b11760bfc3b6cb170d49155e46d88e303fe1ebc33188151346205c53f86bb11ae147c3d981f711660234044806d00d601bc2ab88bf058a0e4418881db0eda22dc18c8ddf163606a410e81ff11c61ebc35d851f0acd1db641086e3103a30a443b807f107a389c0f0835306ae0d643528d151771155e19488db11c607fc3d78663103a1cd461486bb11ae147c3d981f7116621dc03f855711760c641bd88b70d4a0aa42cf86250bde11cc3b686fb03ca1b9c02382008edb238c0ff87af0d76235c15488210dc6207439a868b00fe20f41ca81e10762053442483758eda0dd22abc557118e0af447181ff0f5e236c331881714fe35f416d832303e6207456986bb11ae07dc03f883d0f3e21d42da85b7136e1ba40228a1d1185155e47181ff0f5e0b6c19181f3057a236c3318815134620745698c29102e29fc53e86bb11ae147c3d981f7116621dc03f8b0f06a629247b58af10aae230c23a8e9316c2149420e8b95978e0112578c08b011201ac25a8af102392c3e3d788e303fe236c331881714fa1aec28f87b300ae0164352859f0bd62c3c5b0c7af103a30a440b8a7d11c607fc35d88d70a3e1ecc0fb88b30226230c23a861f0be63d9c76784b8961f015c0ff88e30f5e1aec02c851f0f661a942f581f71166041c58786a90d563d9c25984b50cb6034c16a834105fa0f2c2ce4b0f8a3e1ebc3d986a5161e19642468b9d06952c3e3d7851f0b3e1ecc7c147af83fe1ebc30b86c68f5f))))) (q (q (q (ReplayFast.packedGroup 6 0x20ae15e80f1018a05f44e88b530209206602a80110026003c40d47f99e8a258a3f9c28d04411e3e0d48a688edb0a64044c05501110bbe28c82ee8c1f16b458a460d80aa054c03344f58c1a01ec30744f189e2018c27a45378c923c22251c023155d109601b8a2c879b171c66242f9806a3552177c4251e510ba62818f2683ff021c4c741a58a363c92067c65d019d041e28a8d3c81d714dc79c40a9832e3772047c0d30169023602a8a84811300446bd406f952e2f4a02ac055118501b6240849a80d73af43e8405986d62f4a02ac05911b601540ff8f4f0ed901664718663103a27640d2840b00d602a402c855880d7198c40e89d901d6233c02a808d03fe023c0d2863f0ac22daa02cc05503fe0224083806d00d601bc02c850911a6261c2cb8d311ede0fea0d2cb5900a902a605488df00aa07fc047808d0cc6205c40e8a5313b2297c45f81a516b21902054c05503fe02241ed80eb119e308446d88e316ee2d3c7ae88c680ff1a941a98a4880ab0154471405785aa196a02ac0550112041c036806b00ae01bc02c82e911a60bbc46d82f90cba01fc1fd8019079a0f2c32d859b04820d1c7a9407f9d2e03ac467808907ee015417788db00fe237c32e88d700de11d41ed810700da01ac32d8b4b0576377c1b58e2b01d6233c17c81070f1a1e5453f873905ca0b9c0d480b70a8a12d42b184c7015222da177c8d708ea02241ed840b18790ba646b8475187e022203fc2f91675015646b82e900fe015c02c85ed10320be402b805900fe17b407588cf011214ec083805511c6197434086830d460bbc1fb84a30cb62d2c3c7838485df022407588cf0a76041c02b805500b20fec17783cd070a196c19a86b28edb03ac467808f011a28d22c4c4751cd1155e2d789b885d3236c23a807f11a6167c081c5f51cd1028e3a784ca8113022407588cf020e150c2cf81ff00fe235c469808b88ea17d42c4408981d6233c08380a311b60be42af8563116e238c32e8089011615240e3806d00d601bc6988f731885022e46b84750b3e01fc4698ce1177e155a044c0a311b603ac467855f11c6041c036805700de0164044854900fe17b430889c6811303ac467855f11ae158c45b840b020e14f44388089140e338446985970be631aa044c0eb119e102c2af88d70ac622dc471865d00de01b40358bb3020614f402b81d1002a21c423a81070116022402a878b0836010c45982e90fbe1c8c26280ed1a62196c24680e9023619fc08e42e9881611d43c5841b0ff2041c67088d30b2e17cc6f386228207041c5ff40a381d6233c083876d11ae028c4cf8a0719c2234c2a4807f81d6233c2cf85cf00fd028e205876d11ae11d407588cf0cc215bc0e68663103a2b4c20d8ef711a614f40d4806f00da01ac6ef8663103e1b7440b8a7f0cc2292415e835305d2028c1b588de814703ac4678deb1196139427e80a3020622ca3b6c40b01d6233c08386170ac207fc45b8549035219ac0f28877107a207440a873513b2268c2ac855b0c9214242868d9d0bfa38a43f942a18086079450c41ff81d6233c2cf85d900fd02b60218a4f178102a64598043174501fe03f88de814703ac46781070a86152410784c9014501fe346882d14ea2c343b681ff015a1a3441687a710621b7441986e3148601fc07588cf038e041c036806b00de196c7b98d3080ff20ac45b88c7020e21dc03f883d01520d4c32d848110920c1418e88b302fa2cd424e849b09fa0a8415280c3088a26e2424c48113ae231a054c10700aa0c04183831d01ca02a432d476d96022b2c57688db00de01b40358ddf015a07fc46381070ea22c245bd87d1116602dc1ed884918d201bc036806b1bbe12543b680eb119e041c045808900d603ec1b582bd023a0b9433f81a90a8d2126036806b00de34c224bc4970cb502b60568afa8f030d8474a40ad857607fc463806d00d601bc3c08015002e029c16b80ad05a622fc6ef83610d2620b43a8884915f222ca424c0eb119e041c045808900ae046c08e831f0cfe07444fd478181d6233c3c088b710920b3c45f868d10661b8c45d855f135522ee42482cf117e1a3441986e30f0222dc45d89ab91ae0d6c71348bb8ca62d544598f4f0e9d212642488b303fe231c037806d00d6377c15d8ed4909301bc036806b1bbe265441687a703fe015407487811766231c07588cf020e022c044876d1092047433f8da70a8d212603580fa8edb0154074876c8f0301bc036806b1056377c07588cf0ac60aec0ff88c706d6265441687510f020c7c76a88b28f030aec0468089193e088a0ffc8e301d6233c57688db05f221240ff8e9709720fdc037806d00d620ac6ef8563020e0234044865d0cb622ec3c081f105ae087445f81a9141a2a444ca48bb81d6233c04680890382067c10e484995da236c0ff8f311056041c02a80e311c612440538b48905703ac4678563011a022436f4803857a199c40b8a7f18751f5606f87af86320c123c7c2d718dd1b7e0e68b2285db0d8434741ff95f622dc46181ff1166010c20582ed11ae11d43c786de8dfb0af4372cec30fc10bb607588cf0abe230c20581ff1166010c047808d02fa238c35e86430be62fbc2a987df14f20bb236fc4750aaf1ff43c944cd8dca200a176c0f1021107fe17c806d00d601bc60184c71056377a0fbc8290ff503ae036806b00de) (q (ReplayFast.packedGroup 6 0x82c18080e91a193e7e4bb897b128a3bdc4b84d0d899204847cf8f991a1a35144b74f9f9246248448f8aef12393e7615e89a69f3700641fd844d08a600fc2354f998eb6205c3318f7d11ed3e5e26c8f95891a0ffa7c9c37f00cd3e4622983fa9f1b04dc0af834e8323018c009800f02ae199c40b8a530322297c28787b683230e74009800f02c6199c40b8a531462055c030814500c600bc3bf876f0ca6143c1a7838f0486280c7c684e710461f44333881714622dec241881514ce268c52986910d1a2b1c1b684490de61bbc386819100060eec7c7cb3101913e3621c8c4516953e0e4c983109f0311742ca4f7380ce10bc62b4b0d859e165c2e58c3f02db2ecc58640ab82da02ac07d4f6f8a0639527b5c40b0906105450a87069ecf0494673804c9343268441c4c51892631427acc397131d3d4e3f287d883c7078c766c5fb0aa9280e0088ecc9167142445948c387d629f451885ab140636d425088c30935365e1c08d9690ab0b3c42a4e4b9c960c1a71fce3f09713d462728c790d3e296c7a7c15515c93ce6320863b0512097c2b082b29e67193c62b8c3f07253cc603b80790c213ca62b08bee9e4f0b345d54f258cae0c12791c1c113f528961548a2495a330a4569861f15a21052790c1c9061138860bd817d1c41289651285ee9e3f1aec6e64e61983616847304f1d86c20bb478ace33065d2136303884c9e1f0d8465d4f0d82fa0dac4cb8ad8915f12dc45780e29e1310dc2ca4eff86d60eca77ac28d0c813b36007801310213b0e321863b04d60aca75ec7290de53ade21b8b549d630d6c2d18ea78552323a74dc6c70d6529be5378db080fb0d6c03e8de0856b088410f826705693a5e49e89450db224fa50cc04314313a4e0e383049cdb073c65e85489cc701342648120855f180c157863e9c970b4c16888109c3f3a1470f4e4189062e8234ec69d1c81391e06d83029c830c0c06d8a7a9c4f18dc31882729bcf379c26d4e1b891a2b946f3c4d9026e10bc0334ddd8eba1c0c2858c089ba315ac3a74a8187622a041724ccb86fa332a6e6cae31b3a36ce350869f09da28126d8c2a91a6536be0df83009b471a8c34f8d9d8bbe281211dc23b0021277e4ef8b1a9b330e041834d878a12304a686c665102a268c78044a7894e0e041c18d0c894f19641838d73094e296c3524d7b869e05bc0a14d738cb203841834d558c221ada6a2c2bd101134f63528d2786fe0df40334d178d461a7c1bf8a5a9a1b19540338a5b1a19345635d8cf915c6343e1be8c4e9a1306a45244d07988a165a67cc6bb19112f2e1808bcb060d2e2e12d8b8a999f095c6a24ccd84660d22662c3451645015602a8f148a1f01542874cbd80aa3c7264fc0551e45322602a8f0e990f015478f400980aa0022502c0551409296e02a8a5a990701546d84c7f80aa333254cc0551531298e02a8a62874301541d04c7980aa36ba637c055190531ae02a8d0e95bf015456f4c6980aa342262dc0551a2d315e02a8d0680230154008400f80aa003a009c0550025313e02a8c7e8bd301542f44c4380aa322261fc055199d2bfe02a8afe95c701545714a7b80aa29ea4e1c055138527be02a89ee93fb01544fe404b80aa012a4f9c05513e5019e02a8066937b01544de499b80aa266a4e0c055138130f61a7834902de316a617c1b71402096c1724c2180aa139c2718066982b037c0ad815d1c32196425a4c13857e262258cc5031631301e28a85171025301602a8a050d42300e137830697ff01540098dcc97e31b344db82c102592fbe02a81cd1cca151c22d8f1c97ab281c4d18b570c920c525e3cbd713b60c4a5d9c0551e412e8e0b1838a973b09c41378308804f009c75a4b9980aa266c2cb4b9380aa124c03389c3085613625c2c05506fe0df419c8067138610bc26e4b7d80aa004c6e84b6b9c3613125b0c2a91a6623e418e83b106a6053446e88a910de14040f28b61126a0b3c789830112a606a40fe87310e5e29f450389a3140214ac2ac83110b6a16dc1dd85370de52d8628083b1029a34741ab875f185227642aa85f91c12263c31285b5136d2d6602a800f0026313a5aac59b0b2a0a541204b4f80aa004400780130f6d2ce62ca8b390b312d2e32786ad0b292d261c88c08967701542ff8d070b321ac459cc51b16470a4c1204b1780aa13a42758a0519992c5602a8f0d0d3d10ce0b08302825300642198242814326dc36680bd02520282587c2d705aa202a46dc16d11b52c3609b834e960308dc2cb4afb82de136a57ac1e517252bc6284857895d30db415383b088e311c41f48414906b1bbc37986fb0e5220d475b4acb83721b5439541918a6e0c44189876b012606444d94aaf8c0a1aba551c82d0f4e1f4254dc171016911b62cf846d0c752a4607a8070950b2c0c41787e913ee27d4614882d0f9e16a428186290b5618841f28277131e1df42104a4f87d62b02521c2c5143928e61628912946b113c21d4a2d89062876746868c937f24b40da88fe935b244c1ad8efa935705c41ce499f89c213640ab814091c7018427c48df926216cc49648db8156050246bc8e71616244a469cac71235233e48f891718722452465c055001e391a463ceff123d230e24281af135922fe1c484e109b2055c45dc45909f122de1f28c08916736cc5eb4877818a2d32424c39b06aa24d241ec29b0c21) (ReplayFast.packedGroup 6 0x403e80784e096831a445a0882ca0bb18544b44a11846a004428d8a10a0b724d482cc92320af0d54824505586c22fec719832c87570eac49a897b124623e41aa8ea88757415447489330756244a82ac35b0d2240fc5298f991241414e6c186af0c9e194c5a58fd709aa0e744d59051816a01c26f4c93512f637a4487504f94be24b25a0c75d14ea19944998b411219412e22c904b08053bd614d8ef4a097123438b904b07f941363488970a097005c127427f84fe25fa824c93512ee34bc4875047823a0c8267aca2719e9411680d848d0416410400b90438796093a820c20b08b20ff27f4d03f12ce24cc4b7897b0b523fa44e98cf6a07f198c40b8a530d223aa447c424f849e138281ec07902de40ee5c684e0a0732814619503792963d744b35029903a198c3e88950a037082c808c45908053fde162877a9a1b254c7ae897a84ff1a3441687cf19f5093e0ab816f0281082e1058d0d049e3fdc299853f04fe0fdc8088fd713aa386c5728075046e0ce42cb82730c5e184a808c48d1c362b9411b83430b2e1ab455b427f849e3434816827e87472ecc18343938b2a166432a834509bd09fe26c84dd0caa0d142cd424fa0223f7c68683930a66082c1ed83f7091a3f5c5728d45024e05043db814500c2055459186a50b2e206c1d185f31a8a2034017877f0ede0e3c2ff86ad0036196c20582bb08ea10543c6878b18921d9c50387fd06660cbc2ad861f04fe093c37d85b90ddd404668683930a66082c62884009a8b12544cc800e9a3705bc038849509b510068168d4507f50e4e1058d0d08023f7c1ce8d0d05360e4c68d48a392ce24842958a7d1f3110061c48fd31a363fcc1c488a30026137c20086551a8b01945aa4d1b8536346c59c4d0da0223514352837d06fe019c2268d0c9a8b082c8088d45091a40326a2c20b1fee14fc8089029203635142af8563205a3d2c7f9801310322df4407801b1ca33fe415485f50b4639426a2c20b1fee14fc80890291a8940364ea900c9a8b14fc6a2502980f60a4c1468fe3171a3d2c26f8073067204dc1fa90289e9712547a550359eba208a6a2d01b07b627548058ff309b213740098bff0902196419c8823101e198c40b8ad5016e0c1c6a28dde9e1f24cc4b7897b12ea3c3c49050338cca25f25e6c2d31799285e4be8947122223ec20586670086285a20cc93f12121064479503192e625fc4a38f4512f13c7615f8f1ca04f25bc813897aa05f25fc4b9897d15de25e2816c44d07960fea815c93312420afc197502984e6019a813c9431e8a25d220cc40b08312a7e616893690872a7c4215025925e168c498502392e6168c4bc502180e60e7280fc4810926125440d880f1046160c00d501d90462914409501b80f22e347e94bb7857e2eda80cc955126e25cc492897d057e405e284877aa02b247c48a8f451239404e0ee8936a023082c8088493092a3f8c038839ca023136c26c816f201f2ef45c6500d89b2402e5c683cb00e9397e4bf8e5f12f126fe4df8912a0133fb425a500786320c0a802c45308f53fde7fb9003891a3fee38b84d89fef3fdc1058ffaa003124c26c4fff856619027fec81b1026203c3e3866313c233da7fdc3891fa63fcc00983fe9ff307944da4ff78712082c7f184d89feb19b432d4ff389b23fc6249849500e9228e009800f114610027f7c96b12e62cdc4bc4fed814a3f3a7f5c5271caa274c7cd8fe9905e3ad27d5c95112f6120c7d54fe3892612540394fd192fe33fc67d87911d6933ee67d897e9f47018c032838a8417082c7d18fdf00223f447f14fdd8a2e14fc7ee4fe384163e8c2468fe29fcf0dac48d4fe5838609ca7f1cb8d09b13f864978fc9921231dc6974f9f805223fa555cf9f1f9224c44ba891f0cc636445554fdf82de2b927ecccaf1fb225a27e8c51b1fad3e8e10580191fa23e8c28b853f1fba004409e84dd171a10bc1fd4fdd85aa0a5c11c81a69fb70e641cd80109fb325c42d089769fa3082c7e84fd785360a4c2cb4fd59222269c4be4fd180320ffc1fd85170a7e018c2268fd11fa705bc26e4fd1802a004404681410526137c32c81a69f9f054c0a04fcd80c20912590cb21128d3f2e15f8aaa9f933f2433189431e8a25ba7e4c817103a1d9c4ec8fc71556249c670892e9f8f247467089149f8b067c32d420b84163f0e03d807907393f0628485549f7f24c448f8da111e93ef6241894e9f37120c494420b80f60b541058f9b15ca0d147de85170a7e15847d64fbd80323e5e1fe844d1f2d3eee4a3891112e625fc4b588fb081633dc0f280f117aa1f2a7d4c97d148a25527cdc20b1f5218147cd4fb98ac63eb26d7c31b1b5d3ede18d83009cbf251c4b98cfb1cbe31ea7dac2b704e53ece2ad840b127d3ec60788d039a0623ca7d7c40b128134e62808d389f5b07bc0d34fab92ea25bc2c189508417082c7d4c07b00f20e927d3c6c50d3d3e9676a88f09f430c04183831901c9082e16a807b00323e84105865d1f4a145c29f85630cb607bc24681a707f60d1422684dc9f4b3e84105865d05aa3e8c24684d90cb6109c79f4fa380320ffa7d0cd0d084e34f2686c4dd06721a92105c2d50ace145c29f820b15ca0fe41a28339026e15bc0d38067040e09ca105c56700f214fc28b82d5003200541c783fb0ade018c22681a509b213742408345067203ec0d381db0412))) (q (ReplayFast.packedGroup 6 0x433e2058b56a19736e449450b98416432c85c50cd97fe00445228822a1971944359805b0d8d432632c8d0b1fc5431e85383aaa18b018409a80730481430e499890d1cd625d2829c663102e294c82950c1985a24a285fd02d080242c400850bd971a01ec0308135048a069c80550bba13a1ad285cd02d09b13af675e81b8a16f0aa448350b5858a1daa859c14109b942c62ca82950b3530364b585011819317611890b100e5289e5138c5ca16307ac0d34c5d801e3172857c60b212601ca62ec81900221f1c62e801aa15b06f40d350ab80ee184c82050a992622fec48f50a78c1608c42cb50a5827601c2851c6b7213a1362850c1c90601427e181820f060d42762338b8ca137098c183509986c20cc2849c51b0476165a842c51b046a166a820c1310276410403349e193c22882820cd8300e1406e7f683069fbb1eec3db88131f2b0e444d34ef587220cca51cc2bd14713b767ca8de8898313042ac488f824a223c76e812099f725ac4b9897f19f61e445814de98e2e0ff422c84d888cb06d449143ab801e05021cfc935072237a219ac969128a25ec2058a2884ff413c3488b0318ed082e1058459073e0eac7ee849307960f3c844903d04fe14fc1fb9041066a0e9484b8bb306fa337219ac4932126019a13fc39f1fba42241e783cb0756082c1ed901b09ca0cd47ec904104fd0cd61cf83ab1fba124c1e7820b20363084844903d07920f2c23283a50aca0a3477a8ff51f320cd2232c399119627c42328012a083124c32e90849fbb0eac1cf820b08b2228c7ee90410a6614fc2b18e11091a308484c90809fbb082c22c83ab11460e7c82085330a7e158c708848d184240f484c83a5073e082c22c8fdd208142661cc865d056e0cd432d50919a7220b441787cf0fd2149c4b18cfd12c93e661678f989147157c1fe43ab873e082c22c83ab09260f2c1e49089207a228c29f909113860df463c90970026426423f86c50d5611aa84cc3ab073e124c844903d114614fc105909113860df484b8b750749425e149828d04e5425627c9093826e1382848c8a3041611641d583cb07ee423e249908d89c2422e0ab84f89147228c2b35089879e0f2c249907d0b35421e29389d314fa20bc3fd862112ee2c0c4b648a387560f3c1e5839f0416406c610906f1145421627083430cb5228e105901b18420eac1ed839f07960f2427384b109561394249903d11461b0477a83a49147124c00b838f119605fc07d863909c215b469c8345067209cc0d4821103920474451905da0ba29b430a882d11a541be11b859aa0c711ac00948cb87320e6c009860508d50eae1cf820b08b2418c2728c210756232c81d90410a6642048174c0d92d625e4606897ea07715841fe48cb919615ba802d03d07493f7603d8fdd13d201ca7eac925057a3f52465c20b20c613941cf90410a7e14cc1d58c21091a1b0477a83a50cbe01e409e88cb20753bd603d90051de941463e3861510253e6616a81d49423195c28d9050919708dc32d85970c5e0cd21d5c20b20c6308427284b109ce0eac1cf8459071e0e641cd817f208214fc1d18f990ac211fc01f90851422200400788cb1bbe2064409803920dd421681390838cc6205c40e8a5313b2419c5638fc69f3315bc1cf820b0756418c1cd9041009a139c0bf84b108b214fc1d18323024a1394610848d071e420c490897b17f23e62841c38f0cca20544d1908312463df447c5083873e199440b8a53073207bc29f8533071e40fc1a990852106401431c846120fa09ca842cac7161d420e1c7865b0d521ab479c81a7069e04fc3dd8f9d101520063048800a0df0dac08e906e87470b3c1d150819fae08dc2cb859b20ff10d4309507d868a138283dc191103141e64e1837d208b1b1463c4bbd93860df463c43418b4600aa19ac341066a09ca424c6a90cb50eae2558ada873f0e7c5de90450a663f5c29f820b08b2093c1d5855f0ac6384432e804d091a12c425584e51842196c15d906d071e0e744d58387056e05ac139811d044a41cc83b90551092412283bc93111fe23a44e7907594ee36c2839c9ad124541b632e906ca0e324cc5fd8920a0a7297c83043ab84162ef412790450a663f5c83184b1095613948299071042f0e3c1ce89ab075605ac08e8217023d41c65de90450a663f5c1c7804d07560c8c4d58120a0df3aa4781505384162ef41279063184213942589045091a14cc7eb906f073a1b1c82186ad20a541be8228533177a3f5c29f85ff0b2e098c183865320db410c1ce424f8926093a821c65b19e20b4c038424f802e10dc1275025a0da40943464bbd84162ef400b8493208541b65fd906b923e1b6c48e506592a224cc4b7892109061f4428482bf1c61403e0b08163060d2ef61cf820b20c6139c822848d0a6640f45de90650cba196c620900ea0cb082c61084e509624114246853f20ca15ba787c96f12f6250c4ba8f0f191631ea834c0f111d13f1e7e3891ea0cf25c44a28ce112ed419681e838f073a4194149828d0ca609cc1a98387060a0c6481f893312de250c4ba88f708160b145e3c0f1178d4196363839d05361aba5dec20b208a14cc831848d207a14fc8328bbd20092d065a08de8a0cb308427284e7091a40f41ce807b05360a4c1468b8d0c8209cc27086a9070e22ac0a0506395b6082a830c9291f36291282fc1a700e5) (q (ReplayFast.packedGroup 6 0x2c40ce855f21e2100424684e51ea20fe433c84b521ca266468884daa1e306742b1855f016243be23e897ea1db294c85f50e5891a13645728b8d00f23fb282ccb6f11f9350624684d88f8742c44cc8bc488fb24dc4bc8e6b122110060ce855f0a6602c456d84010ac63502058c0b1033a1ae4637869f0d42116423e89c304da14cc70840b18f8602c479dc48d1bd126fe49689bf1262237c4898f3b14d13ed686c890a9dbb39ac4834b41927e3fe448040b1833a1f0c32e848d0a66196c2b1855f0a7e082c5a083871dba30847da838720b20b6405884e0a0b3068c13982b7051e1ada7dac6b7213a182c2c88fb49dbb067432e87c3091a14cc2af85630cb6082c5a083db21d20aec24684b5016e416449389351262244c205847506d63b7282cd059016e0aec1ad90e51216247c173874d21d7268c5b750e98cf21aca873c00f00220b62872c35b016e0aec8398d2f1202102c23a8edd9b9e0b9a5a0c8ab05a21eec3db801b1cd6206a3e1c7c307fd224e4818893122d1f0e1ed819d0abe19742998adb205a14fc70887c30cb6158c24a8b4121c2120476e50e1924e24a485c89309dbb3b7424d89531f47253c73589029dbb1ea43d38ad3105a437486f4b4180c63e8c555c30706020c7407247c38cb213620cec19d0f86139456d47c38f86067476e853f1556158456d84b1168224cc486897b21b3297c4168fdd8eba2dba725ca5321b92d06331881714a63f744bf4aab8f8625f43e1819d1dba14fc1ed8adb0962198c40b881d14a62b4c86f8ba51c9643723e1c19d1dba2b6c01f84b1091a116429f853307b64364499897b0f8615841ad839116811f0e4a1840b12f615bc23f897508ea10543c6878b15a6294c50387c320e2338427e896f100205f455587af11ed43660ce8edd15b612c429f90d90ac24382871c945157625c2870c39f0cc6205c5298fdd974a4374183830905a63f7286cc20b033a3b7456d84b10a7e0f6c2b786c70cc6205c40e881514a62b4c4d190d921be1acc329830721b9437e4bb8c2512894376348835b06d6244a86cc35321b20e1a86dd0bf20cd436635986530f5e1a4449a88f916cb0b145b250d39546297a85fc6910d1a31dc2d18a5f126106760ce897d033a3b7485f869f0d4a434c1fc8a050d8a158480950d387b6432e7ae8954a18f102c8698668a17f06746894d41926e25cc4888d55058a07946a050af89ba42bc0a050b38fa22532857c49509b1344e689897ca15724440f2897d12e6198c284881d13b22c827d4cd551f51417e497892719c224c26aac48312a908ee11d82069a272a7c4bf4d11a1563fb2200d02d07f610042ca90b100c6005485980790c2531060aa8c409557194c16882d3208601cc86342078b2e1db482f8612833b081c3528b77033a2aac26d84d9089a281451c812706a60f6c6aa8663102e1d9c6898d11124e3bdc4984eb9927e352c7154e5782560cc2555c19d133215c476e82070d4a0d4c34f8b770a66147c1ed84db09b2049c0aa844d00ce281412490a704c60eac5cc813b0d4e01c432d8185057615bc0f98aab1aab24cc4a1897508ea102c1c884150f1a1d9c8154aab8cd6205c3b38aab1262247c1c88bb6955719ac40e8ad3155630944934aab902e207453f876715a62aac17281bb0e4a1cec1404aab984a2452192c04b064a0862541cd2f1219067610386a50416194424a819d15063ab4550c6b7213a1372541c48d0ca23b74299820b020242fa0cecedd040e123424a865909021a941a98b770a7e14cc10583db00ee35540388eb907f615bc8168c7d0b361374112819d024e2a0c499894312ea0b1423a840b0722105419587650f152a0e331881d102a2b4c5338a830f5e0c6405b821915aa010449c8aa1129d2a0e5228939150623b212ac62304aa187a103c20b155642bc6aa82070902194432c848d092a1adc2f98e5685030cc419782810459395e76e853f0a660f6c1fd856f205a018c7d181f30b3613747d08225024e28e472b886b114a23644998ef5072237743b44e579472198c40b87671cae3bd449a4e57902a299c40e89d91852205c3b38a7f1472432c56a8e0121b23bd44938913157202fc1b58f610d92395a86cca3912620e441ad832aa17311d420587d114661052103c20b15563b748578d5500ee14fc29983db09b2136c22681310276410403380710be6164485c8653034e3eb40ed820704e60d4c86a90d78cc6296440e8977128a2b4c61250d5928625d423a840b16572cac2ad50b99556082c8578e9a9aab01dc03c8b8d09b219446aa50af80f2082c02d865109b2136c2268b8d0bfe4102787c00f026a429c0334aaba172082c5558f0f215d287e33184750816287a857c48d13321b1c857800f0c161ad2857d0af218f2ffc5a78c2d103142f650d884a9e1f42e42468aab13323b7429f853315ca17fc2cb9093218a431c6354aab9dba42e4246853f04162b940938fed096a42f485186530ade133c3d78387060e28e45558f0f0cc6207461489d920ce0e44497892718f624c285ecedd2172082c85e50d3903a27645ab50d18646046a7eec2bb06460b447ee50bd8ac2123457281270a7e14cc26c90a3171a42ec329807b03de42f46358141002a091c713835321a219ac52c8817126a1d9c1628d10a1a324cc4b78943121a0b14284840b07222d5c19787450fc1) (ReplayFast.packedGroup 6 0x43fe57590dca18f197c619501d924225ec499836120a10cd60ed835320a2198c52b8334a0370b541198350a003370416a880f10261eec7fac80d0a12431a7e8c5091d19081e10383cb20013ab6756901a943324fc4848a1911e52ca659488ec9f730e444964f999fa224da7cbc917036a240a57bc94315ee2542666cbb306910ffe7ae894e8477004c0f6829c840b08bc1028272840f081c1ff84010476333426c84db201a43f44f28b8d067e09b403d8de90a663ee2741c5a11f5d3706299865a9a17197435e8c60999b08ec1ff84010416403487e82d519992d6e2fd89b88477081c1ff840104162d6c4ea84d909b6379c4f2813d04da08ec32e86b30d6e16347fa423b889a228c21a88110a3608ea5adc20707fe10041c4820b161e2d6c35289d509b6379c405807300e200e403a881b026e08dc1a48aa70576194c30986b31d0619e433d8f2f01c61fd425a8ed5104532962cd83470cb52d6e103855f1f2d2c3e16a8ca4944f0b5c19d807316b512be16a84ae840f37041ff840104160f6c4ea84d909b6379c80e844d086a04f411b8b0f1a1640ec103834905aa204c0398a26840f08dc09e89d513ca09b47cc82070a3620427ccc13d1e32289c5ff4d0b961e0e246e0840107fe379c11b84db027a136421a820b07b615a46858349154e3e64856c62f04e5342e4ea89e504da278428d8c5b1a1600424f0c81310161f1c3dd8665036a27823f7c5ff0fdd2c3e1c48dc1203a10041ff8de7046e275410585330a7e165c2f990ff215a0d2413982d5161e0a7c409881b101a19941b5840b103a205441089d914ce1b8c2ad8cc7061e0ec2856c1f309b210d426d813d1bce08dc2cb876d0be609244ea835313ca31748568bff1bbe00bc4068665103a20542058a4913b2299c663855301e61b2287fc4011b820ffc6f382370a66165c29f90ff04e618bc14782b6a1ff370420083ff09b210d426d813d1bce08dc29985970eda14fc80e89d506a627943f1881314b2206a0f5c1eb05393e5e1ff8de89b8337047cb505192de25ec22989669b8314cc29f90511b82158420083ff05aa136487e8b8d046601ec7d650fd89b2136c226813700cd344616a82330fc60d240ed83531a2243ee3328a75124a43c6721897e9b8310041ff90510712082c26c84db026e14cc16a81850a7e147c1ed844d171a019c03d824904661f8c7d6834903b607cc1a9837d1a22199440e881515a627644d18fc71f160af45248033062206ec3928dc1072a1bea688c96f12ea34444bd505187fe4034200501d87fe10046f38ffd86fa1a92722c98f1977122c7224a1792de258c48e8909036a29223f1c233034d0ffe24683ff091a285c24a865508020f6c2af8563205a1f8c0d28595101a006c3dd85f31657102c23a81e516551f8e32a8a17091a14fc7088063205a158c24a8651090210041c487e30d3e1ae433c867b01d232ec09e84dc997705fc7b38aa19222251c3dc88fa9467125440847e38caa285c246853f1c220194031855f08020e241059031091a125407485630abe1964328848107b62a8435986790cf60e340bf83491ece089435b85f31f5228cc3f190149467106451990b28fc7158c2af850906d61f8c4a0890b0f7223d23f1c5a30fc632ea7d4d0df1552419a50bc48d142e0ffa102c20505391196232890e95872b0c42b4a17942e12342644eb986d632ea50bc495091a12041ed901d091a285c816840107b6069475c8fa9091a40b48784eb9a04e32ae3318817146242cc7ae8ad5929e3bdc49c4a17891a0e2424a83fb00c603a424083db142e204c01c8823101600ec0388ad5018a05fc08e87f4942f1234200838907f6018c816853f07b632ac5bb8561009a123424a80e909ba04f40bf80fb023a285a655c48d205a10040d286a50cb2194432a820b07b63e9c87d81a703b61adc2f990d50cc6207456989d91f823ae2605c96d18162422257c23f06a10e26200820b059e0e242578459096230845d98cab074512be1c4848d080212bc6f482cf0a6614fc1fc865b0cea327a257c40107120f6c7fe84af21fa1c5c7a582cf0ada440469c90ff035206fc82850ffa1fe15b2880c2cf034a204c3e385010c2a06a487fc7af099d43f629f90f987f20e8a7fec389091a12d406c80e1080221d410583db21f23ff422684d89ffb0b3c5d98067069208cc11b8ffca1f343e424682cf0a6614fc1fc8c6b17660d241198237201943e62b382cf07f22ecc0338349046e08cc409880d1036006c40784750bea168c734438995b60e2280fc30702260c02596c01b1dee203a1c4c38907fd2a8609e8aa088a72cb467b43898802082c1c48f4b10ea0b3c299853f08a6157c2b18e1100c62aac80f90d72061407e43a82cf07b6197432d90f7203e43ec87c81a6a1f70cfc55050f983de342c35b50f78b360cfc26e4be797ce32ea87ac97f12f224444b9902321e717d475344538802082c1c483db08a63ea4878c20b09b2194402d4f738bfe3dca229c40110ea14cc10583891e96114c81790d7834a01d4866c5952162184a229c40104160e247a588750ade14fc16783fb00c63e841a984530a660f6c01f90cd21ae409a866c8012162069479dc82300e2120c8664d11997620b45df89b487130b3c2268389176614fc1a48a6b074604fc30682370466402a200c401033a3cea200c3ff033b)))) (q (q (ReplayFast.packedGroup 6 0x89410a886b11b225444a190d5081611d424189dd16d508568308663102e1d9c77a4167879a081c1fd89c3068e067424985330ca6059c4c389b104c627320b3c3cd0ca60d1c0ce820b040e02c41fd84eb0796124c27088db002e05040b3833d0ade132403b80791386006429f83db048e184435a869b1f4209cc0748215023a32ac4a8893311ee24841c8882a867b0f6c19a86bb0d6a17cc19e43cd868e067400b820707f613ac1e5849309c2050403c853301620f3486686c5001240621e6c0b1040e0fec1a3819d0a7e00641e589c3002e13ac24984e1028201dc32f88bb079a26c413186a0917714fc299824708b2431c81c8e270011228e02690d08faf281480f444792a2434c499440183ca3f021fdc347033a0f2c24984e1040e055c05888ba868f14fc29980b1040e116410588a3068e3844695902d09261ae484643c980e618421a3c401040e270c1be824911461a2c3eb853f0a66147c058845904160f6c81683fb08fe41bc1dc84930792138409e8bd50576194c1a386b704e617cc14f82cf06522b0456683ff088e23644ee90d487ff0ffc4ba4bd586fa273467d834895830ca4560844710d6229446c8951128625bc490850908ea188c3fe87fb0f4e1d443ae8bbf019635f47278ca71b51111e3318817103a20845188a7f0fca30a44ec86e3217a18843118e0b088e2cac52284a10c8e15545ea814f02960eda5eac6f700a61d0c3f6879d1cce17142108580965711d449c4ac191aa219c4508975129e247c3348817103a205453f89d9134635f46538e4f1b29228e29f85330162081c22c88a30ac63844026902d092613840ab813d00ce422c1be817f18f219e433d8f2f1aaa2a82554cbb3059e2aaa451c7d7040e41e4058820708b2082c1ed88a300ce04dc0b186330696196416a82d709c2402c21b8435047a3cea4f0cbff002240d2451c2070162116447147d78a7e02c41038459205a0fec24983c909c2055c09e806708020df463c86350c5a33ec71344018162081c22c902d211e0fea1e7c1e512050e26563891c867b0cf43ec89d9146240a219ec2051576250c7ae8938840b25bc7ae894c823f3f047d940b1840e082c1ed848d0956139c2588c2109ca08141c4865d1a56016c35b867b0be6100419e80b1002e0f2c1e784e10cb615ac09388db02820aec03c807702ce184408f89b100960894131825f04c20c2410c81db0fae25144b48c1d1552437a3ebc7d71072392c3ec47d7923624b48278e3321310cf6102820708b210041c4820b0cba1adc2f9805b09ca3084258848d08320f6c38b8f3f09c2329432d833d068e3f643eb829f04e606a44518945158225a2451d0151fb21a34416875100b11f5e7ec8d39210e24f44b28ab90fae17ba200c3890416081432e86b70be6016c24683db0ac60fdc6e0840105aa0b5c00d880d16561eea27ac1c906090e2610384f507121394273848d07b6228c200801707960f3c270814100f2433472f48a3840e13d41c484e504160f6c72f8c211a2208dc4d844f5840a081c1c484e51842123422c820b0a66158c1fb847f0802289c887813f09aa04f427a8073045e0b541a4835321e913d627a803f08d6280a1c4c205040e157c2b2871709ca12c427384ab091a0f6c27083891f32013409e80ab02fe04747dd441987460b3c1308ccc871308142af8717091a1384093820708b2159479f88a309ca308425889b120de0894131826120260c1c4bf82bb20761a444138765066224da102c4190ace0e24103841909ca308425884e7091a082c1ed805b0ca6278400b8019079613842b68205028201dc19a824717aa07243d7830706a641447f48663102e294c13f839112692f5669c856d05620f6c1c3901d04e606a482e43358bfe261a102c20b0712081c22c84191c5a27841e58bd5184215b4158805b091a138432784e507b641bc09e80130c0e08bc102833505392f5630286b50c6a11aa4f0c20708b20ff420cc389040e1394610848d08b2082c1ed853307ee100420c89e11f52443c813813f0cc6205c5298bd505aa08cc5d2834897ab006c577880e93c31394610906f09aa143c74d4419840e13941fb820b071212ac200853f0a66308425884e708b20f6c02d85610ca6143c02680ab027e135409e906f02fe04744f08233034e0d240ed8353083219944bd8943121a23dc205869101e22f544134419902e20745298ad313b21064348894508164006284855893c31eec40688130fea0794332840b01e22f5440a438993c20e242b34d119842289c32b851b221a39ca1c4c9e1040e1394610848d04160f6c299853f07ee10041c48a271a22443c09f801b101e409c5778fa8944f41bc11b84d5086a406c7398a27069933ee117906293c3081c272900118420f6c4f08cfb079e0f2c8378d12a0770d6c49b49e1840e1394800845904160f6c20083892076278467d510f89c2406c73982d72015278661082372222195c28d8e73027e2782800c20709ca123410585330ac20fdc200910f222225fc800865306920d4c88ac691105a444e53a9032a22330842cd84d5203639cc16b8810a21f0fdc2b08c21091a116411982372002143c886c13f1021400680082d71b81100e2af8402a217098c2cd5109922225cc49b91079ff2276c5b75105924e2dbc4805103922224dc875c66321d62052880c11d064d) (q (ReplayFast.packedGroup 6 0x37964b68d4b0c3d364e1628bb716be026c4c94d139656187a29fc53f1a2533362708157190532ae1ad8ea6983314f42e88cbc97ff036c1844a518a16154a4c1c48d1305289e3758de493e7102c60c8cc683f7112c61081fa939b12340708e4e937704d426d484986c20afc196453b8a7602c239fc127205518e66f384dd0cb2162e2c5834e8a7f01fc2cf897d09af2bb44bf444b98422b92191cb5714a21f620f6c4ff0ac202b41c781ec85f70e6c1cc800f080107b61fd81ed121a0bec49041ed8cd22c4c40e88fd13b226ec4d340ad8c9e016a01dc03b0ac201fc0588549015a071c0f683990736275423183fe83db02c42a480ad038e073c167803b00fe0c8c5d9844b0c6a117c0f68351048611e67f184da83db2ecc21381c7027e04f419f81ec889701fc23c835104861cfc7f1844b09bd11e609f813d067e118c0f6c56103da0ffc3038073053a10ac31c8e4887ff004c5ff8b7d1fea203a191c2cf0a660d2409f81370486118c0338fe300e610ac42440ad816215240d4803b0ac201fc438853f03a2005416a847909ae0f3409b8f8d06a21aa41cd865b15ca0c8c24080fb1cc602b41ff8663102e20744ec8509101226ee15e8915219e23f226bc1d1002a21c426b83990672100415984dd0c0a118432044d785aa32ac1a8447985aa02c423c8349069e18d435481370cb6019c26b845e8a7f1584438807f04da07145058463139a10061c7839907361002231c9bb1fe510065ff8b7d1f3a377a17dcac703ca20b43ae8f008077158403f80b10a9206a42008463059e073c0e38c2113e60d4c17f82fb0a7e289c35483990736196c2408493092a3fc4406803b0f76398c3dc8f02944f0b3c1a880ab1cc6289c486894312a223dc24187b8944f198c40b8a5307fe1a44513840b1289289e40e89d9102e294c348890f0a122d5a29fc2cf067e090c7f1853e93e70b3c299813f09a6135432d86a90692090c03d8073109310441ec44638ac221c423181d118420b5466e834f0692134c42444638ac221c413681c51176289c505848d071e1aa41cc839b068e196c009834308621382200c0b10a92158403f840112f6118c0e781c7199a0d4c5d984550e7e1a444168bbf13e60e641cd82b3194a181432049f39b2601fa200c0b10a92158403f8463039e071c6668bb308aa113c39f8663103a27646c9839907360acc32085f313e61814465800f101e10043dd4d93859e15841a8813f027a1ad42f986070c0a2df40f2811e999b0b3c299813709a6019c32d8455199a0e643568ffe999b0d2435a86070485118e2b0807f10e2118c0e88c2119ba11e616a834f069204dc1cc8fdb00ce0acc30284790c81118e2b0887100fe099c13681c51176282c513838f07320e6c1a380130c0a10c43208463020d289e43889cd8692194c02d407f8162273403f85130a920cf40c98bbd1f52289c4e18deb06fe019c2178f4b21ad289e289826d2102289c6f54bbd8a26158431688710b2d064e5de869e80ff01fc4e690791f4d01fe4e6856100fe13fc32b85150a2e14d44be819310ea215427280b712aa355457e419392fa251c335881d13b22054408813f199a2494488897303c6204404888ad10e623841a8822503262d5c11dc409132101fe4e680b10a9206a419e892512e625f4284823b038a270c03f423b939a25f42b080b10a920cf44928665103a2764488887103a209b43528c791416139431a862d102225546c98e5f10e207441368a0b1022333411d4e5f877221cc470843108d6101417c855897ab0b541a8829d027a0042505c2d714150cf643a81cf138508ee0e8826710e20cf409e823a939b02c44e68e5f0a263e647d48811092a2f527d4c4931e753e6628982d5034a08fc79c842f086a165c0e280670c2604dc7eb84ae97ab0b5c09f8d1113aa13848408fd7085e10d40338bd5001d3cee21b83d90b2a11a48664f39834a08fc0d384350b2e0a643094e5f939a40ba727cc21097138ce167813f0a7e2752716c1cb1841370624984db09b204dc21580669a2304fc4ea8e7306961384610816319f7113c27c4cab826e0f32640c0b10a9127360588561139a144c50c8a23140632042898a191446280c09e8ccd095e32aa666c38f1fa932ae2a4833d90e20cf40e84c81859e15240e38c8097ab05c45ea4ca5801e2ffa640cc81092612540384c818cbe2ada5eac16101692b362418b46958319641a84a238c06288a50cc4350c0216524e6c56121550b0625984b901be133a0efc2cf091a005409f89d501b214fc27181cf074506ae1368c20832706ac16081df032526ee218807491c710c400948bb80ca238a39fcc811e710a86150897c8a7f13842278bb30a6729ac1a782930485100e368873e854324444a382a111f502b64a8890d1286248447b82bd03ca02b21ffc90903ca28621fdc90f12f63e7449143cd84da0e321a3c80b10263e743dd433d84da0d32105cac71249081e2498013027a13820b3c9471c0a25e2058c0b102ce4044103419d86d624820b3c20b02ce0fec4dd820707f602c41a3819d0926059c27583cb09c211642018563002e050403b82b7003201e44e1853f0a6643341238273140a404a10ac15709c1059e1a3819d0796124c1dc80170162081c10583db07f613ac2708127028201e403b83cd067a059c35b8dc10be6184415d83ff1362) (ReplayFast.packedGroup 6 0x449e167912702c6083a893c8bb0bfe3dcc27c864f0caa146c2178599198a016a892c64f085e2cea662ccc509c1448e8208345073944864ec8c290bf220e413c8620a23f17e44c7511d817e128a5a8c5b516a107ae272848d0d461a7c502845109b101fe03f81eb0acd44662809118a237266c27589c10d45446650084a30a4d445e6f68ae4a22308dc505510f89d2349c350510d827e01d2881c4e90d3d43d61368269043143564cd86a499ab04dc66a816ca1970b3c1bd8875200e036c4cd50c7871e328a58bcb17162941765d0840d13260c527f2c87904053f3e5ce8c209e4f032c4c94f0d847e069a71dc51b034d371e0ac815b060536b64748a5f11f1344624682c099f7121c064460f86d638fa20ecd611e4e26ca165c5cb1a210a060e9819b032e40aa0f5c07f12d6140414082cb03d6183c49b835312fa33ec49282bf0cca374c40b80b714fa29fc5e18c2f1d92107267dc07f12d6140414082cb03d6183c1a9897d140a177c0588cfb1d92037c6b7c8fb0cc605f441086e31cfa0eca67dc07f12d625f44aa894707d6432a307c97d09ca13a44e18a05049210720f5c2cb050201fc0f5860e8c5f29fc5e941eb85020b2c1bf837d1726270c4ea88111a4e01fc2468ae509b20e8419f8339027a15b4213862d0c6e07ac501460f9a4e177c1bf837d1726270c4ea88111a220dec30742cb85020b2c3178cfb0d4518be03f896b0a0225f427289c3049218bc20ec9550cc62074569881714fe28c449b88ad10e623844928355057e36d44438b1b1afe38ec25181af128e36b420e8b508c5f25f44aa8663102a268c124893712d61404456887305b615b44a381f307d62e045228e7d1d4a061c68e42cb850201fc165862f1ade183c5718cfb8c621a92307c95512fa25cc332881714fa25ac492860f0a0222b443988e119f535be43a8631191118be4b9807f12d614044be88ad10e6238427284e9138613ac4aa82490cc6205c317892519f7230c4a3462f92aa01fc4b5897d0cc6205c51882cf19f60d3c13083a3016e18ba67dc07f059e04fc82e856c98ab08cc0e18e268c5f128424fc3eb128d0b2e2e490d51386431c31686a0850325fc889882d174a444c41687750ed225fc03f896b0a0225f443988e118aa33ec49b835b1d6a1b642cf8cff0b7a16fc165849915ca049c6dd86ef0de626dc39d870d0e92127c4928d6f057e374c7868dc70501127e24684d9085e2b9462880b11f9e18bc2c88ec90b1218347f28810859701fc4b5897f222620b449b8eb50b7e16f41ad87690a0225f4456887311c225547b286ef0de61c6c394856d128e07cc1f58b810cc6205c40a8a310596127c0dc42cb80020b2c0c48e5699f701fc4b58501222620b462a90d500fe33ea86ac9d518a2204411f82d5161e0d3c0b78137187e411262ac97f12d625f467d8a5f18aa24da67dc97f12fa33fc5764c5592fe33ec2cf8c3f02c2198c40b8bf9075e24940d48c5499f740a467d904521aa204421a8ff1154933ee09e8cfb089608dc505834f05aa204267dc13d12fe198c40b8bf9124a0b3c535834f02e208fc4088495016a13840b08cfaa1ab41145018811047a282a868c2d5069d431e11b90291b06282c40850ab85260d2a84cc2bf1755423e20f84dca11b02dc5bd4f4f845e0d225d4c4e515c61a7c7a78a7a8dd32ea416b865a883b11bc374841ca11705f40644dad94fa1dac6d6852a9bab0d541d84081810e02046ea5087863223da24fccc3035e1bbc6b08bab05c2127a3c8c60f0f220dc283cc1e910712d46250849b018e2d4280ec5cd2039404680884e0a0c71234259506186ee07241678300a0bb07247d050519842112c26c842f0c1a3b22822c51b14324114008420f82c2403c1078302972306a45c84eb78032146475b50458c06424a62bc663102e294c8274b898a3210dc1ec8b8918ad40ee0de823504e51076022841ca06b297c4934fd585a63f52817ca5f0f6d30de4b48945186e254a688c42f03492a6e16b8d111536003a815c16d085e166a814c519086e28645118206a03f10cc033416d859e05b40334ef99df2202a80ec377056208dc0e48272a03708dc4e14f0998b6204c28c8f0898b7146c16a8c5aa0330b5c6885011834a04fc4094e1b8eb62dba101cc211c35011e02382029fff0b342124ff5810602141da4fcf95ca31442c48ec920823f3a5bec00f16f93e4e7bc8ccb1f253fa650286a49fab02941834fbb97660b3c7bcc34b069204dc7d34445903e1b7440b8a7d02fa3de427e844503f121ee28c887a9f67021c04184fc9f4f08dc0334f9d902e294c7b24f99806e00d42ac4f8d9386379a7bbc42f08bd2f0e1ed8bc301611e7e130879e9d4f0fb42de85269cdb05ec27e4e5f8ffe205a609ca7d14a63dda29fc69116063f9a204c0651cd901fe4be853f0a76102428985cf00fe152449b81a91c92277c49244099cbe14fc2048ea714b60e0c822458981b23b22204c94712e6142472f89790bea25f4456887311c224943338817103a208453f89d90dc62f5c4da84090b1224dc58d8c13057e0d540c38dd3001a02644c8458992fa01fc2cf85889d4f411450284e91f4d397e4be853f0bb201fc7534e499c92397a753c5612205398e1ee82f89cbf073c4e18dea9c9f10942a94e4984da173c28981c7140a10bc5aa4af1902e20743f28c2915e2))) (q (ReplayFast.packedGroup 6 0xc9410b85c90b3e083c1184325864a085c31b8c3e93c3205c5298eb5102e294c43dc995122518de24684db026217068018218864b085c61f85c90b3e083c27382318cc6205c5298a7d21ba30da10cc48d09b63fb425c4217842e01fc2ff821904620a4e10186af046e1702118c07f043221ec2ff82170d5e1ad43278fd71696165c21b89e11842097c14986408433086431a8217091a02c403f85ff0462314426d8f770d9d08c610c820f00fe198c40e89d9102e29fc529856d03e61aec1c386370c6a085c24680b10bfe185c2738c2109c609246c1823114ae2bcc4b48935124614041aa82bf16362e2417381a9205e410405b8e270122089419288210dc620544d188170ece0e3c1d883b3065632d40bd812b14e60aaa579c20f043243fa192c05b0ca602d40f880f50649295e331881714a612342ff8393100210d450c83d30b3213843279123020108c610b8c210432083c03f8663102e29fc35d8387046206a472589351636248a118c2311c4d1b3e8208fed1d91086603f8217041e08640f986bb0bfe185c1018f19205209246c182370b2e16643f784ff086a0e3c1cd88190cc6377c0078e7b102e207440a8821147e0dac406877f0f8e29f44ec89a30dc62ae45b98f0107620a143674219842e123410782191842379a43dc06300ca21ea149c5ff0d5e1ad43278b4b1432370a10bc56d00fe17fc149821711b62abc5bb898b938613a4158847b0c81236e52b8d44842f01fc1498de10ada083c2ff84c90d5e1ad43278b4b0b2e3f5c217843713c244b40b0821685273784107807f0d76198c40b881514a6299c81a82930bfe016c32786510ca628642ca842f086e236c26d90411e1e262a46dc437085e135427c816102ba236c07680b502e6262e822902e91b7437456689528527083c03f8663102e29fc5188de10d760e1c31a80b10bfe1aa459c8f7718a20a4c822851b1b0641040b58f7302ca28e405b8b7b12a6245c5798928852701fc107856d1bc21aec31b86a91672314431a80b11eee0e3c331881714a620544d183871a36262c8178fe30526136c51c8cb1026a236c033817f04e61324108811d13a236b259cc38f0cc620544d1881714a617fc45d8c59049e40bc59c8b23092a10bc26a859700ce195c0b080b501da28e41894de180fe378435d85ff0d5e194452b8f8c9bc3083c03f85ff213e198c40b86b50bfe0e641cd90451bc21abc327865114323dcc83d8de6a13f198c40b91250bfe316c814805b213e194480c512587361aa48229029224a275484f512599ba427c24a82d70b26196a84fd09f1035164e32a813f0b26282a84fcbf9101537862ff82370b2e166421a80ad07320e6c6ef8bf9103135164e18b7698b3146c2cb85950346316259dc5970cae0d4252bc0610bfe193c5cc826316e90e4e00983929317314402d902f1a36351210cc07f0bfe360c11b89b10b2e166421a80ad071e0e641cd800f068d083e03f85ff041e123410c8631187e17342e584e701c20bcc66a84b501d61c5c1fe856d0b3a137c00c8b2302aa1ac489284ce8433083c058856d0cc60864179c06113990866058848d00fe086421784e309b10866246806705820ac480e85ff1b0620544d1881714a61234895821906a6098c4d889bd0b3240bc32b84d501b202d43f780ed071e295c4c58934843307246c18273046207c459d8219060e0b4c8938d048433037c06c804b205e08641798cea9677193c3298595060e10dc06c902e8727003c817420f80fe44ac2ff83930c62198c40b8a5314fa173461f859f0ada37841078c370d1e0d4c84f86af037e0b4418381531675427e84f86ae9fab0c647ea8120a13f1944329909f01aa1364893c437205d449632980db200d083e61f86310bfe1abc0b18653041d40fe18c81251fab08441844de18bfe0b3c1bc86af0ca2083c6f34b3b8ca2136a43dcf73224a019a23cc49310f50e4e893807f225617fc1c98b3b00c6018475b8fd50b2e15b433188210dc644bc23c82d1037e411482084db0ca2016c1c7903f12a624a46f088eca07f198c40b8a3116f602dc81f8306a25f018475b80db08f20b440df87ae88f3018412090c508f13f561c98b3b00c23adc893807f2256195428d8663102e294c4dd902e96770e4c89380b100fe3f547b980670c9e10bc7bb863516753f5603f912b1faa198c40b8a530726449c2ff8d83225e193c32a85190ada26640e4805b0cc6205c529902f071e346c0079097207f0d4c81f512f8bfe360c895912e9fab0e4c893807f0ada198c40b8a531faa3dcc0338655085e13627ead12b0bfe360c0e491350b2e16541318fd4a26b0c6428c8f2501a240ba897c5970b2a098c1308fd5886e3f54817d02f10353f5624a8fd509b52786328912309b50e4e893807f225617fc167912f00c6051403081371f7605b4776838f07360e4c11f89d5086a10dc40d8823005e1dbc3bf87c70cc6205c40a89e114a6268c1f683e51cea44ce37991318a6e3022897d12700fe44bc80e856ca25f02c42ff8f7300ce193c2178f77072618d4358512780fe44ac893512d91763dcc89284f8a2571aec58b512987363f6c009800f1045449e45d807f0bfe15b48938eb72252058c8958597225a0b441075035a06a2512896c163048201cc169820ea257058c32b820ea25322ec2ff8f7309f2193c2178b3900b5) (q (ReplayFast.packedGroup 6 0x259c1e982bd124222dc16043d3840a25bc4bd89670b52140446c886b1606287441684890916264c3ae8bbf09810826102807f042e25ec4b383990736329430283d3155e3b0432786530412254410a86368fc716a450e4215886a1b3c10a8998841301fc1cc839b194a25ec4b3889b12de1fbc15e8921116e275457284d908c604dc19c842700ce070c1808bcb04121f8a45bcc2116060ddc41687cf0e2a2c640d48307016e037c5b488f68fdf25bc1c7897b0fde259a44dc4351fc90f4e03f8205042e0e641cd8ca512f6259c31883d312a218d431bc96f0b5218744a146359432195431b43d38c6202c403f86a90c6a081410b8399073632944bd8967091a18dc44d82bb057a2484179865b07a6147445b8c2100ce109c26c48b786ee31521e9c3d707a6232a44dc39907363294318848d0c6e25bc1c787ef8b52140446c88a510d62c0c50e882d09121d746044637886a40a48084217840a01fc10b893312ce14043f786bb175225442418f350c6d1fbe102821712ce01fc35d838f17521cfc65889c31b2e14044a8848312660b143b5875b11b2229443588b720c91cfe35d85ff0b92236c357424d8a021ad431b85ff049a1f62367cc3f143109363ff896e842f0814499897b06b6259c2808217049a2542201c93306b609363488b39104d085e102893312f60d6c4b3850100fe085c22986d9105a209c5df8765049a100c31bc6b50be62ae44a14403977e1d743e78402849b085c102897b12ce24cc1ad86d9105a1f3c58c88270eca14040d4875d126625ec1ad88a510d60e441628b6f0e060cbc19684890916049c112824d04521b542258e270e560e1c16d81b888070e3c4bd8b1907b61234499835b1286102c55d83df151617ec2018ae505821cfa201c38f12662364452886b184209246c9822d95ea1ca437f4217840a01fc4b7822d0bfe24cc4bd835b0d6a1abc10b838f0c9e30fc2cb8225058a0cb43a288330d2108b603f820512ce25bc36787d90c6224cc4bd835b0a022364452886b045a1fbc1128391058a0cb43b4874512861f3c381883308162dcc244848b1d6a36ec54585bf0dde079c4d9422d840a25ec4b7863100fe259c36787d90eb602c431a85ff1266100c1168b6f121908b64b7824f1842360c40980b1091a14044a1840b183a2a2c142822d03920b4c06c87af099e12da201cc511eee18da116c93312420afc1c7896f114a21ac610824f20e241541248d83102620b40c680910e0608b424484028d9f24cc6bc897a8c6f1b3c57245ad902a268c40e89d9102e0794162889a8adb0b14725420f81022302102c56d0cc6205440e89d9041e34e46d6820f00fe230c2b68663040a205c52985ad0c6e295c67c8d97138515b653988c3175218dc2d6820f1a7215b43318817103a207c53e8a5313b229e4599885f119a226449e8969157617ec7ce85578d221a3412d8556966712345e182c11842138c58181c920c20e8c18c80b71b8529ce2d68637041e34e44b18663102e207c53e8a79178612342b682c11842138c0e4906107460c6405b8a72964f004400987c68b5b01fc31b85ad11a733e44e185e106fa2dd2102c963129a24fc1f582048b5b234c3318817041e16b2469c07f11862ea4331820f1a722ccc4698969164e248a469c81714a6397c4694b338cc620843718815134620744ec881714a629f44b18971123a24fc60e85f306e21ad41c78b3296b7275445d8e32942f0dac50b48c380fe1aec31880b1041e34e45ad8c371a22230a6d6ca67127a252c2058483159a32ee2ac830d175530de03f820f186d2c9e3328815134620744ec881714a62c9c43788a911ba251460e840b057a33042ac876b131e079c65d4c379b5a198a5adc07f0d76083c69c8f431187198c40b881d1462294c4ec88c314ae217c4668899127a25a44a590370d223d941f38ab90d1a096c5ad4a579606295a461c963129a24fc1f590b28b5b34e446185ad12e22fe448e48c392d22fe448d45ad94a629f4581886f115223744a98945186e248c2d688c29e8715b403f86bb0c6e083c61084e30cc6205c40f8a5314f236b40e4906107460c6405b8a731b862c0c5b488f09b872da447c4dad902e294c35d8d391b5a370c40e89d9102e294c581886f11ba2514491840b057a1564725c76b1c7b12246f0c48b1325370e46989689b5b0e244b84b339a72258c4b8891d11a22274431893f1dfe2dcc78081e91665351649c89151697120c84c498b8be6181c008800f0026203460e87c68c6f01fc5a5856d0c6e2ea4331881d13b2083c69c8cb1138617846cb8a39196a262c2f98d45157224f26a2c663103a27643bd8d0d983a24e265ac07900f618141ce86b496ff005c00c83d718650eae1d5801316fd32c67a1865107413166162832e8c6f083c31b4af38cc6205c529827f15e5307e53f82bf06aa1dac00e8e449713198c40b8a5304fd2d2e03f820f0d7618de69c8663102e205452989a3169624d41c886369697083c13f4b3d926a254c59cc48316792bce4a9848312d2307c4a24a7396d223ca52bc9531a1a0fac4a24637926a2374454886f058a38f4604458b926a248c118c355057e38fa0c8c0110321085e2738636841f01fc10b8631046230fc09b85ff0b9a17241078a571d821abc6f384e10ca633742c54a57842e08c42e68202864b0e6462d80728463) (ReplayFast.packedGroup 6 0xc1a199c53b0076049c61982c109920734055838f15f60e747f68c590cae0aec16882d3188215240398fd50b3e0ee4335881d102a207c4ec89a314f2417c4218f19102a268c40b876706662bc42bb877b1cbd3c664e888f298b30c1c1a9866b102e20743b389d918b2417a787c17d11e530ce646839114db198c536881d191a1da44ec8bb71f8d14d603f803b0dce15a431a82130add0f4e00c85151865084e4e185e50a76072c2a4864f0d5e1adc34d838f212e0f4c14f82130a6a198c536881d191a1dd44ec8dd51f8d3c262728218879312542498ff107913aee4968f8512613aa675488f49cbf22444628c08886301e400b843102821382714c91b118e3e1c48f4dad9bd6136c136815500cd15a6373803b1b5a15a428985cf0a7615240d48e490cca207439a8b49102a268c40b8a7f163641625a4c93111fe0aa45a44e279bbe2c6c5a74dad8dce18d429d85cf0a262ca42a489c31d6e06a40e681c11bd6198c1c2881702aa29fc26d84950f6e2c6c4054d29885e42ba688c0950e830ec413b874099fb140448d48798caa270c268887899b324b449485010ef5333624a865908ce3fc426e81c71d5911a6234846707b201d2646c931124e3bdc4974c6189c242148524c558c12336261bca5320491b9e373803b17eb198c40b881d14a6276486d41d18cb6410c0cc807103a204ec45d84da977b314445d8b38872f0e5c4004b499d3a23fa373c6350a7600ec2b78b3303e61b9c29d803b0ade198c40b8a530a2631142a481cd21b92ce621b8c51199a3ada599c48d20a22ca60e58d749003142c6b346e7928a102c4bb847511ba22a443789530cc6390440e80f101e62b4c4ec90df08360f7402289930dce34a42ac45358cae14d418042178a26085a120d0931e1e01ca01fc51300f610d444f859d0b2a09042e8801908fe00fc4004b118a1233f257bc4e71842320c6ba82610b2d227e21a887887a735d42a483d304e518de3318b3d102918d601d85668c630b145a4438b937a098c1c541239e5e05ac0b881228c5b16cc75a45798d1a1a441ad88de87ff003c008889f0f8d08167de90b483db10bc7c040ad94a61f943478c770af217d402dceb5126100ee03f82050c6e064c02d8561015a00ec1ff81930a2617fc2e386348077081402d894300fe18dc056840b032625ec2b0890d0c0a2abc760864f042a25bc01d85090b3e2fd45ab40ad80fe064c318862d03da02b428986359e3240a42cb8ca5047e283a0f6c63100fe064c31a81ec94e714241fd463780b624cc10289430ac2243403f86370e7e25bc28484008c6f016c4bd8933040a158486c890c8c4f1aec5d4440188160fee5b789db16ad016e102807f00b60fec0c9c5d903250fee102805b00fe158453983fb015a0ffe1ff803b0bb617a431389e9026e1ad435784011fb6194c5d98cc887ff02b403f85610c9e145428b8c61141e0ffa056c07f0ac218c401d85150a2e02b4507839907ff003c1ff43fb80fe08142b0805b14e618140f68aaf0d6a3b043278653071e00ec331859f0a7a17a440b813714a6136c807868d07f507b631b807f0c6200ec32a85150a2e07b45ad807494e7144c2ff85c71e3240a42cb8247047e283c00786630efe00bc40687bb0ede102c52bc1e5103a20544ec89a316ae156c324850d1c52330437f4a0f873601c4320c495203118de03f88c30c6e064e35d81928c6f01fc46186370ac200ec28b81ed015a19040ef839907360ffa461c5dd0bd204dc225464180fe18dc28a851703da077c03a46378a2617fc2e38597046e080a123c5131431016e102853b00fe091c2ec86bb0e7e2ddc5ba8cb5138613a4275826904da11ec2a486410c9e195428a860700b60eac21d8c8c848f08142b0807f048e18dc35a85ff141e1ad42ff88c28c6f08142b0863711860e7a4e6c1cf18420b0231bc2050a7601fc123805b0c9e18c42a4862d0ca619442b085970b2a2ef40548261032e10dc7b98073218a273406a80b50cc603b440b881514a6268c5339035159a24a41c888ca848f08142b0853b00fe18dc1238a0f926a25c448786630a1216b2461c663102a268c882881d13b2205c529869118ee14242058c2d0ab2079447f4247848e01fc461820491b7113c27048cb92520f3c68e48c38a7618dc331881d15a6083c40b8a53206a198c40e89d9102e294c346869120a6096c63b802508922aec28485fb1f323e744dc48b7879e2ca231bc5ff0b8e0932123c07f0c6e0e3c10285610a761fbc2738c210bd222dc123893512e2243c4a2840b0a12079475d8b56848f01fc102853b0bd222dc331881714a61a441a990dd039e152484b864f0a2e1abc12390ac916f17fc1264637840a158431b839e8aeb15d455d4637840a14ec318862d049a198c40b8a530d221a3412d8c770b5e081431b8663103a27642848f99102e294c81a8ad314621584107840b1572283c2ac85fb079e1d544dc4637840a158431b893521d6243a31bc2050a761fbc61086310c6e43fc0e78b11212d18de102853b0fde18c4316824d15d618da3f7cae51d9205bc7f646378c62308486e8691039e0d4c2a48e2707a7145c123424d8a263f5c10bc59701521522102c07f042e234c1024209938617847884205840a01fc10b897b12ce082402d86510ca6406412686310c5a02c4784896f15ee08144b7897b042e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d04670890883a325347a28938807f11f45f481ad007e182430585f3042614ec2b18c770cba398c0e888ff124e102c0f2802d88ea0aa4016855a83a307447358900807f084c32e86af0cf600fa0e8c41108f2144c23a8e1b0b3e15240e382c503a220b43d38c49158a2efc107840b09062ca42858a61098a3c564ee855a83a340bc1c9849503a100fe28982130cba14ec35b803f049a104460c84790cb20b4c168807320d9398e7d1892898ef3ed449842cd809a0b3463b85f50b463d144938cab120131de49f894d18ee120c20586911a9620b441887a7158a1b745bd84c509fa02dc076817502363c3a166c93112da219c46a894f1f7a242c4a08faf0a1242fc41687a7177e1c0c3e88559059a398a6acd10912f12eee5dd8552993b25c42848d58984724c44b68509193911f64bf81ad17d2084c2b1847c842f144c2a48fa9039e071c5aa8435042e3f8c6118072842f184c10b4edd97d215aa73fc6af1f8620f2713c9651c4b3b744964e1b9c4a1a320d6cbe9035a385e4b48953199b120c4bb89450f4b102c23a87a4993b242c1028e7e835b2fa410981ad01fe24a4493892d14870fac87040ff8636290c49e89651296102c2418475209e20b441887a718922b1436e849d0836131427e80b7008203b407f8175023623c2593c00f164d290e18d85011322120c55185b314852a8e4a083eb154615e24c8c94f127211d42d9840b1d6a20b441787cf18922efc6148a6908362a2c2f781a9008232720d6cbe9199a213c45e893111fe24a4444892d11be385c3e78a69035a264270bc7fd105a2e3c3c9805f1cea17e41b78e08932314043468629145a20bc1f282c922422642666cbe9199a3b744b24ccd97d214047d18e170b663ad441685011999385e48582051c3536661628a2c97d3084c5f48acf12fe24dc2b28d99105a297a6cccfdd1221355e53b8b6e911f037c18e84c7111d33de6ab87d897d336644bf8d990426157c69c856512d625cc67f8937128e102c47088ad10e624445f48cf7058a1f644ec83e907be1c0453e8a53091636ec41b4bf397e62ae267bccf70f96281c5f44df192520fec4814d99842615942af86bd0cba1abc2f98d659a723564541882d04fd2a0e3ae8bbf1505356649a89450802243a594c7010c9a27643b18a839572441231ac9390802240a050c2c50a02120c380864d1caa27641f683e50aaa329c0f489dd0142263a264c5e32205111e23a86348427084c01d844712ea1324373c94308ea07cc4b786358bea23644358abb08161f7c5df8a150dba1ff420d8df104aa388427e44c98426243401d8975088e24cc883896e888f18d429d8213126600ec4ba8513088e173c2a48e4912420d5454185130b9e152459481c113863adc4098b55092a10bc6d644478992084c2238493092a204c32c897b0c6a144c29d81c11286152420586e70be6161c0d38c4503b620b45df855a8dcf111c01d807f0d8e3b02223c6350a76084c03f86e70c12182c652844718a2136c26c813b026210bc4098067038a35d2223c03b042618d429d897b0dce35642f98975218624cc1ad8691104e1d944168bbf0a26111c4a185d1085e2ae4270859b0c92385a6accb3321851b9e109897b0c6a144c499807f1ab231444cc84db09b2049c21783c90b3e1b9a6acc6350a761324599821312f6144c01d897503da111a264c21312f600ec861444792a2120c499835b0d2220b456287a70a262364452886b1286111c20583dd07ce13145bd80b71a6a24840e68b290a92019c59880550992057481f88f69a6b024c241835b0d22209c15f80c717561434368871f0de604ac2dd83c8999b0b146c04c3398a2429426d4b4b854607a41d88839140e1dc257dc2bf0c9a1c043a287e9176e2c44093908e95e31274536c0c722391cb639681b8939703cc05f89ca8dcf41041208ca48ad334d441643c9858a0d6c75a83911e290cce15185f91929084e01d86e70ad218d429d83330caa084c79883c90aee270c5368ccd038e43243084a6d8dce00ec2b486350a760ccc32a8213079215dc4e1849315f6018c79a84dd024e00ec61945778bca07142a4421386661b9c03f803b0ad218d429d82130ade195476085350ca21adc32c81cd1f8615242f186990aee2f4229ac9c30d2e073c2a4421380fe0ccc32886b7071e3b04246803b0dce15a431a853b0cc6205c40e8815104229fc61486e3042629b429a859f1b3235945788d5916953666498892f0bea366229ac6a506a614d46b28d4715e129b624a84930caa270c34b8549035207147f88fe300e2389a109c33300fe00ec37385690ca21adc1c786550c6a14ec1098a6d15f6049c0318fc317a135967de896d1aca247a6ccc931171e23fa199c03b066615ba62ccb1b12392d2e4b68dff12392bc6484850912062d2c47e4333807615a431a853b06663cc42f98d9909b613640938fed083e30cc0e68c590cae15242cf8af10cd5316662c866b103a27641c8905e9b3300ec37385690c6a14ec1998f31138613a42f281cb0a92195c28a8f3509c2049c7f68d9918653cd6233843a866700ec199856e8aef1a9452d853d0aed3c665b7890a98832dbc4844afb94b61a942a4826d070914d64988d4711fd0cce03f853509b2107c37384db024e00ec2b48635074214ec61981cd06661adc32786530a92296c34c857782a6) (q (ReplayFast.packedGroup 6 0x293478c4c3781662e725f3cb8f11f919fe7df894e81d32d7c01f8213042e271c35c8d2b0536197439f804d196213a4275839d135605ac0b78b9d01d22ed433f9046976b2ed43424b9d802e125479a84e096bf00fc10982170d7211e4558cb17059926a627489c3140a09bc3504217807e084c4d485632026157c2b1853b148619b46ac85cf042d290e63c84c9140926a610989a90aca20ee41d8978935b38c424d49a9a02600fc10987538ea620ee4b589471aaa1e944aa475392f211e635f8d971386368a091cd9d0d4500fe5f48213007e048c2b1905b007e084c091853b0ea62fa423c85631352405427a8fe11076168c2fa8f9e93532fa4109812308f200fc51c853b0ea6123432e85630a26196c4d680a70cf2131c695838f135241da053c48d096612dc61080a71aea071416c49a98fde30846ba81a910a122ce3fe86229077084c41d8361116626a4480890917ce33824d4c361057e084c246865d14860e3c4d486b2948730dc3b98dfe91670d8415f848d128225b445989a98cf212dc05b8e0f21b922ce32e86af0be630dc3ec8aba9077247c463891311fa3ac448e4753807e2fa410981230ac6416c5f48213024611e401f8a390cba158c63b89ad0ea6398c42788bd111223fc49390e103ca0f9c1ee82a906d6369405f80c70f020e3c1ca898f0d6e1b345f885f31412329a3c0c83b1e011d4e7318bfb105a1e9c3ae8c4914c24414107803116de2fec416875d0f4e38bc381849d1ec62e745af45c1916625c223cc21308f2048e01f8be9024624d44bb8969128a248c23a83550b8230743ec87df177e29fc50a87fd17a6437c292861e8b8300fc091892304262fa43c089a9126a0afc1aa8391128a25a446e88a910de197424685f30d5e1adc33c85c1209612dc05b82e70ea61d3456989a31872437a091c03f0246246c7dc892d057e233444c885f209e0dc6626882d097e3772091c12304261e044d48be90ad600fc51c85b306e2249c4898475156217cc5214ab186d6197424686af0d6e19e42e0904b00be12dc558882c8b833f7c2e04c3987be30221b8ca390b66140475a882d105e209c3e7875d177e1c0c61491210eca14bc7cc848909160dc460e85551c1624541c88d9286e320b43e78a690b6614bc41387650cba17cc2fa86af0d6e19ec1c78371109206bc0db8d3694872f7c60e4371905a1f3c53481a9105e30a45df8c490b66140448a84750bde102c20d829f0ab2010464d4123935200fc5f489651282247c498839106c20afc28081230be630743ec87e114a629fc3b3876b0ffe1b8c661837117a62edc424848b035e1d02091c91f042624c41c882bf11aa2284433865d0d5e1adc33d867914861d6c3b9878d1efa2c7c47a8175024601045b88c089487294c85449a992fe00fc5f4893712d628e428089790b6621cc470892505da20b45df87031c7a2c824c8d05712691e065f48e1717d215ac01f8a3904261e0448d894b15960c7c7d24781807e2fa461c87811252290c49347818a0226441ad85b31472215c4628891122e24e44cb83c9105a3fac72d8781012a05241ef83e9135130e6551894e984714044988fbd1216349448f4bc7801e1f1a1cbc3971bfd224e4a7889312512b2e565885f11322594466894b125a24f448d904f0906102c15f882d0f4e3124562870316f6387c2628b9d8a1634d2565c8cf154616cc4c88a738c3a249a4c8c5b30a023ad441688270f9e30e46a248cf932224a230dc3eb1ca911f64a78965094a25020a0c8cf1235041e22e85f0815b385c4bc895512d6186c4a3409f92aa1eac47d403f842600fc246809f0a7611f432e80ad08fa027c29d803f04262fa461081cf1aea041c33d82cc820f00fc610809f0a76084c0e78d7509c611f4246865d07e60bcc2b18be9028203641d5851508621524208859f020e107c27a8a731fc225c2539c509162217d454187e689eb24c44b6890b1f5e29ca23ec213013e11e62b18be921dd0fce28b8cee8283073c7928b9d0a91027e01f848d04262fa476e831b09ea19741f9809f015b12cc3f790e8813f2fa401f8edd09ea084c18d83f308f23f6423e82f30cba07cc24682db09c6308412482cd0cf2260c0258b4107560ee421884110282195c15d83d9083e02b404f897712e2419c7a98b10815b259449e88f112c63ee42058bc6813f34e43468a1d015a20b441390910fb21f3c3b2802520be3e64500835b07220f24196809f03122b2a0a0c48d1682196c85083d721ea13840f8807702810eae038807500e60eaa5a0c2d119d2196c0d090f4859b197416643f3891a0fca23cc2130cba1234678831b17d20bcc23e847900e2206c03a8073003600f4406803904320ffc23a8c211c3643d42f990a10d6e195c83644f59dba00fc5f484f50ce734e44b5897312fe25e44a381ad17e513d6109831b091a2fa427a83f38e2e37a405884d907e617c42588b9c89eb084c18d848d17d20bcc23c847d1022146c1688cf1037e36bc33984b309c6308465e8c5d210a41fc1c5447d8b120b4c06c84f5184111e623c843108210b3673f8d2a835b17d44b9403f84262fa40d68563007e24d44bb8c9d0ac6243c4a2853b0a260aa40f28b6f0ebe30a439a81fd0352357c2a4403f88fa06b401f82130ac62fa45a0867b05992d061098be90ac6197435785f3184643b43ec811f03ca) (ReplayFast.packedGroup 6 0xe5e03680ff007e24dc0ee84330a26171c175c5430a8a40b40e581c116a9039e205848321ba060441683e707ba1e9c5628b7b1a6a1312036c0ff007e039c0368927014624c47a28475125e438428983db0a8e150c0d481cd0b3e23fc3c98b4901ef1ce440240a38cba318c35e80a280db039c175865d01fe01b4349831d007e1eac32a86570a2603dc1cb85691fda07343d747ab807e120c52f882d105e20c43d3875d189230a436e8a610fa20f6c2a38543039a167c8828f19081611d47b1841b0f26189427e820f054e3882349c0e700da197407f803f099628bc2b4851305d6039c036803f0cba132c51780ff21a6297c1ed882d105e150c63b875d158a30a42cf9105081611d42418b311a0115a685f84f5105a3f243ae8f45220901b632e803f0d7a1d3c03640e781fe00fc51c80e71f36244c1b58569159e144c87083db0a8e150c0d4859f114e2f4a2b4c92f1fa22b1a073c2eb01fe00fc07385690af2144c86e882d0f4e298424187d107b6151c0d490dd105a2b1470087511472283445c83911bb915e61ad8a39202a1a44241882d0f4e2b143818a611c02142446883708ad30d6c51c865d007e2b3c4f886bd0c0e18146958683073a0c7c0b783d30caa120424a84931aa201c44fd81c5056619142cf8693105a1d7438185091881039e175865d01fe01b426580e71dad0bae07f8579125200fc1758569063a2b3c2898e630f4b07345f78e6513f619642e98b388d9340b433fd0b10152166a2bcc9171122231442b892906e30e4415f837121b915a649482eb1272102c32e81d11926253c6f886bd09a30c7c3414397872e136a170c2e114bd11b652f8183858a060a219ca3921ba060e4168d551b8a25ca0c0cc5321b903de03c8f310d6e05bc81e84db09c222ec22785ed087614542a140e787220d6c21984810ad2039c24a865508da28e41c3832d065e089409381810d6e040430580f71e0636846ef40f7947211b41ad832f024e03dc01f81730306057426e85850a860f6c3e88a8f21b9060632a86ab0b3a165c2688c8302d705940b581808ad328e4348882d10661d4438186e30a12235c57c88f288670e44219419983321512219c46d14720d6c33f832f024e10ca236c74510664372219ca3906b6136c270844f09f243740a2882d104e20cc3d387650dc60cb419788d71b6a120c38185090a1a2ba43a042eb87220baa036c6bd1a560e3c32e80ff007e1a0c4f886050c0e2b3c1ce816f05d601b4178c6bd1a56197401f868313e218143038acf18e207bc17886550cb212542498071038e27f47e681a685e305bc81e84db09c2113c21d85150cb60bc42a3406d86b60c841e98655092a124c03881c10a8a151c2cf83db0d2620c451e806c87a7136c270844f08762e741e942eb80fa23b20a0c52505d503fe07f896912a611b466640ff88da050407f831b1c4e1404236814101fe0c6c7318433063a15e441986e30ad23e2458588ea8ad30d6c44b40ff828211b42b48965125a03fc712456988da15a4280848315461e942d98d99124d15a623688cf1cc510ce46f8a72872f138445d844f174610cc27c42e190661b8c585414188da0504170839712ca24b448d835b057e1eac478831f1c490e5e1708501072e0c7c2b48c22872f14041cb891f0ad316cc51c8a2c872f0dac348882d0f4e20fc47482bf16bd0b86494894b122e253c4498997063e20cc1c886c911d90506236856921ba20b441987a70dc605042808cfd10be22644b288cd125a36d45658397120d0506236856921ba20b43d387cf16be192c0a08931125a244c53482e10939050615f81408ad3252c565889288db15a435e803f159e34e4658893512a625a424182c50e0227642368944996315a435e8d2b0cba27c401f8683071e17cc5678cb1063634e413f882d104e1d745df88cb09062eac1628b3f11fd32c62b486bd1a5627c430385f3159e34e413f882d14720e74658870302de107c24084e0996320b441787030fd2120c4a589f51299326e13680668ad315a449b446d8906140438089d307d630747b585270be611b2072c0a502a60392626c2bb0c96275c1814bb592fe23ec49282bf1da92d7e86e8b4b9b0220b22b4c56912fd18d64a38501193515a64b58d5514be14042b4462f9252252c2808634842711741094217987e13e4109c4550c8900fe109803f01d2123463784e50cf212d457284b302a602c44cd90e481d300fc109821701d218bc35c84c918f2271c1d0869f0926173c52d8f3502aa1372317c21301d2157c10b803f0d7231e429d89c304da35d416640e996be00fc1098217138e1ae4695829b071e17cc32e80e90aca28e4166839d135605ac0b78c5d09d6270c63f8cb1197a0d4c124862f063e2d2c496894b1b4223c25a5cb4b1252343447687e10d931b8c6f9462f86a609240f98c4d113224f44a5840b08ea272c6d280b7176a01045dd841b0d9218bc3c64c4d86a609246748b4b8906282628087a510a6223446089cb1b4a2d2c0638a09084a31342a94ce98a0224e45958d0d08162eec3f080410ec63d7c87a4cbd9282253c4b283eb1bf23072658c91f122e246c48a8c9d89061e9264dc3eb1359318648b891b094a2452074c0e90ad5317635c89c70d3e161426e4a09835e329c5048bd2989b1f645188da89873318432a859a949b242c4988965123e))) (q (ReplayFast.packedGroup 6 0x25ec0918447014123de4e184da888f25d401f89330e8a25bc883828b888e250a113c223043e0a2c0f8418182fa2d945a98860814301ac073892112a2100c4bd812312ce25d42418933114a236443582c50e0e19343808a3d0ec61fa45b78b65121a23dc18c80a112de275c58b818105a60b444098c5113861a6c7904181962e0c0c34d8180814317d42d089f7044e02820c0c305060606fc1c18a05030234a2091c6bb1b2e270c0918b76880701ac201895098a7144c6fe4c4785a201ca61cc96b0b9e25ca61bcaf911e1308e2e787db183f02a42cb47ab801e004c3d5424d8b9e0932607cd2f120130160078013002220325dac31f192d1eae00888228da72f4c17381af0da513462af87aa88af1afc2b284d0830718f422b86428303314440984951865039e03581830a1225bc2808933114a2364435895101d20b6c4a18bb50d1606040738974977b34843a989b71377031c24e47538b6e06dc500418380d625442418933137601ac49982db12862544074897b030625d43a98c9d176b25ec04f8966830701ac499897d12a21cfc0c1401f8106007a508c51914210d76161835c95bf3d4456f4ba3862603cc7c148358a5e20d25c8c035183d013e0bd804e906f14bc41b4b6790ae397a5afccd500cd273624689cc953704fc54d4b59857e41525a4c0231d4914ce1678532803f007c7104b3980ca3012594c2cf19910ffe00983fe95ef144c57b45358a6a290a57dc6bb196910660328418959712c48724a118caa28420f1c50903c52ace0088b5886bb121c1ae4ab195be3522192c60b0649093e1278c5095470b446d7408f8922023a539c51b18d128be1948e7c8aef145c2bb4a0989ca418a4fdc2d11d2504a603d812893971104762405584e201524ddc2bf1d1a2fea467ce1d07e118961288259165e13ec3124085810602141db48978a96151c52d86550a2a145c27589bb101d1f6e2e78daa8f97031c6d246f98bf200342aa442388461be23a9c06b12a2120c49082bf12de142484c874d0f9625d41aa82e71afe1f6c05f81a90ea6225c2cf8a5b09d60e4457d489780d600fc2a583db20c91d4e4ba88d9114a259c2d0911884c743044a9400184c630bc0008d948d93348461786ef0df60bae2fd81e91f81060e035803f12de142449082bf090642643a6835505ce1f6c6be80bf20ca06a446c88a507b6128c4b385d90a95060603581810305091e2e382468303060449090ff124506062b88617007e0afc1aa81810cce372c40b886f1152237453e8a3114fe120c58d82e71afa06a405f8263156625a2131cd21185e357488c4181857e00fc4bd848317f6060441683db1b0213fc2808dfd12cd060e4a889531626245a04fc5130b9e150c364854480d7098c0c1809f00d600fc175883b0e8b144c2e78e490a890bae131806b030600fc80987450a26173c175474584c6027c41d4183807e01ac131809f112e060c18e897312f217d428487530e8a1ff488481cd128e102c23a816719722eea3a2cbbf19c2251a0c1c09f04c628e44aa8937115a23844b98d5512f239f4492850906aa426432687a30ee21d144328183065d225e131893704c623ec4b98d550a12225a453cb6511d9225e1628d8d16c9224e28a8ada8e730fac882409f80d600fc04f86bf0e723db23d5c6bf18f217643b4869f0a2a270c1368269184e3e44322409f80d61afc01f809f0e721afc34f83a10d4629ec2ef86510926055434184dd17a20c7c79a807b08c23b0a39cc4e909d6270c53d86a10c5f09a41ebc64519ae11ea04fc06b08f228e4131803f08f21afc04f86bf074219442658680813f13ac53d86a106a6027c492426380d61ae41eb8ab100d600fc32e86b90d020f5c34189c71a560a6c1c785f314721ce41ce816f18ba13a427589c3049e31fc4cd824906a6098c61c858d1532132c18f8a4d1df618bc3d5892d1f3628223d5ca39090634bc50489068f4b37cc53b8f7c8e7301ac35c82cd07af01ac23c873f007e197435c86810d06271c695829b0be60e740b783d70caa12043b484cb063e1ce23b4c4c90bb22a6239ccd3914722ca21ebcaaf0e7e0e8427083d309d213ac61b843b14f600641eb903916e91b7e2e0893111fe1a4e1b581e505521e022e0cc471d6915e65b7890e8ad311442a1446d89162d9a219c1c7190d0e5e0f28c0f167d01b60d48bd280d701ac036897e81ff0e440be80f116ca1d843ae8a790eea04246d883b50082243c14f86de80db01ac07f806d072e25dc01f8945081619744a98483126a0b142e08433063a11b4487904905522dbc0f283530eb61d7c518873516f62e440fe446d8a261e92219c94512a6120c47c84cb0f7228bc487439793e2181c30282f1103101b6035806d12fd060e6d283b1017e060a036c0ff007e01ac036839712ed0f9e3d3875d0fa20f74604439792a624d449188dd115221bc1c882bf06aa272c2418da5018e37743b48775176e0ec40c1c12b0546347a036c65d126a248c1aa8acf13e21af44b886070c0a34ac2848819167a05bc3a687db07a606a432a849313f501ae036893701fe01b41cb806b12aa060c3d5406b80da24dc01f80ff00da255403581838a2611b2035ca5f105a060c3d385c700d50e5e03683970d8624dc0ee80ff007e25542bc8bb50a260c7c3418651177a27ec0d4835b21ba20b43a88bd31249) (q (ReplayFast.packedGroup 6 0x10ca0b3c56302ce32e63d18a071971059e24189bb0816158c65c87df142a387c0b384d119ab2b1c4bf416791c222b443989790de2059a65cc8e110e6102c1e08ab90ab632e44ee8c90997313fc3d887b5014225fc268897915af11d45684a518cc201ac10482f9105a0f9c4a344338de2188a1f3cc79158e25121e0c40d14a10be601487a714c22efc5628c4905f2102c55c8cc701023afc2ad42f9928e10cc01482090cc201ac1f387a70fa22dec42588b9177e2b141e08ad711fa24542058cc70ab6024c17c4cb5881633ca266c9b30f0634b4467847309992b5e3d38c7912461f441ed86170ac6245480a84750a26150c2cf8e1a87cf1984035820918f210cc30b83e711ba21bc5df8ac51892251486f840b198e0f0478a43e78866082401487a71b6a120c5628e010fa229845df8c49195e0f0456b840b01020f9a56bc51f194e34b21e0c40d0782154a3f1c65d11ea342c35e8aaf16563c0a38ac65d19690f9e56284830f4e36d47008a61177e0af44c983e70fc61572219c715124a00a438a843304122b5c664897e95af1e9c5308db515ad2ebe2af8c5295af0dac34888330dc6021456b89108e2b1984035865d196a19840358209086600a438a87a714c22efc3d387d11b6a0f6c5d788d512162b5e5df8ad70eba07942ad8f01072a10925d7c65d0abe318c35e8aaf0d0632e427f86550cae145428b8ab9101a04fc5d74cb98a8e150c6a988710bd23f6c16a813706a11c56330806b041210cc3d3802914c231e438a8a6d177e1e9c41f87d11b6a23d445888e507b6157c56b8c5311e614240f18e4e886710cc1048cb90051332626889789973158c5df87a70fa20f6c65c8c5312f132e64a38abb12e510ce01482090cc201ac32e8c79086632d648f8d0b0d7a2abc6ef8b2b87361aca219c65d177e31243d38433176a083c35e8a611f5e25043e88db50ab60f744c944338e2a10cc5364af9857a2be2536c8f9018a370a219c5630f4e120c41f87d111ea0f6c62988f30a1210ca014c2090cc201ac014882d14da255448b8c791972254a014c66100d6082453689170eba3124014866100d6255463c8cb512a62cac48182a9127232f60fb85ee96571984035856312aa17d44a683250a26185c65e831f12722cac205841b082a01041ed82b50a8e06540f84cbd8cba17cc47682bd1d5e2742014c2090cc201ac4aa8a6d122e31e44a98cb5005120a64148772805300a42b181d112722cac289840b15a23cda014c029120532d64a9859f0b4632d265cc9951d72167c65ac94d0a260c9462a8b53178e1eaa63cc6b9099331e42648d26995f16e423981f70c3d29b64a783338666255212cc25917a50cce32e86bd155e2d4c695420986662494199820912d515f673689b6841315f410483330a02120c61a887311c2251c7ad878d0f1629f45188a07177a2c847b48c1c8fcf29f45188bbc8413082419989788afb2554199c3330412198403586b9192e167c88d857d12c62594045893c8afb0ccc330806b0d72325c88d859f041215f448b88c7149e24522bec3330cc201ac35c8c972236167c1048a6d065232bc3f387fd0afa11f2658c2a30c4130d601b8033006a30d22becc9d10a62234460893f0bea188430f82a7054615f2657cd390f9e1e9c6248ac5090626ec2938e010a5236d410784a294db253c4a685f514da1ff46894c97a21e1a7a536cbbf129a27fe670893886670824330806b0666245c48d8923124a19744ff832518ba28ee2c18dde93ff247c44288b9123a231c542433384120ccc536897e866708241998e168afb17d42808483131e382439e877d018e26ec51d89cb0f4615f45038e671369260662e83251032160e1cd8bc686671974104866100d60ccc4c089650906321c4b189ff0b05321e62e8c6893ff25944b18eb9105e30a43f489fe98d3275c5e38b27064b0c9416b813f1dd92f1e09e84af1675275e1cc8fdb0736004c5e3498184120ccc330806b130216cc4eb8f70967701dc63b8a0e93af2b143d387cf090626ec6da8e0113ad260632e8fbd06d626044168b030d2a25b42cf8c5d18d2321c1ff860b047a0c9409f8b3a990f01dc09e8641095e006c63bc437040d31a61cc839b07fd26061b588a10f4e1d443e8898109390cce4a58333129d0c96305823d064a146421b859c98bb040421a860913f23fc47f984e11176041c606c3450b312dde7298af096a70e648944af18a022ae42a98d71081a0fba199c36b0a0222444628857132e0ccc41687cf14d206bc2014a6d92aa22b44708d5512d625e41b585b30d2a20b43e787a7181a2bc453449ff92ca258c6578c7b13ef27fc58849d786d616cc02f911910661b8c042498191aa29b45e947e3872a2002201c2bd1c8a1c0a104c66100d6100c35f820919111b4e21a86010f8e27e403a44478ea21b4a201c403124a100c4bf8403088d1f1e28c8f48888f25ac2808d55158e20b4219c2bd0e05100e330806b0cba1af455786bd1a1634ac1cd8ddf10321af46858d2b159e3f6c1cd8d39001e1eac00982bd0f8e203c24187e281d3158c73240a19462294c6c487d080d701ac050897c81cf07342198226814301ac0738921014213fc280850912ce25bc07485cf1c9232043a240e98a02259c27f893312a225ec52f882d01d21e9c3ae87d116de0f6c4c0890c814301ac07389210806) (ReplayFast.packedGroup 6 0x3dc11f81a9037e070c140816d0b3e041c22889f909ba04f47778b0f06a625fc347882d0f9e28044b540f7847e0054167837b19462a8c1a7813713362aac8408280807b19840358029059e00f419e84fb06020c1c18e80e5069e29ac11b823d074a03dc03c80711a36184c06a81ed00cd13ee5d98377085e03dc408849515490cf6330806b059e0cf40e9879f04de09b48408348867b1984035831b039203dc4088495027e0cf417c902a867b17c408389ec85f304fc24a82cf1bce19042708337085e407a07bc0f7020e314207bc493117e3cea01ec2cf06f62c5c01e885506020c7433880e50cb61f1c53284951fc6028e03883a4807b0b3c01e81d304de4204665403d86f60b3c18d81c90606270c865887501ca17545af8a6509263f8c68d83a4804300a419e80210abe028a010c33d0cc201ac01482f901ee008432a851709f600f42b18b5b06f100f628b86550cc201ac01482f916b6145c28a8039007a0de418d821e89f7008428b86550cc201ac014833d01ee0be40e684fb06f3145c28a837889f7073c3308e3300d50086330806b00520cf407b82f90cba0b3c268865b0902125427d81c7100214ec78b859f03a220fc18e863915560084411463980c618e2010c353176620a434a843f004220b4417883318922b1461486e3041e3804681817d01e2030c1db84c50de23eba41fc1c7059e27ec18080b706a620a60fa882392ee25140458970900315142a3845b155218e603085ec89f7125424983798036203c40d8e510f7507464a781d112a503de17c865d059e144c1928ab70f8e1344240849503de0f7400d8ff100e21eec1bc82a903ca14ec40687b91e060c741f38c19085e152407b859487bb144c16781c71e190de61678ab7092a144c26887c70036206c3dd8823055207941bc81fd0352151466f85d319062ecc80781370c710de6050873081ef17cc0d48c2b01ee07f219ec66100d600a417c833d09f6157c1bc86550a2e2d6c28b851510210de616787cb07ba00640e389fd00c6403c1bc813702da29ac11c83a500f210ec7e943dd8f960f743bc47cb80c2073c4fe47799766019c09b853287bb176c2a1844d07b913ee19e866100d600a417c9030867b1984035802905f2144c19e855f048e2ebc2e38a230a8a071c0e784fb1f76019c84483a500e2125406a8a9a89f710bc1eec3f508b23d2c408433d8052198403582cf0a26134419e83dd0ca213ec7dd838f07ce25e447d891101e207946d88a77062d0f9e18e83e689f7144c2e8842f219a0bbc270813f21ad13462b1831b17dd0f9e1678bb3193e0c0c0e780db00cd0f7655b87c714650cf628982cf038e08fc79c85d30ba205b217cc2cf14860dec63c82f907ba1a5c27484eb13860cf45558c9f092a04fc505867b14ca08bc802854a87bb0dec43a8a5b0bc6179409b816d14ca2ca411c83a500f22f4217cc5130b9e0cf4104c54901621512041c4d50699020624182bd17560b9c37f850b0a1a38d2014c66100d6082404082f90be600a424183dd07ce020c38a836b057a13444f888d511421c143fb85fd0a123a3a268c27d050e0a143c041199e3617f2041c65d0cc201ac2f985f5010624742898087864a1adc1cd8ddf113e10d408c40838bf217cc1b58e430f4e1d7456284d1010e020c3bc808489a3120c70082bd06d6369405f80210f961adc1c78f0103ce36a42dd882915d10f9e2f983e713e225da1f3c8a911ba21bc49185f3090617d42fc82bd07ce2b14381854d100203cc26243e78cba248c4b88513064a22a446e886f0eea1ff437f86eb07ce243c15486b7071e0e6c1da881909f62ee462a43e7905a197426882bd090607cc1f38045081611d420d86b70f1a1e2c1c7876b1346142c5d147b5944e1bfa268ceaf10550f76014866100d6082404082f909060f74268892512f20dac2af82bd158e20b43d387510fa22f4c1ed81a91de6151a268c66100d6082404082f912fd0f7624185f9035a25fc4928873115a2384289836b21e21e9c3a889bb0fa236d41ed8bd30352263c2a38563128e24447b183dd17e10be62688c7912f231e42f9851f0bea06b461c85130b2a165c8168237047e271208cc9f90b3a3fc4662410f9ce6090a040c66100d608243da8c7901020be441687fd021e23f438a89230c2e2e3c835859f0a260c9462a8a3a821f198403582090f6a020417c882d0ffa00a452882bd158e102c63c865d0906243c3dc81e5185623e42ad89770fc2157c6318d0b0d7a1d8c5578683062220640878119071e32623dac9250412020417c882d0ffa251c66a8cc908ea188c1548910882f0da4704408185f21ff43e082090cc201ac04088b9110a212c48a892518f21c5449184750c3e13f42dc817b08650c3e1ca82a30769059e1b585450a860f6c0d487d1146e2f4a040c2090ac600a417c882d0ffa1dd4330806b14a2059c265841718f2318c04087a30f5a281c38c8843061d020663c840b0ac6120c53089bb061e1f7c53c8a150e4629b40408e1f1c0220fc21987e2882f158c47d8cb91611059e20585630cc201ac0b3865d18f22ed435e87b50f461ea45038a6715a60f042ad8c910102105c4ee47b58816120c53089bb061e1f7c50a87230102387c7008433158e25da187c40b07822ae42ad87b519220c3c7fa89dc8f6b13fc3d887b501422b5c4bb443388ea)))) (q (q (ReplayFast.packedGroup 6 0xffc751801a93571abc2f98609143112b632e84ad007e21ee3408683098e0c82256c65d0d663f0c246806d0cba33c420884ad0a2621fc455856ba0864082256c7e300da1974246856b0d021abc127860b1bd20e744d587ef208605bc2568a108fc72b3c0364715857a29da166cb7d059e196c55b84ff111e2b5c781421791fe249c56b88e883ab3ad443d406d8cba123410b807b155e34ac3578c6f071e17cc23384d909c2308416689ed06860ce41a28fd90bce196c0ea82b700d91ba62638ea080db208c80a836b132a20b441987510dc601b215bc31b20c1075663785e7056e09cc0cd81d51ba23f64178cd390dd2267447a82f112d91ba64a08ea312010bc60458ad712150b3610b865d155e0b3210bc65d154a085c30886ae842f2a9432e848d0c2e2ea410b84c71d422a24631855f05e22cac38a86e90026004440c8b7d164e0af41b5880f0b5228aa178c217098e318c5d48be8842f2ea430b8aa50cba0bc459587e30026003c0088819180a03c4407817d0a122b5c5be82170e2a0af47408a77862629dc77f4ad78dca192c3dc42f1954a197424682f1042e1acc4f8c39d02de13845bf833c85e32a9432e89f10abe1a0c19086b305e20e724f8c9f10be62ea46b24ac1858a1b92554c0eb01612a9632e8a9d8d5e197414d86b295370dac1724a8386b63f2454187fd18f6303a542cbdf157129b6372840b0c8e2cc2519c90901162402372c40b03ca03c43728b56886324a47cd8927125a24bc1f58f6e869b138426c81570861043e09e839b00ee01e4507810f09260b3c26d8a3311760d3251bca371235043e087835094a33df44784a3b924a3df447d4a379296279461b4a35846e17342cb48db827e236c4ea4a3399ba2f444f4c06319b5236e46d89e8945b351c4884a278c8a2a6a4f2c2bd1235020e2748d27138613ac4cd8237010515a62b486591f26175421790f70d4915a632d8f8d13ca175c35244dd89ba2f44226856894330e6c1cc8fdb00262c9c007881916fa006c28085b31d4501b61d8829f00da09ca4f6c4e1027e0d0c4c0865a938b0e6c1cc838f1bbe3f6c009800f10322df4349801a9353145428b80729303145428b8074917f0b5c54e48b9927a433c483489990be2b0426d48858ca2143c26d40cf819e249242fc9d5047208bc6e08072909720fc2a1845100cd20fe2a3826f0a8520ee15e8ed2906f20a409e8641095e01c2414c07700f231da408c1cf060d200618f8ce681ef3f6407b89648ff3039418347c792f216cc4b546cf90c6227446889b88d2b217c44c88cd137119d622e85ec8af315e449a40578a2e015a322d0ab069d18ee322863b051e0aca31cc4eb14f517c652985f08c270b546f741d783ae089a2f8c68d158e0e242d4891a89f73c6449844a58e4a06ea23eca0d1c6e265223cc5630636039a22fc08905690d36121834c867b138451a84da866706b473042f98d4a117c69342cb8856349a140c4eb1386296c0fac1cb0a89076613681d883c70a3c110416d84e20e32061d11b192d028e34d8d27085e3d2a041c08320dd00f63d3870309360b241638eda80532f9418840218cc201ac051833303ea00a40518479004200f469c866100d6030c32e8d0b0d7a2abc595800f002220640098b2716fa203c3bf876f0b5205b2061c1f5004200a40518479007a198403582cf12fe120c69c81e3063a25ac67f8a2d0d1a20b43e787a7158a1f446908b7b1c020f9404b88e1122223ec061883683eb00a4051821703ea255210bc65d0d7a31c20fac029014611e401e831b0042198403582cf03c734e44b581d112fe1a3441687cf0f4e2dec05b8c010609074667f897e82db2c0c0f2882d145a2efc16482c703c610942ac40f7920e25a48798962814705b4014803d0042198403580a301ee07420b6c66100d600a401e80211a72028c07b8fd902da11f42418c3503e9081e4ea8dc1101d07d62528823118224fc2fa8a8483870b24368416d92ca25a43fc893c81ef0b3c1bd86b90d421a8c64289c3135209945058aaa8147008441d403d8cc201ac014803d01ee2b3c05140f7859e146c11f8207161a1804008813d069e0b2c5d940a38052198403582cf01ee193c0518107827e1954083859281ef00a401e84790042198403582cf040e0be40e18017092a04fc19e80f70cb601e414080d503ea19c40b68675222229ac15982171a3507d61678207067a01e414080b703ea0c0217cc66100d600a401e8207059e11e418d901d03860cf403c82f905023edc05b81f586a625545bd87a7105a07d219ec13f074a003c4ea834b00aa286217cc07905020bfc17c8a0a8503125454d41c38cc201ac014803d040e070c40842078c0608f458641c3886e00a401e866100d6070c03c820683eb1a444bf41c380260e9436780631f75028e3e38810807b0084330806b00520b3c01e865d064a1f1c0518981190e31740568b3b001e0ffc3d5861d101902b619280111fb62f1a051c6b9162d00f6010866100d600a401e86550a32146c05180ac82db04fc083cbb3085e138207bc79f03a609b450540a3859e0dec07b9111199601cc05140f7938621d42ea8b5e807b0084330806b00520b3c01e823f01ee041c79c81a702da07bc14b8299188505b64aa859f0cc201ac1678fb706360d4c18280b703ea33344b441078cc201ac0148021007a) (q (ReplayFast.packedGroup 6 0x25b415e845317923a52016c01700da1af435c865d091a012c01681f3014e0c9430981f103aa0804192808711d624540be80f1057a29dc1c78101178e3012043c475010e22c443e88e711e2102c28085b3150a06662fc8bdb0b66140423a817b0dfe1bac022841b0f1a1e2c6248a7d13461ff43a98b731069021e0be80f1010e16cc634891b13ca0664080408782fa11d45ed847519fa2a142f982070a32021a103c325141e202c6ef813f14b9080619288f5123e05f407882bd14ee0e3c0808bc703eb003c009801a83ab123416782b70636196c61082b50cf22aa4259410588ea1efc27e40a780da1ae435e8fd91a721974053901506d60af408282bd06d60754429888d118223ac49f893d0bea3a546578c9501821bc20eac36b08ea07d40ea88f283eb17d465b41d582fa0af44ce80f10be63abc53b41059a722354450886711ea25044b2896d0f22114c36c8e9507d220b40608e5b0e061bbc0d7846c814f01b435e8d39005a005c167831b020a029a083cc130fb1041615b8c2106360b3c35c86bd1fb2012c246810711d624fc49e817d01e217d460987130fb21fec08289b50c4202dc0ed829f096a19e411041078d721af47ec82b718421974045899d0be6081c22586b706722a8a053c8d510ce23d44a08faf12ca25b40788c130f621f6426284071bc22a2a016c06d0d7a00b4053810683330e3c53b41078cba041c4728907120223f40be80f10a0216cc15e8a77133a05261c78ca8820f0aa408380ff122a222c49e410791ce222c47840ff83ca010c1008737142a32d2053c04b002e01b435c865d091a0b3c32d80a7064a184c6758a0f01fe041c03a40ff8cba0b3460240a780da1af435c8fd909fe00b402085f505e10106479893f15ae2422016c8f512822594485850115ad005e00b803f0cba131c343831f00da1af435c859120e626441b580411262249c47f840b055207943c0838f0d6e17cc0164041802e00fc32e84c70d0e0c7c03686bd0d7216448398991093203f40a48a39091a03fc0cc85710a26196c05383db06d628e460784750722102c20a878d0f2a294c53f87670dc636dc02041999fc23ae4416882f0eba30a463d910481ff0dac27a8391121613ec2b8885d0eb61d741528a7f0ece1dd4020c2e505ce0dac77f88491f9605ec0c48d10802f00fc03686bd0d7219742468017126a25dc47c839102fa2d9407887a50ec21d7407f8a790eea25a40848b610082243c2e0868081670e445a7408d8c8e292a00bc04b007e01b435e865d091a005c0ea80b3011a1adc10b8f310a26196c0cc84e1089616140fa42178cba01b401f804b002e02cc04686b703aa1af424682170a26040430590e70cb5085e025803f091a40541b5821700f6119c26c899f1842005456381cb03e220bc419821d18521b8c14f8b351a05085e01f848d03c61db430883d30cfa0a3c7f6821d1c5a12d2046c48d1f8602340b7844b0396085c28985d30a89085e0b7903d067a145441f408d9f8612341ce808d07920a3433e821d0396112c61090088167075403686bd04e600fc35c865d091a41cc059832106d6144c343865b042e182c30483ff0332136c22584ab107d066628981310276320c0cc82d887ff2df46978b4e842f144c35e865d0d6e0e3c4418a390b3e174c36f844b024e3c7483441d580da1af4139804b0cba123423c83f30166144c45581d50202104443f87bb1cd61eda0eac513115612341f98fc3082221fc2b540b384e63f8428485f51506085a00bc06d0d7a09cc025803f0cba12342c683ff08061adc2f98681016601dc79880171bd2075449384ad1259075651c835b1d6a20b441987510dc6235c74a8a0d016e06a425b867d056a089c0d08fc4802f005c00c82d919d502ce246806d0d7a012c340865d0d6e00fc22f867d0166197435b81d50eda012c24689c50eee02dc0d484b7043a37a414780128d03197435b803f0636117c03b8f31056a33c40f8445f8d6e00fc0f180b38202119c27080b3133d078e22f876d03c5100e2c68273071e170451c81d5105a20bc41987510eba1b8c46b836b16f20b9450d8a51010a21f40d785012242100a2e0c03f091a0c6c1e4807702de0ad42258b4103e10f267e1839d011a1fca0a4ca39149a26fc1ad83911c4a34bc28085b3132e211c44083c90b8220b404d87cf0e0605241df8526888f034c25b414986b60bb474a83c9105a05242234591898e123479580df063a3f3c263831d130602c4343458d84e6237c2d982e111e10ffe1398e250a0216cc10b8eb506b620b44178c0f0eba30a423a8b651a0109ce47a82e1126101b6139865d0d661974036832516560ffc374838f0d5e080c2f98609056e3c0c6028ddf01e23df43af876113b21c8c66342738cba0ffc37487e300da123463789ab1a561abc01f838f0c161a041ce816f09c2136c22587a50b0a16442c684e70956212c1c38773053e09cc0d48777209e42a42d981d48eef28e441688330ea21b8c54d88d68ee727b43b9877714a630a482790a9206a16cc2f749ed9dd2235a3d2c93511f21e9449149c5947220b441987510dc630ec46b49ab87fe197401f8b86895b14044ce43ff8cba1acc1ff806d095a030c32e87e30d5e18244e243ff8cba01b424684ad0c260c940618b2b0fc60b3c32d8ceb156e13fc4d586b1020217cc40c800f16fa) (ReplayFast.packedGroup 6 0x118c033824903320ac40de86430d52123476484b30cb637b40d081110439066669c8198823f004408f41518c0a262c0088b27103205443ec4113802e189c24684d909b604f4471813713aa00ec35b864f0ca6199c76484b3102e37b40898111034e109c230846300ce08cc17c834903b23eb20d3c011164e20640a8c7ff101d01b60ea848d09b2005c03686c702a2069c85d903d0739069e0a8806d002e123426d812705820b320a8c06d002e1b1c0ea848d09b2136c4ea8137027a238c16582d50022119c213898d0d6a019c327838f068a0a9438b853b038a069c7d681db023a0b64333881d102a30a44ec89a320ce3ec418b411d8cce207440a89d913463c047e3406d802e075424684db09b201b401f811d04622b2c84e8b8d1c2a01e463284cf089a193c32980ab03f6018409a8151048a402c13981c70fad09ce51c88a30382069c0ed8c8d0cce0e444d241fb94b6019c352826d0a89047638b827280db31bc00b81d5091a136c26c89d5026e04f447181fb055a0e3435483390cb61a9427f80eb0b3e296c1608ecb1412159c28e8ded0cc606840898111103a0ad44ec806d023a17d4178438d91c60d246938427180a004459642ad867e27bc35241d583aa005c01d8627091a136403d8b8d00ee136c1608219051f181c03d8399026e217c35b8653069205b41c689e903c70ab40bb41d5802e075424684d900f62e3415241d580f6103c24684d9171a01dc26d80171d96282410c80b702a602941cc885f1946038c089811103c6075452d89a900e615242a181c10add078e1cc807700f634e42b38663103a276414785f303c6154c03688b91d060bc2147c6b70ca632cc14743798ada1562118c48d05823b2425984d9099e0374069884b0a2a145c3db823110150cf64f086628647123476484b3099e037406985e9180e150a190c81b1006202a17cc2b1044609bc31f42f1927e433c484423985aa004411c8fdb06910b6618c8bee859b32343338817103a1d9c4ec90671f8e0e447e542cb901e006c4068f4510350a961608667103a27648338fc7057a183a139c2c104e6198c646881d13b208c47e3428f84e6198c40b881d14fe27645cd8fc684e725bc4ba89670b42250c4b7808b12e9085e4ba8967170625ea036c11d00da19944b78967121a3984490406d902e207453e8c2900d9081e24684d900f601dc5c682188403168473441e1976e24d20ccc663102a268c40b8a5314fa08040f08fe703322c0c48e41e190de2374454894512d2248c4878f0108ca14ac73d81e107d226e2100c69112d2248c2328a4883f70b5417e41d594b61a9416582f883332c0c50b417788f618fa0acc96f12ce16a44bd411f9032377c1b58a54823b25d44b2896d123e2d0c48540f9872223a207bc17b076502e616783a306ee09841a740b184e625da036cde50c3e18845f390b71836384a015c50315cd007e24681fa802f01b435c80170056007c32e848d064a184c05880871031007e03686b900561af44bb894508ea102c833882312e21f7c5df85a50b4e14242fa86dd0ffa2eec615801f09f901061b5883a805b0dac4ca82bd1c1d00ae246865d002e00b402b806d0d7a1ae40158325156e02c404381f105ae0b3c602803900261dfc3b7815d0816006c1b584750082158c04682b51e0619f407888af07b610545b5878b0916268c533811e80831ae4246865d00ae02c419280870d7a2adc16b8013003611d420582cf02ba00e407d82bb0a262df415480ff0fea131c07b8f2f023a19ec05b8d5305ce0f6c6e7402b80da1af401680f9202a197415e802b011a066402085a30b7616e44798f0f01e229dc1ca86cf02ee2a1c65f40418082218c468893f02b223ca020c2bd06d6142475c808b1d2a20b442988c111d602e43ae8703091201020ccc2bd11aa2284433894112da23d40be80f114ee0e540ac85af0b6206643ad8a53198626e20ccc0f1057a3e2c0f381990e261ec443080b9023d06665298809198611b4377411f81e2047a0acc0f1057a0dac4ca8e95105a02e43ae8ac5023f101c020408d898e2002020c0f113263e2a015c06d0d7a00b407c901506d6197402681590082131c01585a312120aa40f28781071e0234654811e811b0af43ec87e114fe1d8c37182e7062a302c05b8858805728cc154802b197a24fa020c1990b4624fc6a5804111e602344844199946600ac49f8d4b00820234479415986d63ebc4b6890b0a120c8a07cc48d0cba005c02b806d0d7a1ae416785910cb6012c28a8479141e0de407c8ab4810f12340cc402d802e01b435e86b90cba123401684c7010e0c9430980b101ee056418f8f2f0072066630484351136138428c910c82b301b435c80170cba00b42c886bd010e1234309815d02b2131c07e82bd06d61ae432e81d50b660664515890083ab31a485b8907020207941c78780833311d4205848d0a0216cc053899d110222d40cc415d81620c9424682071bbe1464304889a82b3123403684c70d72005c32e8613016203dc19285910d7a3ebc4b2891f014e242c18f8f2f0072182421a889b09c204fc56e4039801e004c01c40f782fe05640ae84b4816301e459d40a78a020af45ab81b519ed021e24684c71fb2164480a8087057a0dac2f38fd9098e1234053831f0d0e02c425b80b71d29029e7ec80f7145628ca043c36b12ca))) (q (ReplayFast.packedGroup 6 0x1dbc40c80170cc6205c40e881514fa2b4c4ec8a67041e102c08e84151e060f6c06f8307035227345348c68810f182421a89f9010d038e23a82551c0a26846b88279137102264ec894512ee102c55c8c1d08ea13fc5688968807300e40448663102e294c81a80390cc6205c52990dd0072022400b8035124621bc49a82bf0722069a044c03f006a12342728c6f09b6314426c819d085e04c4619813b00ce266c28d86a52082047c1a9826904da1a9c38b865b1d9212cc15d819f01c6044471f821d1df500e601a820302fe016c01c85f30c1202b42c1815d0026003c15e802f180a198c40e881515a627644d18a67041e28fc1e089f3181100e600b8035040605fc3638061131a0a4c35a864f02da320c135826f0736226c11c85670072022410e82fa82ff13942eb8ffc80b7005c01a860b00ee0c9401f819d04ea1b1c0bf86af0d6a193c3318fd7102e20742cf8a5315a6083c0de805b0cc62054533881d13b22b4c40b8a531d6a213c44484750816289408e87b4837b005c01a8077064a00fc0ce86c70c161ad41c7817f10de24d416281a78cc62074569820f102a268c45490df073e0f6c5998c0907be25a20cec48d09ca3c246288de907f236b43ed417f928a05466168926823b102c0788b31080e191c047c48b1ead00d600b8035011e409c01d8943081625ec4b78509023a24cc0a8819d09ce3084124817f0bd21f2c0e7854b0cae2b2c18281bd0eea0fec58581a6837b24cc3ae8b6f16ca069e843890c82ff0b6c4bd894312de2364452817f12cd067600b848d09b2136c16082071596113438b8b8d213a12d403c8461099e07641ce90a282a3005c01a811d011e25ec499892111b222944358370823b00d400b808f204e00ec4bd896f12862364452811d09ce3084271824902a20b6c0bf89670f96077c603417f88162c0c41687cf177e2c6460e8a8b0bf608b20a8c96f12f6142446c886b091a24840ce8ac7057a20ec416870301321d445df848917a606a40a88967118627f40d38c0682a3102c4c98a8a823b0ca401a8017011e409c01d896f12f614244a188d9114a123426c84db13aa107c09b813d02a20c8c160896702b224841478995194a1e44416882f08c62efc3f48185157215fc2fd8d770455023e01a8017091a139463786bb09b6250c4ba896f0bea11d4272850911b22294246840b19c22eec3ef8bbf142a1ff420a8e0518560f6c15182c11d9637b407e8b9480db154420a4035811e00d401f806d09ca2fd408e8aeb02fd066615881c9044505fe2718c2109ce123413f86910f96073c28b851506a62f341d5411d80da139401a894512e21424205893511ba21bc3318817103a27641bc408f80da139401a90ff10de23744a28971124624d428486670816205c40e89d9157615642fd8b90806b01b42718c2109ce005c08e84ab096200d41678bb3083202e41d18303073602ac0e4817f009a440201ac06d023a005c27284e31842123401a803b03320e3c0de866711860fdc40b8815023e294c4d1808f1d22069e09f88db173a1384230863f04be09a4505408f9246206c7be8b2505ae04fc47c80ed011d066600b803b0c8206f433388c307ee205c529811f1df100d603684e5093206641c78034833301b427280170d8e047461086410d6a1acc2f9864f0cce205c40e819914a6276429d83f720ce3f1c1658995038a2ff208ec01700da13942718c2109ce047401d81a7071e07545d981e1118627342a541e1859e199c69c8249102e207452989d9045e08c469c893f12c6102c17881e1145108c63488b030d1a0dbc49e85af157617ec34a422f928a25a42058b571452243c0f0c1db056242840e4821d0632012a0eac017007606f4461883f0a9614541e681cb04c2282c28b8346837b06f433341a7802e00ec2468641034e0b3c5d984190692037c117826104be08cc0258f4d1795069e33381a70c9e20fc0dec1bd0cce17c440b41bd9a72205c43788dd128a248c4b4840b057a392c51441a7902e294c35b85f3033220fc02b85151df1066640e89d9102e294c871853f127e30744b1411d802e01b461084e509c6123424c86c703320e3c01a82cf034e04740ef864f037904762048f550b3e04720dec98d0cb620f44c081a79fb204763318817103a294c4ec868d20cd00d608e8667006a205c40e8815104229fc4ec89a30dc6419c7e38ff506d63bfc15e8b2503d20b9c5bc814b012635a20ccc48d0d6a1acc320864f0ca6420c5d98349045e08cc23486108227013408d406d8226005c036803b03aa123426d84d903322b2c38b909d171a113403c8461096a133c0d381bd03b3193c32987cb05b2019c15981350c7e150475641a7802e044c0cc848d09b21c5c5c6806d0c4e00ec26d8127034e06f67e190a2834f193c51c8667102e2074529876713b2069c0de89151226247477a85751d6906f651c8a7f217a294c23e88bd124e24bc2058509101238f42ac41a7924624d41c881e11b22199a0ccc01700da189c24682c10076044c1188b890b15044e00b806d0076123426d84d9026e044c0a8c48d0e2e403487e85e9023f145c0e285448227123426c81d509b604f4471813713aa005c036803b0c4e0b040898ec9109602dc28b83208227005c0368627091a0b0426c81d509b604f4471813713aa00ec0a88113071e0d0c08f842708c2) (q (ReplayFast.packedGroup 6 0xdf444c885f1726049c0428073030a02040438965123e0af410ccdf70d910206040891c810f09d45eb89b5098610940ed835d053a0a7c7144045810e00fc022860703b31aec0ec8ec1051a18f431c83a0808b005c043803f12a2011410c801712521d143ed89170352277a10cc017129e25444948891118a215c4a682178bea081e335881d102a27644d183c10c61078e2fa8663102e20743f289d917ae0f0425e84430ed608a47ff4045802e25440438929118a09d444886ff0dd6215c4a58663103a205456989a316de2d94318804516e224e20f0c6b50d6e193c3288e02810f005c0f0895080b7016c04389c283c3005c192894d0732076456a41df929a253c2fa8951112223144a586630b42207476f8c2913b22dda0ecc60703ab1aec35a41c58906205c4108a310dc634840d3c865034d06762418667102e20544108a310ece268c53386e314c238044328ff50dea263c37d8721025606741628d1d037a2d9402886ee837b0d5c1d8824b0655014637a870f0cce205c53f8a3100a22bf46d480c9030e2c6a0d3cff50de226dc1ab83b0833b199c41086e3103a30a440b8a31126224b46908505136e18942db83ae808f0aa402341798b9e32043ed41778e36192c245846d0452395a0b6c40d13650576167865b180e04fc5328e9a82a3081449841478cc620744ec8c29102e29f44a6894f129616847c28b370bea26d45788b8f0c42141c3c482a70e59050620684831cba079c3c18425119e363a098c8cf0fa1047e4ff894e823b167c0fc410180aa300a056cbeb18d1023e0e38f16810f0e647a7405b90be3b9a01ac9e5181217d41e040318bea26d4310825115e9005e01a805b0bfe021c01f80170a26171c1238d510b2e151431f82890151005e00b8031006a016c39f897b0bfe021c499803f091a259c047807902a205b42738c2109c624848388c3f08f620b431f87510562221c486408f802e00c401a805b0e7e25ec2ff8087126600fc246808f09ce30842718c3f015a10d410a815d0b32193c490822502020e3c5ac40ad83c63292047c035010e047202dc0170062021c499803f006a123402d808f0a2602b42738c2109ca320c4bd85450352073c4288920815b314426c84db085e04c409d80671906047c409408f802e00c44a1897508ea021c49988d9114a21ac01a857112ce14040478c2109ca09244bd85b30c52085c3468e1b07d2209c41885f90eca1b744c7873d136e13f41628e3906ca051c198408f802e00c44b3850100b6250c4ba8475010e24cc01a848d18a213646f482c10816248415f808f0be616144ce8c1d0b661f643ef897b14fe285476586a5082a02dc1a98140811f00d40188c51002e123426d813b1026146c26c842f0262019c11a816f0d6a2e64363405b806a1234047851300b62664304889f1841016e01a808f0a26005c018894312ea11d46528411081621fc02d84e71842320c853405b810e00fc01a8017006232943058cd1033a25ec28989331286123426d821904820f6c02d859f082a248462582ec811f005c01889670a02250c4ba8087126600fc46c886b006a102c0ce897b0b6618a434682c507be20b450e8bbf011d021e0188035002e080c192808702fe02262c18ca480b7144c1208c830a8204d46238eac806300d400b80310bfe00ec02d808902da02b428985c7048e314c3e58cd10a8a165c19a844b048202a20b6c48d00f205442738c2109c630fc6c1847b0c7e097c134826713622f3403840ad811200c402d80350bfe04742738c21187e02b40aecd83091a01ec21a834d00ea166468280d90152426a0a8cc5109b2136c2178131187e4102044c0890062016c87f40ad8062198c40b8a5300b6005c01d80350e7e17fc08e84e7184230fc6c18393006a17fc05686b70c9e429a08ec48d18a237a410c40ad891a093c1468de90fde139c2718c3f02ed022600b803500621cfc02d803b0bfe25142058663103a27640448077015a144c2e38c1f0a8902b601a80310e7e005c01d89691516047403c80350e7e17fc05681e5121d0476018805b006a1cfc2ff848d02de04c435b8c3f1e66193c2ca84d50b1502b624684e10896378c2e682b10c7d022600b803500621cfc331881d13b200ec2ff808912d2144c2e382471aa215142cb8819055e21c2044c73f128a102c45488dd0c2e15c460e8a8b050a046202dc017007600d42ff8203010e01942e68a3508f618fc327865704d2099c15886b717960bea01cc1cf1ae900c601c8017006a016c01f808902a215c40188513015a0f6c4e68546815b147c331881d15a6083c40b8a53143e219c4988faf1b76105423786910d1a0d8c78340318cc62074569820f13b2205c018886712623ebc4b28a8b0a0215b2018c663103a2764569881714a602b45568dbf0062102c37d85f903d2156a056c663103a2764614881714fa0b6c44488df125a102c2f7912114022a2c37f82510e522bd2044c017006a00e402d803f015a123443788dd115225144bb84750816198c40e881f15a6276404486dd21be106c2f985f907b61bfc37d82c10dd6308457b84fd049225a4280847116ae1bbc0bc8044815b1234272874518a237a4160405b8072016c01a8203059e01941bb817f1ef244441cd8087015a004c00d803504060ddc03282cf1ef20e6c0438c0508ea4444009817f015a) (ReplayFast.packedGroup 6 0xb141c88cc10101080633388210dc63e14667881714fa168429785ab1fea20746148a3110ca08044db85f7131d08062d082011082188211cc037006639020fac39b1fb607d20b3c855060202dc18c8b6911d900c600b80210061046642b88c512a624a44a6835b0cce0b1440b88151f3a30443b389a30b5e16c46ed832e810b24d44978aef126100c613a801700620214035895112f60c941cc81190c0e00ec35b864f0ca2078c12285450482059c2a188bb12421164119c1c70ef1078e4bd896f0a12120c46c88a510d6259c581882d007a1bfa08cc97b12de236445289751f561b6c2d1882f0e0a1fa43ce89cb1621021600b8031010a00fc08c826303c608cc6168275109e222445e8667102e28c43e883db0472314c49742398a1208e2119c48304ea237443788a9126a0b141c88667102e20544108a310ece268c3718b6518e60c4c43280f30df61bd402887210dde06f66ec81bc83c7005c018808504c6046401f81e30a2608cc127c6630142205a119c51f04ea25dc46e886f1152198c40e88151852299c4c78b3d040b142c28686cd01e62b34720854d0459078e00b8031010a0464131851f04ea078c1028663102e294c7a08a5f125d078e4b881e312ed08be4b885090c6d04660428017006209d411782330c2e2bcc2b88119048f198c40b8a53209e198c40b8a310fa20f941f68b7b090620545338e0114c2207c4d1881d13b2294c52f8e75117a26e438286ff017a1e7402dc53700b6417208cc8dd10de22a449a8119040d08ce0428017006208cc62b8663102e14045f581508467198c40a89690a022cf2117c085002e00c41314085802e00c403d8325073208bc042860700761adc3278651046609041228543171a116484a42458bd2176c09b8884848301ec44c84d9026e2e3442542398cce205c5298a310ef60b24163898f0d9a1a447b283e106da26e2119c3251a72185c13a80170cc6205c40e881f1462294c4ec86dd1f3208cc46890b312e2258c1f583ed1cea1c1436787a102f62112119c663064a34e440b8a5304ea08cc7b28b030d221a341b685af0d2908ce331881d13b23e6440b8a7d064a09d446e89690b56071637d81c50cc6205c4b48a53090629141f58e96838b198c40b8a3114c21d54377825b04ae0eba042c031064a08bc331881714a60e64042851f04ea1b1c35986b50ca617cc14a834906a64134331881d13b2205c52983c1157607143488976838b120c331881514ce380440e8c29038902161cc86c70d661ad432985f3052a0d241a98663102e294c13a82310cc620744ec83c1090620545338e01102e28c453088210dc6021437f8537101108c64b8896d00be258a117c325002e09d4649808683b327f40e58066810f199c40a89a3103a276440b88c510ae021c3b582c7059210945d081a7861a1562043c8c510ae12246f084c0808b2534577894e80630114018405b8a02120c26180f30ab2021c4c940458c0e00ec0ec4031802e016c01f806b0062069c02282059262198c4b68509002e081440b41a780ee01ec30585130b9e334484990a71d6e09047f188f6808b005c022805b00d600c428f803f04ea198c40b881514fe268c0d381e3045e06a462c81cd188108be022889707b63d720f1c4830cc620545338e01103a276461485f51dee0f040e2ce0b0459069e00b8c8d00d500c600b805b00d6198c40f86dd1f6609d400b804500b601ac01885710906198c40a8a671c02205c5188a611346207c38286ff0f3a06540cec3910c62000c0ce419594622984241892d0a02348466c80cb025b0b1c29b8425010f0f94211408194c2069c4c74031802e016c0358663102e34e40a88017008a120c02d806b0cc620545338e0104ea00c4468892f12c6263c40b8a3114c20e440e24031808a120c00b805b00d6198c40e89d91a7220545338e01102e28c45308c2904ea17d4705808105b601a4382872b0f3a078c4968ebb0b4200c2040c663103a30a42fa8e0b090634e440a8a671c02205c5188a6104ea1c144c7879d03c624b43f3891280b70114040897500b60c944b782750dce243404387d91ff1021e490890d114a21ac2418a3114fe26ec15485f5057a3fe40968bbf1c1222ca02dc2cf06f6016a040c087032a0a542f98045064a198c40e89d9010225b455d89408103120c331881514ce380440b8a3114c220744ec8c2914fe0e64651832504ea382c117891d1bee24740408ca706ce3652117c663103a30a470589d90782120c40a8a671c02147c13a8abb045b1c143c488cf1eb906562648399064a01ec35b864f0ca2194c46d805b0d360dfc34c837d10be43f45c9854900e606545ea81c10571021e0228399064a120c13a8663102e205453e8a3114ce298470080870be60a546518219090623444b68963123a2ef44c742199a72198c40e89d9102e29f45188a61090620545338e010aaa0f0455c855314fe08b446a8965123e1bfc29b8218845b120c331881514ce380440e8c291c1601a44c786ff0e56198c40e8c291c16130c4ec83c1090620545338e01102e28c453089a31ff2329c29b82290282246a114c66310421b8c40e8c29102e28c453e8f85177a18940dc40878906198c40a8a671c02205c5188a6110421b8c40e89d9185229fc53e8325073209d403d86b50d6e194432988db00b60d4c34d837b06fe))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c18880f101e6192416380c90ab205b438440458a3e263c37f87050f0a1fdc2fe83c1194e14dc3688c0901e627cc18a83f103ca10fc48481cd074500d6333881f0dba3ecc2418afd102e28c43e88a6110421b8c52986911eca2c4c346836d0b5e1bcc02989b70e1a1e744c789cb072a00d402284ff0141043e4b88131021d05063338817146220843718865131e1c2c0a041318cce2054533848311ba00dc40b8a3102620e3c5bd8667102e28c441086e310ca20744ec82eb131e1c2c28481418cce205c5188a61102a299c241877b01960b1c15e84251f1d04c630286410d6e2604122854307b62912087c031002e2064087813d07360b5428b8351069613740cb816313f9016e69c8667102a299c01b81310cce205c5188a6110421b8c40a89a3103a276424187d115fa0504468896317f2016c0a3c8650109016e333881714621f441f28a531cea120c69088d115fa20544d1881d13b2207c1ca898f0d9e1bfc3be80bd00b505065298a3110120bac581869101963d9416388cd06da36a2098c667102a299c01b8817103a276453e8d3911ba25c44b485ab05d60712043c0171926005c4a68667103a27641758086825b253c46a88a110ce25b44bb85090cc61dec40b881d102a0b241638a3114a627644d186911eca1a341b68da90b5e1bcc0f483950bf604b2042ca531462120c6908e7507ca1b5c379870f0a6e0c4c4e880f30191011641086e3102e1f940658581019209dc6994035828209f4164908b076900a600b80010c2e00a40428c2d045d00a600b80010cc620843718815134620744ec8c29102e294c51886170d8e00a401a823914c208a4468897121660f6c022838f10ca2ba404085f90dfe1b3c1f0913081030f0470e9132808b25c400b80310c821acc35a864f0ca21844233846909b222ec33a8549038e0e2201ac04512a500a6331881d13b2205c5298a7d0c2e3f6469c8029047208a44b8823112c60dbc1b68ea722421b3a014c18f129900160a68e088003005c000806b000a234c4ba40058062000400b806b12de2364452886b00521d6c3ec87fb1ff22434002892106f60b3c2fa8bd705d6329c1e08035084a051404882c91f422e8c67290c6800b25bc00b895111b2229443582bd000a1eb43ab8d7d006b17d408f82eb1c12263c30f85a5136d001624189bb057a17d410c80048053005c0358a7d146200a449085f5002e254446c88a501021d7c61489d919c20bac1e086ff0f0e00d40984123839a0c6418040819242185c194801712a22364452886b0d1600d44b38081071e048c0a28a5b16f621d405b89c3039e2152091c5f5000a0b2416382410fc22efc37187fd023e08046d485a505460dd41d840058bea2e8c1888003000a0f040f48da9177e1ff408f40818992005c4a88a6504a204dc3538a5b02ba134c43a40358a12168429481a9211a2152014c01712a228c4452828b03ca3fe44ed8483137617d44da8f01177e1ff410c40018d16005c0188029006a2534431889d11a225b424181230076199c48e8817102a0af453e8a3114fe268c6fb8081125e051c639896303d20002040c017129a064c69c877a806b00a404080350a12005c333881702a2048c51c877a828f2bec09186bb0ed2193c32a89f1050502060148081006904b62ae8f4706210206333881d13b20bac46984830cce205453388171462298440e89d90a12235480b82c9058e10940d384c4806b005c42b88911926253c09189170cce0af440b8815104229fc3b389a30dc6234c49483911a3a2dbc84c83551cf636f46ea81e9055605dc3a34029802e00d44a68863113a23442418667102e20544108a3113461b8c014892f058a0e44028c20716ca34743188cc110ca020400180508053005c4a68667102a268c40e89d9028e329c1e0812d03d20e54014412d902a299c40e8c29103e205c468889d10c6263c37f877d0d9a04b4065851f0409051e00b894d0906199c40a8a67102e28c440f88d1113a218c30b85f30bf2263c37f870b0efa051c463812d04a20e3c12a85510a9e1314186876a825b28c424188d1113a218c69c89630ed6032c690812c828f199c40a8a67103a30a440b8a3114fa120c15e8bbd040a1dea01ac017006a051c11c8228828f215c4628891042e24a208fc2a70b4e188201ac035002e051c335881d103e276453c81670472005c561866b103a276440f8a79023e059a12ac66b102e28c441086e310ca120c40a89a306220c5c16480f101922bf2128ca650d6e04dc3278a5b10ea369c29a416786f60b3c4da83cf039a059a0a3c03505b6185c00b81470472005c16d8617028e08a633188171462298440e89d9023f30a477b85f51c1626d41e084831ff2329c0f4898f045a1c9c11440358cce20744ec8815006a047c53380370a3e30a42fa8e0b1dee0f044da81e9045909061e08993136908667058a61072a263c10085a51a7508067058a610c42187c74286f0828315cc3bd411f8c2e005c08f4035802e199c40e89d9031e005c333881514ce00dc56189a3103a27646148817146200d42fa8e0b0402279448d8ef717ae0f044da839513ba0502100c667103a30a430b85a10c420a8c10c40358cce20843718815134620744ec8ff5040200d20efc13d07361adc328888509d2136a0c7c6171296077c2fa9078806f00dc019818e8103) (q (ReplayFast.packedGroup 6 0x1312035c2cf0606327c070826f00cd016e51d88fb0eba1dd45bc40518d5605ca022c6530b3a068c59186b6807f144c6418549039e071c5aa844f00cd00f6115857e8077255424f896a806b073c2a2403191d22be4489402f839627f200dc1c70411005e4168bbf17ad004e2418667102e29f45188a7f185e37dc69089b88003005c01080008023403c555400f8bba18fa000c017002601ac00080110a26005c007801304c600fc127801b1269004600b800f002600042b88010805317e483c401184c6004400dc667102e20544108a310ece268c53386e314c200dc162839118e63fd4432831303d2079c4c780f30e3a06f46d44011926a199c40b8bf900220e5412340118906213c44488bd126a24b43338817102a208457e8a3113461b8c0a387d0801f0004009800f0c1210d47e181e0801f00040098017007e027c000873f001e005c0098011047217cc2b88663102e28c4530801b10421b8c022401b8cc620544d1881d13b2207c40b88bd125a0f0441c802f13260b246044011802e17cc42b88c51122081c494400f80260004018800f002200fc00d85131845006e00b801300021cfc33188210dc620745698239071e15c47fa803d00690046000800f0062004c1ce8e890022107c1c7801710ae23144488929058a19ac40b8815134631cc18981e903ce03cc21284bf040e27742a783c707b6093400d40119fa621e4270400f802e004c000873f03c200fc35b864f086e00c400786b50ca2194c00881850052308c3318239103a20843718ad30ae200ec022c03d07223fd201ec663102a205c5188a611346207c0178d1d03d2067201dc73f006b24c44968f5b124d00be1c88395131e1bfc3be81948053107c42b88c512520e44162866b102e20544d18d1d062607a40798425097e2d9c28583c707b6350c00dc94b07be24e2008c03f03e201c46198091027613ac34d8b990cc602a44128817102a207c51889a30dba2b0c0088b7b0fa202dc05a830701da28e472083bb062a3ecc4c9401192520e4445388cb01ea086c10e811502e5003e0598b4f0f56003c00882c50906006c3b7802f0efe198c40b8815104228c44d186e300a1004e0008031002e004c01a80890c1210d44fc8ff11fe6138445d8137027e019c0148812806b011401a8ca510520e6c01e81de805314640f640138002016c041864f0ca21ab4009843520fa1672009c05b07360e3c00b8029006200045a98819001e004c00884830ede00bc3bf803b0cce07d440b881d102a208453a8afd146230a44ec89a314ce1b8c7ae886515d202042fc8e43131e05040428204810700a400080830c1210d44c689f91fe208542708657027e1b4a041c05b07360e3c00b8029006200045a98819001e004c008876f005e1dfc3338817103a20544108a31185227644d186e30fa2219401d898d03ea17cc574808080770e6c40c801716a6199c40b8a310fa20f6c1c788210dc6219440a89a309062bf4007801100261dfc017876f00762fe40428c5318d1016e00080830c9e1944329805b0c1231544cc805503da3de202dc083005219040008837002e00c43d58819002600443b7802f0efe021c2f985ff0036016c28f8663103a276465383c1102e28c45bd88210dc620545338c291eba3d84050817b10ca02f44f984cc8143198c40e89d9078230a470e88151346205c2198081072a08b2043c8371032194c328864f188608dc6f3819103da13e2041c02900021adc77e86b280b702b440c4035808a182401a86ae807b04f4257805b00e2163c45f40298002011401e80290992144c355805b810615a2014c001007a18242f980290062198c40b881d13b2016c1cd808680b7011401886b3010e20a409e84af00e2125402d4087878228c4530800f00260044593877f0a023c9c41c405b9f1a028c888403d8002011401e86b70a26173c5c28597203637aa022c6510ca6030c7c686a9199500f60ef80010052198c40b8a3110421b8c40a82390d6e1abc01e8035886a27e47f88034807b2e141c78a6109061cfc34583290062275c0fa8fdb001e004c2808d210efe2eac43282bd0de2377c1d88ab306ea1a9412489c2806b3fcc7c68697046e1662014c031002e00a43048b530f5620a409e84af018601c44ea80a30b26020a014c031002e077c01487ab0c9e194421a8e03018500a6018801703be1adc35787ab086a27e47f88ff309c21a5c6064001802e00a44a88031000200d44b7850900d61f644bd88d9114a21ac0228921007a147c043882d105e1e9c3f487d107b602844ba803b00b61f2c2a185470bb608ca02dc0170caa016c60340a19e8a168c4fb40879eca0bac2ab403d92de14244bd8483114a21ac4b381e3160617ec416882f0f4e00f43f487d10f36272c4fa4045958e0af45a5403592f625bc00b89511462294c5bd87d1158e1a443468a5f0db602dc1ed892106a6167c0ac893312ea0b3c1838087038e073c6528ff11c66301c01d85428053005c0008029025a00ec022822f006a30b4497403581422bcc1178667006a205c6bc8888814324a41c88118810f04f41cd834a80b7145c5ad4045802e0004014812d0076021c02d8017025a199c40b8815103e28c453386dd006e043c3e88fb3006a120c57e80b70cce205c5188a6110421b8c40a8a67134620744ec8bf9123a01141ca81e910ca) (ReplayFast.packedGroup 6 0x58c2f085c900aa29ec2cf81830c0e069c03c8c4f18c2270c35f82bd034608344a58231120508360a38d391a560e6c3b589ad12ae1d6c39c41a3989e0e3c42683910862055c319834b0346090a102c1630bc2270c4b040a3926e0afc49240758d7e058c2f08c4f138601e42e4805514f6177c0088c710e9e2584039814700ea10f416882d300e234e415d864d0e0e1d8c51e8723116e1f4411483db080a028a0cdc64d0ec6081203ad00f00ea066c24b41e382c617844e1865d12c1058e0f1865d0d7e1a7c3508079041a019427484ed08aa04c40b18011042724dc4b58955058a18d20b1c6bf02c5044e08984ca82c7058c31d80370709083635f869f0d42058c03382690d7e0f5a0f1c6bf0d3e1a840b181e30c5e019a0f1c6bf02c6019427684550c7600dc638838480f31afc2af85d903c601e432786830d3e1a840b1826900ce116422a8c27041a18ea03cc5d90abe1afc03c41e38bb2157c35f869f04260f5a0a9c2cf06f621541a780a502a6078a0bcc5cf0a26002c0bc817684c71b843e6426186322ffa050c6a301421a82107c383041d093648c8001124907160e2824c83bf077c641425f939e241212ac563170d094616882d300e105de0bb86a4807f0004279400983c2173c58a8a130012058c01f40358bca00d206ac24f01aa04cc0b58a6a849f0c7472340e78ac6012c073424d8a26173c509869f02c6019c13681731c2107162ea869f13ce11640e2424785ae01c2122c539097104264a3897908ea12346248751126e0d8415f82e7016e12e41ed8e2a819b04240858093019909063008603034d08ce36683e3136d08c615e8ac90eb2273a117c2cf069d0456416810f822a043a116c6550b2e119c2cd422996c6131210dc0dd02c612d210ccd270d7e13b464441fb898e0c7406f812083d31ff4615406b817a251c4bc8475063e131c0358687100225ac0f4850108160f6c20a878d14fa2f0c4b0406b898e251c205897908ea193c32881e907b610543c58a0719c225cc4b084e518de385433680dd13361f0c22681fb0e2d00de01084f100d600da0b7c34f069205bc1d2420f990a1a8201bc021129200842788011017a197435786b30be60a6c1c7839b034e278c30481311232086401b88ef02622ed44ab8c6d093500de09887a30f521eb451e8a0714ce274c6148ad30eae08b41148bb512ae00dc1078d71057a1d4c54980291afa26e210cc0fd04321eb45188a3d0e321b8c3df821b045a08bc114c22911e508be43b817d108600cc1da8b7909fa0c3c1298416845b25b4114c2bd1db1086e48f88e70f9a245210cc919160e23ba10bc4e70041035e06b8070842b0af45e0420798a22754038420592222dbc49b42018926291a0fac23f21a107b624a849300e1065e01d8e6e8287308426c40798d3e150c22c8a9880ef37d448240739f861aca008c011002b005403b89d4802b00540108011802201ae35c8960802b005443a801106f601cc52d85e301c201ac42a867d0a8212ea039c079002a21d40a18073002221d435f86b9032e17ac22d81e9941225820cbc99b0baa03847bf407380221afc4128073059e0dec33e8679060201ac02581970f3e175412182910441050e0088079002a21d4167837b19460d3c0b78143060601ac78284511a81050e167834f02de19f40a1848f091a3c1477584ba828712cc25a845b0c1901e600a887500220b3c1bd806500c209942f2806b03c619f4338848d14123cfc32d401580221ae403b896080230dec3518015002201de2728020802b0dec35086a308ba0784167801500ea31fc0338b29014a2ce203ac06102c22c72008c37b0d421a8c22e81e1059e30f41328c4f00ce00440b08197163901ce167837b063a3c4c18083030042036c06881e304c2019c03986a108ba1a8a039c2cf06f60c7418180db1e26008406881e30602065c13086b900e601dc121899b00e2146403380790d7e10b45e24073859e050c32283a514d501c603a807300e2069a0f1c2cf06f635ec65141e1859e0dec35086a31426296c2f28157201e071c29941df8a7a2ffa0e2c5cf0a2637ea0bfc48d09ca05fc6f341bd95ae191c3dc41a794060004698419d83ca0af40788a6d17623e2a0cac64f0ba62c020c9c685157e1a1a079c0f313ba156c2ac85f91acd06465478ac6804f009c68c418f8ca619440708f0a82ef1164183900f096213ca0b6c05502c614640b6417380aa058c28c854902db11641e5910b00cd059e24783f7097201542a4415d9192000447040ff855203fa0acc45909ed054603084f6828f3554000813082830d3c1a4816f1ddd04ee4ab895f0b522562098c483129104b65178d1c823b0af408e4125924a39e44bf411d86aa361458f411594ea40cc15e896b12fe2efc3a8811506d60b9c1728501016e06a40da89110aca2c84343896103b6194410d84b50562308208cc4c70922111a08ac10f12d61d443e7831f122206d45e9835306d625fc08a86a115c61a8c4bc8c4f1836175c4b941158ea225ac18f8911036a2f4c1b5897f0e661afc74f8978821f02f488940f58b6a3dd205ec02112c102ce08e869e815b14443b540a980aa36ca051c6570cb20f62050c45d09e501fe000807e81130234026808781c20c742638c15024902164a388fb12222a843238ad6810707944f58b3e8103192c16482c7084a))) (q (ReplayFast.packedGroup 6 0x371c343808902260d4c057904901f61a340b8882d105e1adc3ae8c290be604220a1c05512c10426365910480ab174c64180550212008410b848d05e603840a18541096a194c33b8304821304245fb800112f9050e289848d028622ac0ab41098002173c4bf40558002173c02a810912fe167c19e410982120004010897c8213173c2e380550ba6167c6108001126e25fc49282ed021220b20abc3f300e1050e24684370285015664181370002174c2e7859f0896008402a81f506a625fc608897c80ab320c09b82010346174c2e7820702ae01c402a8161092a289a0abc2071fe210d42708157027e019c1778070835712c44088c2083470b54123416994ae19a2063c085105a031c05f87a70e063d8c28581b081bb037427384b4823325e4000895a810f037c18e84c7009a021c5ee81fb02d2046407d888f05a60fe470c8c9b060904660fd831d098e2f740b4811901f5068615e85011ab5067e0cd837d1382313c34f419b8d4613bc63f419183221f4208ac36b057a2f8a042ca9705c902062808bac80d7000401089470102193c329806b009a0214083c087098e037c3e2406b802a00044bf897309a225ac035810718390206000894712e61424010801512fe1644025808112d604545f94081800200842c8808111f5045601085910096000447d8947022a020623c8080822b00044a380210b2223ec0358081837a2442035c001004201ac26388fb000225cc00a897f02ba25ac69c808080d70054000897f00d600840ce800112d634e40ae897311f6020658180f112e617ec439882d0eba2b1404089470e060c54045c4071bc101ae0008015033625fc492806b022a022a035c00112e60004492896b002a25fc0f981ad0bf616a40ae88ad011623ec419817d057a0dac03486e300d61d2c1db81b70555067618d848d0b22131c06f8f2b0ca6401c0d583048337000400a8672826b1b0c344408b924a07444ca406b932a0dac5f04015802a008200fc31b13090056272806b14123b2c263808b0d4a005452d85e501c2007a00ac02b00d62824263804b002a31bc33c84e501161a9424684d908a217ac137867d04d6088c0008d58811701ac50484c70096139424680151d961364637866f0cfa19e401580010d3203ac09a85891fd20bdc215865b00e20684045413589ca445a075c15f04da0bfc1c2406b802a31bc272802b00022b2c5728e15098e19e433e866f009601ac1fc80eb140a05541c2826d04d2088c6ac40eb8002139457283f70096123435280eb14b6150432d813505fa067c045c21f1ab101ae2729002802b00540008972802b0054015800112f1005600a84e5091a0004492808b0966385457281371bda066c4b5806b06662442035c02b00d5022e00084c7128e000400a84e50116167c2d086a512d6349c1be83f9003d066e1fc8a5b1a7902d61cd81a6814f345c62785e51e2101e614b81ee80df0dac03740778c12182c0d34037947a1cda019c7cd127500c62b185171e4500ae053802b0aca013403c819d033600c4447803700f200cc4ab819b0056159403c804d033a223c01880a700ee30742f989c7016901de0cd802b0aca01e4026819d111e00c401987d914fe01da0cdc19b006625220cec19d0d7e37340ce8011033600ac2b28079129624e448188ed12521404560419d8336029c0158565033a068c0188939120623b448b8f97079e140402182bd100d068e015819d0a0228e405385650346240474588e4834706742808a39014e07940d188eb01e2363418a41a3833a140451c81a30dca239a0d1c19d0a0228e405381b50346348c47441a383ca010c403419d8056159403c891b120e24f40ce88f08337068c0cd865d014e00cc03c86bf0d5e17cc4ab83eb09361e8c5038c1c834700cc49d419b80662582053c03302621204019802b0aca013403c819b098e223c4ab8905123212f4053419b8056159401981638c96191c49d89050dca23ba03bc91900ee24aa05ac92512d624dc6918910806f24f448a89271a462402019c6bf17520082018c6bf04322b8a015c0b50d7e00cc0188163006e368c64485c90b3e01e40a3819b124a25ac4b98937005624420cdca3900f21afc35785f31a721c043b5843113b21d6c1c888b9220a293c46540b580621afc01b8da310f600ce01881630d7e00dc3518aff1b4632242e480790ca2197401984b5098e0212019ca391a7219740108131033500c60b186bf006e3224018865d1b4601e42f086a315fe00cc0108131042500ce32884b5097219dc263804b1dd600640eb40318d7e058c01b86a315fe368c64485df00f200cc24081a3006202f203ac0b500e100ce0b186bf006e1a8c64480310b92115c6d181f306a6167c03c80751a7228e43268757146e39f451c864d0e0e1c643ab8763147a210c4aa83130066186c48a879911d501d635f803117522582018c6bf08ae00dc6d18c8902c61a8c57f83530bbe172403c8001006234e40d1848100ea24aa0d1c4b91dd63cfc5ec418396c60dca018c147000228e403c8d390c9a1d5c0188075872201d2018c031125101d651c864d0e0e1c8c3b1822909860c4a01bc1630d7e00dc3158b97040900de0b185e1138625840b185c90bc2270c6278079030600dc0f180750d7e28e422b81471a721dac3ad8d2b071e2d8c18941838d7e078c10289e300ea) (q (ReplayFast.packedGroup 6 0x42428b801a8213008403f80010d8207b408485150162136c45d853282132af43e5863b15c21de2080c00112fe0084589897c81870b7c79e4007928e001c4bf897d12f2030c4b581010b3e408c2898109124a077c331881d185207344888c2b12fe16ec2dc8663103e1b744708873115a0482084c97d0cc6205c5298cd4820325f400384d6818725f4003897917d625fa003c6c512fa001c061851f0cc6205c53e810100763fbc58b896082031b1400381eb12c1030e4b58a4312c102ce086815b16d9001e00389250d8a404c05180c312aa38343628007124a404c4be80a30186255449b8665102e29fc0808adf12d6066c63e835505ce02dc53e816702120f6c25580b282cf12d425b816d07f904064b980070d8a2494809897d0146030c4aa893706aa25e4080896b1dc2374c1ed80b702133b2c4b041019ea22582061c1f3126e0d544be897910e622b424c8667102e207453f8c2913b22c6c17381a9017e030c4b58101021225cc0d68d87023e358425241098b9e284c005869f02e62b6a080c96b035214340c389b50aaa25cc61c85f300161a7c4c38ada818724dc4be8667102e29fc6bf8b1b14fa25e44708873115a04240d784a3009f28c45a88868800f1b14003897301862582003c6c512fa001c4b584c912c1001e2b889790a3e001c49282cf06f6083c35086a308ba019c137810104ca327c0a98ca3069e07ac1c786651dc20394410804f06321b8c5164007857a001a027c35302ce013c4aa40078cca205c53f88150a060ca44708873115a2eac0038099090e0b9c4b0895506a6013e27286a2800f3b842818665102a2eac1df88210dc6207c36e881d1852205c3f28a7f0b420ebc0d781b71d561b5400387430e961e240eb81e306d235f40bd83ef076e0a8c02741d79c3a11040eb41e38a061bdc37987430da20ef417481d78afe17dc11540478de61bac02341bd83ae24da0d0c0190a3606c208ac1a30cb5031e4a38911018e06f447d40c7922202f40438925018e00ac4bf8115017a021c4928911018e00ac4bf82bd098e25ac2af836b0342021427f81e516422fe43ec41a18bd203644b0408592fe02142a240c7817a021c4928911098e251c4bc801505520794063896b0a2601140d081df841225820d0c911055206a443881fd0b2e1ccc2f981e8818f3834063416581be0592063c1e5036a06846b5404180822b1c1b582bd018d01be0d4806e83af2fec49241b18b2e166c2338438802b00544b9897912fe06c44178c2918f6251a0e2c31b19cd06c64b989790362005600a896081bb168406e41b18db625fa0c7c78507e101462d1805082eb01c4181405180a21b6a083c31d020d05c608c81ad000217d44ac41678002127a00bc0170db505960b181cf14c612dc18183f704a1058e18283090cae059c128415b989e0e040ad41358a2e04d20adc4ef189e296c0e7815b060e195c12883f70a91056e62781cf09de296c258815a82af029c1678157189e139434b81cf02ee0c1c0adc5490aee04d20abc2cf021a21d452d85e301c2063c1d182450cb505364ac83411209050e00481c4818b23bc0628948816b181405a8d2a807b0dac281817d0f222654416882f10661f3c3a88e5b0fd21b8c2938e4d035e2de456c83b70e8e1d2413d873b136603d41de835f007904fe67f868b000204ea09cc559050a154a056c2c70159048630c857d223d02160d4808481db127405b831d1ece1f14090817502b603b427e8c4d1da104d628a807082671f34493411b926e000449540a9833602a458a4117898e1a1a089c251060d043625381c7015504262db8367036e396207ac5050a52149c0d78232800b0aa40a680050df603d43c940fb8d72334a06ec5011d4500c600c803081b3123406e401f85a2007a055c48f015501c606c807081cf04cc03840d5827201c2069c0d300e103460688070816304fc03840ab892201c2052c0a500e102460488070811308b42e7805512bd01f61ca86fe80f301142b185cf0b8e01e404684c7063e197409a4079804e01542e785c70b3e256c48c895f127623bc23a8e86806f00dc0fe4045804e01542e785c70b3e257c08c89051232011449d4051991617ba022c47503ee1e4a013c079059e050c32e80550ba6320c2898027063611e40e680e719ce09542b18117021a0444184808d0a8e055481680450c1618240288d30804f01e416882d300e20b3c32c80551906173c2cf802701c20fdc25b84c712be058c084402780f20b4c0a180551906173c2e3859f0a26009c08c831d009a01f4167804d01b613c404480ab02ea257c346882d14a61d74082910481570594055811a81130b3c07d82f50a8e0f6c3e8894880fb0c7464180db0cba077c0ad8f67023619e477240278b9e015403c82cf0b8e167c058807d004e24d447c8579072241d2013c2a9004e24aa03ec8ff121e0e4403e88e480f302240a185d11766044c32e86b70ba2171c0a1808908fe2ecc08985130cba196c26880551906173c03c839b07320f740d380af09e2035403883d107aa11aa089c60b0c12161c0d3839b0691022604485130286197426880550b9e167c32d848112be0426346882d0eba2b14882840b045103ee3d187a7134620b43468578815f22ac67580708113144c0a1865d0cb6134464185d10b9e171c2cf83e701b6046418e824f1832) (ReplayFast.packedGroup 6 0x15220e0c919194624aa068c5150a2e03420dec5db0a9506b609f868c812317e4658408583b60214048823f1c7506ae0bd8dd70115057665d84c481ef0da407b41439562158c0a1406b940e268c1cb406180d60182027c15d00d6013a023c15d008d04860ae806b02410106035815d00810676035815d223d03d60ae806b01e900160ae806b00090666035815d14ad064e035815d047503ce0ae806b01e50606035815d1d31038e0ae806b01c505fe0ae8ebc82e7057471e401380d60574009416d82ba35720b4c06b02ba1bc20b3c15d00d644620acc06b169105060ae8374825f0574035886c824b01ac0ff411d82ba01ac72e411782ba1092089c06b1ac1043e0358e08821301ac36640f180d61b42073c06b13650366035815d131d035e035815d0dfd034e035815d0e09033e035815d0de901a6035815d00d1031e0ae86d68183057437b405382ba014a05ec15d0de502ce0ae89b681170574377408582ba264a03fc65d002901f60d2844f034101ee0ae806b081605a203cc37b1cee0282037c13f15d901ae44a80011159018616381c2804b0e6c1a48237069604bc0338b0f01aa14641dc805b0002266c2ca86a10be617fc35c86a700c201ac627845912922c3c32d8663102e28c42408349046e126c24e80b7004a2154181806f064e0734636895680df02dc18190071eaa074a012c663102e28c424d8025102a268c40e89d90472057448c8ca71b6a0af4368807d181101ae09790d480c30e6c1a5812f13361a8435c800112b9016e11f823701aa04bc216806680b3256c015895c80ab056c25c83f907ee2814089403d826a12e201ac0e700cd00be3ea81bf015500861fb80b280371f6c01a85cf0a8619fc226902d189e3fa200ac0bd005e005401e80c7004225ac2b180790a2615142a181c103960fdc1fc80ab00ce035c25a801b12c1008605e803d0a3e01544b08021091a3fec504405592c200bc4bc897f0b66140405e803d0042123425983db0a4e1f4c50a8c25128d00be05e80c7007a00ac4bf856500aa25cc017831f0326193c328865300b224941b582bd12c2008425984b507b602dc2298e9512d6167c0424059863e037c70c8f2b033a12dc10d8158805f0154063802f063601ac4b0405592c2031c01e8021091a12d405b8059126e3504217843700b623ec0be811d124a0384033831b00a9016e015819d01b2034c1c38c3f00ce0ac481d4059807a008424684b5018e00ac02c88fb063e03640c98c3f0c9e194c62889991446034c0d3823f027a3f7c1a84059804200f424684b5016e031c015897f16d21c4c53f8e79124a0adc101403d817a131c01e802f805e249201ec961017a00f40158015015219e433784c700961234678802b002a00443a2896b0a02008449b80c7063623ec113818116ca06a405b875b1d9229f4650403d817a131c47d80c712fe2584010848d007a00541708937056e379a01ec97f018e159405e84c700960c6c0cc88fb12c21234010806b05c2379c49b402f91f621cc4708947005e1ef43b8874d0e2200f40be8059163e25fc49b802b002a05fc4b0403d91f60b6c06381f3115a23840be8b69165e0b8c02d83b7072a01a43a587cd055500be20580f11346299c7c5808b166100b61df8d9a8043000400d896b018e00bc4bc8021091a13944bf85b3005a06742638925007a1f3c0fc83db0f6612da01ec001003625ac0178979018e0084016819d124a1394738897e805b0004017801b00421394610815d12d625e447d897f02fa16cc12480c703e622b41708937056e24944ca802d17b620b441780c108e61f3c3ae8c29106900be0108001003625ac28080c718420ac4271848d005625fc2b28947005e193c329803d00aa249403084c7021e20b458181bd12e628d411b85f302822ae40b387d9016e29fc092406191f6012c078822103b61bf459040558aca06740258198807b031c18d80ce805f0004063801b18421234015897f0c2e07cc0ae802f063e0c6c47d892505c203c40be8715126e0e3c01e85cd0c2608dc4d881a300a900f64bf896b10e622b44b981d1007900be00080c7056200ac4bf8565022e012c0cc822300de249200dc001005e006c4bf84e5138613ac084857702da06b401081cf0396195c28a897d124a244415e89a720260e3c02ac0b11ce500be000807f02e6031a00dc001005e193c28b85130036031c01080151842138c04681cb0562012c10e81f100f60a6423d800e803700044be8665102a268c40b8a53000200bc28989730d1613fc43988ad02ba1a3434885b10b5e0d4c02a8c2112aa006c49b82c506ca1dac37789b7090a10740f38f5906210156529868b000200bc3488353188a195c032806109f2082c0e781ab0a9500be017800103ae077c0108015184201540e5820883bf000400341d78002031c003402f800200bc4be81d7124a1f2c61089550cce205c40e8a3114a61cd46228abd0412150c48881a907b607940fe8a590936192c1d389a6805f0004063802f0041075e000836b03ae008488a41d78002139c01789fd018e06a4524897c835b270c084883e805f3084273802e830f068c1a741738ac601fa0b6c10914b6152a084c10909ca224a084c53b00020a04063897d0cce205c518800109ca25541ed8101828e126a00dc0010042001c080892512fe294c346859f03a2)))) (q (q (ReplayFast.packedGroup 6 0x1082043c507058e0c42041c39106aa007c41086e307660afc40b8a7f05ce052c1d88767065a2edc04a82770256033c390407f8ef62522034c92b102e20843718815134629fc1aa801112ba0afc30b83911dc6269c6de806907610186008895d0cce205c5298ec7090600444ae8667102e28c4030852509350186008895d10b6095c1b780bd0cce205476f83e50a4601845d5407980222fac4ae40738b3e320c60880e11c0d01c66878cf880bf0e6c1cc81a70c0a278c2e4864f0b2e0cdc350405d9b4600040f0837b059e2dd4050869d00f2403c18c879e80b3034479240519716333c3ee404d81e21e6a025c5150796150a023c2d11e5901161618baa808300540008010806f0bac08b40318902198c40a8a670a0220744ec881714fa2a4c569857108162d1c60e813901a61fdc2fe8475082a0f7c079402b89da313c27282350341009e1b68f7b1821007e0088d3e802f0e4449540118022256400f895b004e255c00b890502e20372008c01f12b6005c48282a9002a00ac4af86b9004e255c00880a9033e066c48c811b06a6388a008c01f12b6005c48282a9002a00ac4af86b9004e00c435086a30142175c0b0803712320044671811b063a0e444778d571a6500de015895f002a1ae401880a1028a1a842cf8949003e256c00b89050552009c4ab807f10b606d401b836700821f3c39987511ada362c10a8046808300ac4af80150d7200c4050807f004e255c00f895b002e241415486a10b3e06d401b8367028a216c3fe8b8f0f2617e408740379cb61dd43fe8bce80630d4c00f895b002e2414154802b12be00c448c801110ba046a018c02712ae00ac4af850106a6007c4ad8017120a06d415482bd01062a041c781d08057007c4ad802712ae00ac01b89488057005c482802712ae007c4ad888b1232021c00b8905004e255c00f895b11162464154802b0b6623bc01885f3008217bc49d4041855216cc03f87fb100a294c371862d0d1e34cc08d8353071e0b3c62d834919d602bc0388237047a076a018c2a900fe32ac5c78c8f023620141a982cf0dc633ac699838f06960d2458780a5046e2c72015c01f12b6009c4ab85b3002e24140b88bed171d007e00f811b1276009c4ab8501002e1004482401f802a1af41948072802f01fc0188949002e1ba4477893b003e00544ad87cd0f921b8c3e08bbf004e255c60e80410be605c44af80fb03360e3c02e401f80fe00c44a480170dd223bc015895f014e258200bc0170d7a005200bc01712be1ae400a401792b6009c4ab85b3002e24644ca882d14a61f3c5df87531276256c013895710b614040828b73183a05ec059819c802f0134022895b00fe00c44a4893b08ea013418d802712ae216c280840b002a1ae44af85b3002e2a144ac85f3033a012c343805111de041c06f8211003e1ebc1848f2501560b3c10d838a80a316cc0be8263020a0a9c53e8a5316e6017c1b780b28097009c4ab804d0062252449d80150d72257c2d9831b098e19e4477804b02fa098c082829f14fa1e3c111404d80fe00c44a4893b004e255c638895b0a0201044af80a912b205c42d0899c8083009c4ab895b002a140403f85b3152a2672018c02712ae01fc020893b006224646388c9d12b500c6013895712760fac018819112bd0106020895b008b1af44b040418062257c0138957006f16cc30e893a806324ec3308059004e32744ab40279276023448c802702ca012c23c8041002a1af44ad808d1232009c0b288ef01fe2412013c08d1232010400a86bd12b61ae40188905004e03fc47740278082005435e895b0d72023448c8031120a0aa44af805112b2144c026894908ea009c33c8045016a40b42a481a903ca00dc03f81e503fa03b4398872f0e6e192c52989a30dba1a4418883a909f902d602080150d721af404689190062256c48282a912be01444ac8027008a19e4289804d129211d403f85950be630ac3fe87a703ca317c32380ec804f010400a86bd12b61ae4046891900622414154895f00a225642898949004e150c1ed90b8806301fc2b18031063607340e280b5009604443d78f2506120944074854704e20fd401385ec811b010400a86b912be0dac0a1882d0ea22f4c0d487a7057a1af44ad808d129204c43e8870307b613fc2a385490ac601140a6408d8082005435c895f028620bc614811911de1af44ad807f011a241449d8693029230aa0a1c041002a1ae4563895e8233005402086b912be1af44ad81190dba00ca08cc36b10621a4205ac1cd0ac60c6c113406b99c224ea020c01500d600ac4af804111de029e0be807306b60e446a7407380fe046c68580b50d5d0106035802b12be157c631807f10b62ed43a784c7120a24ec48c894902620102035c11911de05f403f86af1a560a6c0a18611071e256c0b8807316c601ac482825512321c54415895f014e2522035cdb100d61dc208cc14312b2142403f8bb5120a046449d41438286257c03f8acf0d5e34ac4ad860903860e6c08d835b05c234bc4778bb51209050e56f814283b732b458e415d8c96281c533815c823304640b88c5e82cb131c18e816483af1e5c04541d18be603ec00a41cf81821fb42e241cb815612e20a8c06502a1059606f816513f602aa03aca9100e9070e03f8a9d034d00be32c802e837b0fe40de406980d21d2c15540eb81d6) (q (ReplayFast.packedGroup 6 0x6e40be810b0e4a1cac07386ed07be0122002c01112ba3c7c4ad866510421b8c40e89d91852216c2cf85b70b4221d44ac8c4f005208dc0a981c9000a2412018c01112ba258400189191e3e256c3328815134600c42cf85a112b200d449582cf10ea313c11b8ccb02a60e3c0e4825e806b199440b876b0cca20544d18034806300444ae80031232199440b876b102a268c1d781a9006224ac01ac4bf06e500c6008895d0cca207c53c802b10a9009635283531c7d000e027895f002225744b0885b004a1424001803112b619942fa85a70b42169440e8815185227644d18bd7057a29041e282eb1ff2329c01a809d01322c946e98369074e043c311403581ce1c9404581bb06d22922018c08312560af401a4003857a1424008895d010624ac42d803512b6199452085f5020600c440b881d08e6000c04c87e51852374c588811f06d2023201ac01112ba345403f40318a1219942fa8103102e207423987e513b22c442bd8bd7136a0f0c210818d00990096027895f00222574041892b12c2216c4ac804500b6256c3328817103a20544108a7f1852268c3718091004a0e3c07b82bd164a3c046de81e7006200d40b9876a806b142c2a780e70c3e11cc04540318cca205404e8bab021e153c734402592c200444ae80831256013c4af895900b6256c0228665103a30a4048881714fa216c02f802500620d9c1b480570b9e255c280852905ba1dac24580f501b100c615e802500222574332881714fe29f46e980690062252405f816712ae173c01a8dea806300444ae8083125600c40238deb1c7e3b3c4ab4047833e1a5c0234069810624ac0a28d7d133625243528047954e08dc627402580222574041892b00b6256c332881d185202444ec885b0be6182403b861f0c42011c012847302d20ee406c82bb06d2374c05d8ca70211017e4b0801112ba020c495804f12be256402d895b008a199440e8c290122276440b8a7f14fa216c1a98d27087e017c2f98b8f0d961884153816901b21c9c3c28a49057a329c0dd8d7d0a02149c01683ee80bf020c495837f1a4e27044b0805f0d3601a432786b680d3020c4958c5b06a626f42ca823d06760cfc214842d089a069c35b801112ba194415e8dd31c7e02dc03a80c480bf1ac44f389c8808b013c022893a806b00444ae8083125600d4553405786a600444ae808312561a94332881714622a9c11b8c4f1292030c01ac0350b2a13fc3bd4035810624ac587844f006a143c35b40458b3e257c008895d12c2216c333881d102a207c6148ad313461b74022835306ce2dd44ad847509fa0ea41d68e0502423c04224806c808b00444ae8667103a2b4c4ac895f12c2015c022846f089238aa02bc01112ba199c41086e3103e1b7407b817b071e015c759895a80af17fc0ea4045802225744ac895f010624ac4b0885b00ae01144ad805b8bfe1aec02f86b4808b199c40b8a7f008a09640e7405780222574333881714fe25644af80831256258442d8949033e1aec4ad82590cce207461480c101661fb40ce80e30b89013e0088b1312b9011e58781a306960d2406a823d1a6101161f585010cc62e0440b81b7035e013a018c00b01550066008895d0032257c333881714a6002c32a81ad0d1a1a44563859f06a6246402381c70952152200cc01912c100ae05b80df16d223ba00cc01f0032256c40e89d9001601ac4ac4019803e3c7c35d891915c601c4034400b8022257400c800b0ccd00664b080450056146c00c805b1256020c48c80570151002e40a8961008a1a2c015848100162464041892b047e3f6c044808112ad002e022801112ba002c4ab80311275016e08a86a9033d015e3548cf0808b00444ae866712be00444ae80570902016c4ab8501008a2624162892a80b7257c4b0802b00b601cc495405b8ca2004411f8fdb0c1208b435785c70d8d015e40b8a5312c200ac28d805b12ae01cc495823f1fb6015c30489f9032a165c22880670b3e0284347899506a6011c48c4073902a268c40b801112ba00ac1c78dc9058a24644d3831305a2071c48287d516c5016e40a89a3102e00ac1c78501008a24ac6e4891905a20b142d68313120a2d8c0df87d4808b205c52989610056146c11f8fdb0c12341a015c96100b6194c008895d0056255c022895f0cca20744ec881714fa006442d807318b617cc2ff88390782256c3c7808480b700ac4ab804512be258435b85ff00f2256a022c961008a246402d8073925600ac4ab801112ba198c40a89a30a02216c1628c7502e62eaa02dc23f1945011602d86bb12b600ac4ab85010022257428d818510b6020c333892b103a205441082d518b62c3c4ec86e30be61a9c1a98a8d0cb61be408b84810089016e0cf80a9012900ae28d801112ba00ac495808312320b440e3800b12be016c039866712b6205455e89a300fb2dbc482400b8b9e002a02dc01112ba257c03986670a9220741ed8ad3184a24ea015c51b003200444ae823f161e12bc1a981551906016c03e83f9014e15246848918801700ac0e38fe907f2002a057c1a91d3900761c88355057a205c40a8a7f0ece268c6be8c7505ce007419780bf02561dac38f848501e1029e5d983f90a92071c17f81ca814b010c06640a18c1a057c07081f5012b2464041892a80b73e9c0d84035847a08dc02d81a7085204a401a408d83ae) (ReplayFast.packedGroup 6 0x25cc2818cf5075e0f6c0d48026801700a40058030804f00c401e8d7314f50056502837b021a178c1fc802701d612e2005c5d902b604347f4800b002a1a94031806505fe31aa03dc6570a3614640ba4079809e166a036c05f00f229cc036407980a614642ca404b809e0112024c0310d45003e2b08077001e017c03685150096150c02484590089003e2b080710082018402a804b08763cd403384610562003a03bc51718cd00862b081cd157a00842a5405b80da016c28a865a801b14240068ecc80270af400940758c920572039c40b0331002e086800a8007137c001407189b6000a036c0b1000501ae271800280d3139c001406189d6000a02fc1370005017609e800280b7134c001405789ca000a02ac4e90005014e21b8002809f10bc001404d83da000a024c56103b1002e0ad800a8047008c0bf404780ca02e200dc5130035011626c800280831384001403f80820a8201ec041058100d60208bca80670104193403180821b12016c0410cbd00ae3328010800f0104003402982b61a8a00fc17b02d1006600880018002000a00bc48d0031005609a800a802300544be400b897201541fc85411fd100160c580bc8007000c48c800b12560b3c002400b801600a44af4005805a000c48c801f103e29e40158003123200144ab800b12be007c40b8a53174a00444ae885b060e073400b402d8016257c008895d00062464002895710b625243338817102a28c452989a31eca297c348868d12560d4c1b682cf005a02dc1818307039a0c9c07e81310936112404580bd0e1a032404b8093023900b60088b9f12b9008609a853921f1005e482807b1275002e002895700062464008895d10b6002c495801706a6281421f8020804f19540ad83f90079008633382c50722205c40a88210ece268c3718373065a0cbc1d983b10496026c0d5401792c2005c32b82bb04a20084008895d0cce20544d18182804300840138905039a098452d86a50a920fd401f402780223e544ae40178022257433588151346258400b88ef024601f200bc9af12b6216c0be8017120a07340bc8959003e207440a882113b2268c3718c7506e60c3c077893b03ce064c5eb4017802225741c88a6e801725840018919000a255c0f086bb12b600441bd82cf12ba199c40e8735001623bc0918905055202bc1bd82cf060e036c0688a5b02ee1522005c01112ba00144ab800312320dec0ab89490cce208437182cf12c2078435d895b06521a2c42d80fd02fa005c0058253076a0e3c53580e510aa305c181401782fa03f4008895d0cce208437182cf076635341c7890514d607343fc400b8cce2084371817d061e207c36e8817146213f43e684730282053c2508f3d005a063c06c4005802e00144a4801112ba002c477866910421b8c40f86dd102e294c5188a7d02fa000c48c896110b6257c7b2802717d61a44346803500a61e8442280611b3d005e008895d001623bc33488151346000c48c8017059e2d9449540178022257400588ef0cd22084371817d00062464018835306f6005c1d940318022257400588ef0cd2207c36e89610062167c5ba803312b500c60028949002225740018919006206a45d38306806300443ee895c801700444ae8005000624644b0800b0062198c6088817103a20844af8c290dc6011449582cf06f6011c18c89050092256c35d805c8093216c1548b8f0f26351c1db8287071e05ec0e0810f044a06cc12e4047802225744a48663102e28c41818301016e06a41d78647093901160058005129200444ae80310cc6208437188151346205c3b38a7d10b60b141c8837307660ec4197832d010e05ec04d824b0e8216ac0d540318a0200c201ac59f087e16f42da895f12b628145ba4031800a04c4002801112ba252433188210dc6207c36e88170016000c48c896110b61dac16280cb058e24ac01a8395008a00c40bd8a4509fa0f940848124808b167c2df85b712be256c1bd8b74806b0ecc5c5817b00630604522400b800a2524008895d0cce205c5188a7d0006002c4af835312c200d40188d210c8e24ec582859f0b6a2dd44ad4035902e28c44a4814f1ac500c60028949002225743338817000603f442d8c6d146229f424d84a10c8e121c064870f018e095c12d852c801703f4008895d1292216c333836d06de205c5188a530d1a16f405e870d18da126c67d84a0800b00444ae851f0006246400c800512be002c0188665102e29f401a80df008a0d4c1ad892b059e0c1c0d481d3144205445ae4045802225740028a5912bd00d6008895d000a257c4778a59000a257c008895d00622414001849910b60dbc33288210dc605f4013881f0dba29e45f5844509fa02f4029870d0f42029423b4031800a257c24c801112ba000c48c885b0a02007c40b881d103e294c4ec8a790dba00a449582cf17d62c0c34686911cea16f41a9836f017a022c029870d0fe21e8401888ef02fa033427e8845082604e42fe8a8c8063037c80340299b72007a005c51f000a002c09d895f00222bb44ae4019803202aa002c501002225744b080031232199440f8a7900620aec16382c5059224ac002838f061600a442a84190352313c29883ae805302dc06f8b4d11dd001648c837b0022257433288210dc6207c53c881714fa216c00283af0a4e06a46678855179602dc06f81f311de))) (q (ReplayFast.packedGroup 5 0x58c0044027a03a0022012c3a30011008e01a8008803f2ecc004401d81c2002200dc2cf001100560e68008800b00244a38019059e001400a8665122221cc03940138012004c0268c30802b002418c81cd00b2006a002c0050cc6205c53e8a71122201cc4a34005801e03f400a802b102e29641b78004802700240068012802b002418c8019059e00bc70c83531766000c09f8c10802708fc0fa851b1766172c03c4005802a29f45388a53146225ac01d89550a02004c06584a11d4e001200cc0010031006e794800880332a7c007401585b6002600080110002002487d400380d6172c00140138b7e1a3c12b8528801f00244bf400d80be30fc013400980020022005c509003100260058007001a003c00a8009126e07742b0809e8013144c2e48009003633b4027902d1fd200e4009400f801e004200ac007001a172400e800d000e17240138d2703ea01342e480271a4e0054020823700a6061a00ec055009e000c0d2804c802b0054038801380c2019a007c00d0ae2001c30b800b0d1621cc4aa896b0cce205c40a88211462268c3718501001e39f449b8051025a2dbc0f38023003a004c690801e804705ec1ac83b2803f008c0b687dc8027140408981590fd61f7430a83ed0b85003e439800f124a0af4333881513463b8c009400f8b92009c1bd8875045e018402a8fa6801b00444b98509004a007c0038029124a199c40a89a3103a2764006800f122207945a284c32001003e2ec800f0ac201dc02640298cce205c5188007003e1764005802d020200341ed82cf10ea023c030805500b62dec03380b7008d00960058954803f00443318973001625544b5850310e6051c00cc8170ed620744ec881500ea032c0568036802b0154025400d9fee24da005c00100220004012801f0032001c2ec800b0a3e015c00b86a506a631f43328817103a208453f876713b21b8c49b901301462c6c0f9856103521f6c00a807112e6019c093800d04920cc406b81891de1009600f8019000e176402b80170d4a349c1fc82bd0049007e005824c8033000400b80190016015c4928011014624dc1aa801f1c7d006602b80188007013c001802780da017412040198022002c4928667102e29fc00c802706a62e6c05b80288033017c0384015802e0554038400b80162814276801901be005400b80298972007e38b80448033002c1bd80291e3e00641a98a05003e00c407c866b103e1b741c88132803f10fc754866b103e29e442188210dc60ec400f83b280630e4449840298032002c1bd83531add009e0248a7b0d49002e02b800100161a9405485c90061002e000800b00321a8c352859f12d6) (q (ReplayFast.packedGroup 3 0x205c5188005093229840018973028e002a001c003003200b4009400592aa199440f8a790006001400c8009006623ec4888947007e05f402181a9021602dc0144009802a158400481bd0bd200740124003800600040074003800201bc00180050cca205c53e8a71103a276439a8a53146200344aa891112d623ec7378b9f1eca1404222877b07ca025c097400d80060014019801900362bb452c859f06a600ac290816f0f3e008a001c0010006198c40b8a31032d000e5768001027e1f1c00b8019000a006c0138003001a007c033834b003a01a40b54005800a0004003400580020012004c021001100ae03d80088053) (ReplayFast.packedGroup 0 0x2004400080070cca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448725 : (runProg 6 (evenMask 217) (s2448725,get4 s2448725 0) p2448725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h91 h100 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u107 := (R u43 Z2170 43)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448725 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z976 u28 28) u52 52),Z1744,Z2835⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1124 7),Z2064,(R Z3099 u122 122)⟩,⟨⟨Z532,(R Z4036 u100 100),Z532,Z532⟩,(R Z1317 u122 122),(R u57 (R u51 Z2490 51) 57),Z3386⟩,⟨(R (R Z790 u96 96) u112 112),Z1525,(R Z2726 u61 61),Z3629⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3864,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,(R (R (R Z1874 u5 5) u39 39) u45 45),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z391,Z3971,Z391,Z391⟩,(R u32 Z1168 32),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,(R (R Z1422 u91 91) u96 96),Z2548,Z3446⟩,⟨(R u65 Z834 65),(R (R Z1583 u91 91) u96 96),Z2754,Z3696⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R Z1051 u69 69),(R u6 Z1912 6),Z2909⟩,⟨⟨Z433,(R Z3991 u100 100),Z433,Z433⟩,(R u57 Z1225 57),(R u43 Z2185 43),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z627 u69 69),(R Z4109 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2586,Z3522⟩,⟨Z875,(R u1 Z1650 1),Z2776,Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3926,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R u71 Z1988 71),Z3052⟩,⟨⟨Z466,(R Z4013 u63 63),Z466,Z466⟩,Z1277,(R (R Z2328 u111 111) u125 125),Z3337⟩,⟨⟨(R u70 Z677 70),(R (R Z4139 u45 45) u63 63),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2686,Z3578⟩,⟨(R u27 Z903 27),Z1698,Z2794,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,(R u51 Z1749 51),Z2846⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),(R u57 (R u43 Z2078 43) 57),(R Z3104 u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4043,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1321 u122 122),(R u57 (R u51 Z2499 51) 57),Z3412⟩,⟨(R u1 Z798 1),(R Z1530 u96 96),Z2732,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3874,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,Z1881,Z2887⟩,⟨⟨(R u65 Z403 65),Z3975,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1181 32),Z2152,Z3244⟩,⟨⟨Z586,Z4079,Z586,Z586⟩,Z1428,(R (R Z2563 u52 52) u58 58),Z3491⟩,⟨Z845,(R u32 Z1590 32),Z2758,Z3712⟩⟩,⟨⟨⟨Z164,Z3906,Z164,Z164⟩,Z1057,(R u6 Z1924 6),(R u57 Z2927 57)⟩,⟨⟨Z442,(R Z3997 u45 45),Z442,Z442⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3317⟩,⟨⟨(R u6 Z638 6),(R Z4114 u45 45),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1476 u125 125),(R Z2592 u122 122),Z3546⟩,⟨Z882,(R u65 Z1670 65),Z2781,Z3764⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z3932,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,(R u70 Z1097 70),(R u71 Z2003 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,(R (R Z1293 u28 28) u58 58),Z2363,Z3352⟩,⟨⟨(R u71 Z717 71),Z4151,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),(R Z2695 u115 115),Z3593⟩,⟨(R u51 (R u27 Z916 27) 51),Z1705,Z2801,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,(R (R (R Z1797 u100 100) u107 107) u115 115),(R Z2855 u115 115)⟩,⟨⟨Z368,Z3957,Z368,Z368⟩,(R u71 Z1148 71),(R u121 Z2100 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z568,(R Z4047 u63 63),Z568,Z568⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2506 57),Z3432⟩,⟨(R u1 Z808 1),(R u32 (R u27 Z1535 27) 32),Z2742,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,Z1889,Z2896⟩,⟨⟨(R u65 Z411 65),Z3979,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1202,Z2161,(R Z3259 u125 125)⟩,⟨⟨Z610,Z4086,Z610,Z610⟩,(R Z1453 u61 61),Z2568,Z3509⟩,⟨Z856,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2762,Z3718⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3912,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),(R u70 Z1941 70),(R u121 Z2937 121)⟩,⟨⟨Z450,Z4005,Z450,Z450⟩,(R u121 Z1251 121),Z2307,Z3321⟩,⟨⟨(R u70 Z661 70),Z4120,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),(R u51 Z2613 51),Z3566⟩,⟨Z892,(R u65 Z1681 65),Z2785,Z3780⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3936,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),Z2023,Z3085⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4025,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1297,(R Z2376 u112 112),Z3373⟩,⟨⟨(R u71 Z729 71),Z4160,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2700,Z3614⟩,⟨(R (R Z950 u91 91) u115 115),Z1716,Z2805,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,(R (R Z1823 u44 44) u52 52),Z2862⟩,⟨⟨(R u1 Z377 1),Z3965,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),Z2117,Z3199⟩,⟨⟨Z572,(R Z4054 u45 45),Z572,Z572⟩,Z1415,(R u121 Z2531 121),Z3439⟩,⟨(R u65 Z826 65),Z1575,(R Z2750 u125 125),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,(R Z1900 u69 69),Z2904⟩,⟨⟨Z424,Z3983,Z424,Z424⟩,(R Z1215 u96 96),(R Z2168 u122 122),Z3291⟩,⟨⟨Z618,(R Z4102 u100 100),Z618,Z618⟩,Z1457,Z2577,Z3515⟩,⟨Z866,Z1640,Z2767,Z3724⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3918,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),(R u70 Z1949 70),(R u121 Z2944 121)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,(R Z1263 u91 91),(R (R Z2323 u111 111) u125 125),Z3328⟩,⟨⟨(R u70 Z670 70),(R Z4135 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3572⟩,⟨Z897,Z1687,Z2790,Z3786⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),Z2040,Z3095⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4030,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1303,(R Z2381 u112 112),Z3380⟩,⟨⟨(R u48 Z752 48),(R Z4164 u63 63),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1513,(R Z2721 u61 61),Z3618⟩,⟨Z957,Z1736,(R u51 Z2813 51),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z977 u28 28) u52 52),(R Z1745 u100 100),Z2836⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),(R u57 (R u43 Z2067 43) 57),(R Z3100 u122 122)⟩,⟨⟨Z538,Z4037,Z538,Z538⟩,(R Z1318 u122 122),(R u57 Z2493 57),Z3388⟩,⟨(R (R Z791 u96 96) u112 112),Z1526,Z2727,Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3866,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,(R (R (R Z1876 u5 5) u39 39) u45 45),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3972,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1172 32),Z2145,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z578,Z4061,Z578,Z578⟩,(R (R Z1423 u91 91) u96 96),Z2551,Z3477⟩,⟨(R u65 Z835 65),(R Z1584 u96 96),Z2755,Z3707⟩⟩,⟨⟨⟨Z161,Z3903,Z161,Z161⟩,(R Z1053 u69 69),(R u6 Z1915 6),Z2910⟩,⟨⟨Z434,(R Z3992 u100 100),Z434,Z434⟩,(R u57 Z1226 57),(R u47 (R u43 Z2188 43) 47),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z628 u69 69),(R Z4110 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,(R Z2588 u122 122),Z3524⟩,⟨Z876,(R u1 Z1653 1),Z2777,Z3761⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u71 Z1991 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z468,(R Z4014 u63 63),Z468,Z468⟩,Z1286,Z2360,Z3339⟩,⟨⟨(R u70 Z679 70),Z4148,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2688,Z3579⟩,⟨(R u51 Z905 51),Z1699,Z2796,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,Z987,(R u51 (R u43 Z1754 43) 51),Z2847⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),(R u57 (R u43 Z2080 43) 57),Z3158⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4044,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u27 Z1334 27),(R u57 (R u51 Z2502 51) 57),Z3413⟩,⟨(R u1 Z802 1),(R Z1531 u96 96),Z2736,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3875,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),Z1883,Z2889⟩,⟨⟨(R u65 Z405 65),Z3976,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1186,Z2154,Z3246⟩,⟨⟨(R (R (R Z602 u5 5) u15 15) u45 45),(R Z4081 u45 45),(R (R (R Z602 u5 5) u15 15) u45 45),(R (R (R Z602 u5 5) u15 15) u45 45)⟩,Z1449,(R (R Z2565 u52 52) u58 58),Z3495⟩,⟨Z847,(R u32 Z1595 32),Z2759,Z3713⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3907,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1060 6),(R u70 Z1935 70),(R u57 Z2928 57)⟩,⟨⟨Z443,(R Z3998 u45 45),Z443,Z443⟩,(R u57 Z1234 57),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3318⟩,⟨⟨(R u6 Z644 6),Z4116,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),(R Z2593 u122 122),Z3550⟩,⟨Z884,(R u65 Z1673 65),Z2782,Z3775⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3933,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),(R Z2005 u111 111),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z473,(R Z4020 u100 100),Z473,Z473⟩,(R Z1294 u58 58),Z2365,Z3353⟩,⟨⟨(R u71 Z720 71),(R Z4152 u63 63),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),(R (R Z2696 u100 100) u115 115),Z3596⟩,⟨Z925,Z1707,Z2802,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1806,(R Z2857 u115 115)⟩,⟨⟨(R u1 Z370 1),Z3958,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u121 Z2107 121),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z569,Z4049,Z569,Z569⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2519 121),Z3433⟩,⟨Z814,(R u32 Z1536 32),Z2745,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,Z1890,Z2900⟩,⟨⟨(R u65 Z412 65),Z3980,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1210 u96 96),(R Z2164 u122 122),(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,(R Z1454 u61 61),Z2570,Z3510⟩,⟨Z858,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2764,Z3719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3915 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1071 6),(R u70 Z1944 70),(R u121 Z2938 121)⟩,⟨⟨Z451,Z4006,Z451,Z451⟩,(R u121 Z1252 121),Z2309,Z3323⟩,⟨⟨(R u70 Z664 70),Z4121,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3568⟩,⟨Z894,(R u65 Z1682 65),Z2786,Z3782⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3937 u63 63),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,(R u48 Z2025 48),Z3086⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4027,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1298,(R Z2377 u112 112),Z3375⟩,⟨⟨(R Z735 u111 111),(R Z4161 u63 63),(R Z735 u111 111),(R Z735 u111 111)⟩,Z1500,Z2701,Z3615⟩,⟨Z951,Z1724,Z2806,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,(R (R Z1824 u44 44) u52 52),Z2863⟩,⟨⟨(R u1 Z379 1),Z3966,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3200⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,Z1416,(R u121 Z2532 121),Z3441⟩,⟨(R u65 Z828 65),Z1576,(R Z2751 u125 125),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,(R Z1901 u69 69),Z2906⟩,⟨⟨Z427,Z3984,Z427,Z427⟩,Z1216,(R Z2169 u122 122),Z3292⟩,⟨⟨Z619,(R (R Z4104 u45 45) u100 100),Z619,Z619⟩,Z1459,Z2579,Z3517⟩,⟨Z868,(R u1 Z1644 1),Z2768,Z3756⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3921 u45 45),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1077 6),(R u70 Z1950 70),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1269,(R (R Z2325 u111 111) u125 125),Z3331⟩,⟨⟨(R u70 Z673 70),(R Z4136 u45 45),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3574⟩,⟨Z898,Z1693,Z2791,Z3787⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R (R Z2059 u100 100) u112 112),Z3096⟩,⟨⟨(R (R Z526 u91 91) u107 107),(R Z4031 u63 63),(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1306,(R u48 (R u47 Z2444 47) 48),Z3382⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4165,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1514,(R Z2722 u61 61),Z3619⟩,⟨Z963,(R Z1741 u100 100),(R u51 Z2819 51),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3832,(R u1 Z17 1),(R u1 Z17 1)⟩,Z981,Z1746,Z2840⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),(R u57 Z2072 57),(R Z3101 u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4039 u45 45),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1319 u122 122),(R u57 Z2496 57),Z3390⟩,⟨Z792,(R Z1528 u96 96),Z2729,Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3868,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,Z1879,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),Z2147,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z579,(R Z4062 u63 63),Z579,Z579⟩,(R (R Z1424 u91 91) u96 96),Z2560,Z3488⟩,⟨(R u65 Z837 65),(R (R Z1585 u91 91) u96 96),Z2756,Z3708⟩⟩,⟨⟨⟨Z162,Z3904,Z162,Z162⟩,(R Z1054 u69 69),(R u6 Z1918 6),Z2911⟩,⟨⟨Z437,Z3993,Z437,Z437⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z633,(R Z4111 u100 100),Z633,Z633⟩,Z1468,(R Z2589 u122 122),Z3528⟩,⟨Z878,(R u1 Z1655 1),Z2778,Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u71 Z1994 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,(R (R Z1291 u28 28) u58 58),Z2361,Z3341⟩,⟨⟨Z682,Z4149,Z682,Z682⟩,Z1491,Z2691,Z3589⟩,⟨(R u51 (R u27 Z907 27) 51),Z1701,Z2797,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u51 (R u43 Z1760 43) 51),(R Z2853 u115 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3955 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),(R u121 Z2096 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z562,Z4045,Z562,Z562⟩,(R u27 Z1336 27),(R u57 (R u51 Z2503 51) 57),Z3415⟩,⟨(R u1 Z804 1),(R Z1533 u96 96),Z2738,Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3876,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),Z1884,Z2890⟩,⟨⟨(R u65 Z408 65),(R Z3977 u63 63),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1193,Z2156,Z3255⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u45 45),Z4083,(R (R (R Z604 u5 5) u15 15) u45 45),(R (R (R Z604 u5 5) u15 15) u45 45)⟩,(R Z1450 u61 61),(R Z2566 u58 58),Z3496⟩,⟨Z849,(R u32 Z1601 32),Z2760,Z3715⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3908,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1063 6),(R u70 Z1938 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z446,Z4001,Z446,Z446⟩,(R u57 Z1235 57),(R (R Z2272 u107 107) u112 112),Z3319⟩,⟨⟨(R u6 Z647 6),Z4118,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R u51 Z2606 51),Z3563⟩,⟨Z886,(R u65 Z1675 65),Z2783,Z3776⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3934,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),Z2011,Z3083⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,(R (R Z1295 u28 28) u58 58),Z2372,Z3357⟩,⟨⟨(R u71 Z723 71),Z4158,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),(R (R Z2697 u100 100) u115 115),Z3602⟩,⟨(R (R Z948 u91 91) u115 115),Z1710,Z2803,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,(R (R Z1820 u44 44) u52 52),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z373 1),(R Z3961 u45 45),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u121 Z2109 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z570,(R Z4051 u100 100),Z570,Z570⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2522 121),Z3434⟩,⟨(R u65 Z821 65),(R u32 (R u27 Z1539 27) 32),(R Z2747 u125 125),Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z1892,Z2902⟩,⟨⟨Z417,Z3981,Z417,Z417⟩,(R Z1213 u96 96),(R Z2166 u122 122),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,Z1455,Z2571,Z3512⟩,⟨Z860,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2765,Z3721⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3916 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1073 6),(R u70 Z1946 70),(R u121 Z2942 121)⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,(R u121 Z1260 121),Z2311,Z3325⟩,⟨⟨(R u70 Z667 70),(R Z4122 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1482 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3569⟩,⟨Z895,(R u65 Z1684 65),Z2787,Z3783⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3938 u63 63),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u48 Z2028 48),Z3087⟩,⟨⟨Z501,Z4028,Z501,Z501⟩,Z1300,(R Z2378 u112 112),Z3376⟩,⟨⟨Z739,Z4162,Z739,Z739⟩,Z1506,Z2704,Z3616⟩,⟨Z952,Z1725,(R u51 Z2807 51),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,Z1000,(R (R Z1825 u44 44) u52 52),Z2875⟩,⟨⟨(R u1 Z383 1),Z3969,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3204⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,Z1417,(R Z2537 u115 115),Z3443⟩,⟨(R u65 Z830 65),(R (R Z1581 u91 91) u96 96),(R Z2752 u125 125),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,(R Z1902 u69 69),Z2907⟩,⟨⟨Z428,Z3987,Z428,Z428⟩,(R u57 (R u27 Z1220 27) 57),(R u47 (R u43 Z2181 43) 47),Z3295⟩,⟨⟨Z622,(R Z4106 u100 100),Z622,Z622⟩,Z1460,Z2580,Z3519⟩,⟨Z872,(R u1 Z1647 1),Z2770,Z3758⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3922 u45 45),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1079,(R u70 Z1951 70),(R u121 Z3026 121)⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1274,(R (R Z2326 u111 111) u125 125),Z3333⟩,⟨⟨(R u70 Z674 70),(R Z4137 u45 45),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R (R u51 Z2620 51) u59 59),Z3575⟩,⟨(R u27 Z900 27),Z1695,Z2792,Z3789⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1120 7),(R (R Z2062 u100 100) u112 112),Z3097⟩,⟨⟨Z527,Z4032,Z527,Z527⟩,Z1307,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3384⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4166 u63 63),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1516,Z2723,Z3620⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1742 u100 100),(R (R Z2830 u39 39) u63 63),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,(R u43 Z1748 43),Z2841⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),(R u57 Z2074 57),(R Z3102 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4041,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1320 u122 122),(R u57 Z2497 57),Z3410⟩,⟨(R u1 Z795 1),(R Z1529 u96 96),Z2730,Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3873,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1013,Z1880,Z2886⟩,⟨⟨(R u65 Z402 65),Z3974,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1178 32),Z2150,Z3242⟩,⟨⟨Z580,(R Z4078 u100 100),Z580,Z580⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2562 u52 52) u58 58),Z3489⟩,⟨Z840,(R u32 Z1589 32),Z2757,Z3710⟩⟩,⟨⟨⟨Z163,Z3905,Z163,Z163⟩,(R Z1056 u69 69),(R u6 Z1921 6),(R u57 Z2926 57)⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,(R u57 (R u27 Z1231 27) 57),Z2265,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u6 Z635 6),(R (R Z4112 u63 63) u100 100),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1471,(R Z2591 u122 122),Z3545⟩,⟨Z880,Z1661,Z2780,Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),(R u71 Z2000 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z471,Z4016,Z471,Z471⟩,(R (R Z1292 u28 28) u58 58),Z2362,Z3351⟩,⟨⟨(R u71 Z714 71),Z4150,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),(R (R Z2694 u100 100) u115 115),Z3591⟩,⟨(R u51 (R u27 Z913 27) 51),Z1704,Z2800,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R (R (R Z1796 u100 100) u107 107) u115 115),(R Z2854 u115 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3956 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R u121 Z2098 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z563,Z4046,Z563,Z563⟩,(R u27 Z1339 27),(R u57 Z2505 57),Z3417⟩,⟨(R u1 Z806 1),Z1534,Z2739,Z3654⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,Z1032,Z1886,Z2892⟩,⟨⟨(R u65 Z409 65),(R Z3978 u63 63),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1196,Z2158,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,(R Z1451 u61 61),(R (R Z2567 u52 52) u58 58),Z3508⟩,⟨Z854,(R u32 (R Z1608 u28 28) 32),Z2761,Z3716⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3911,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),(R u70 Z1940 70),(R u121 Z2936 121)⟩,⟨⟨Z448,Z4002,Z448,Z448⟩,(R u121 Z1249 121),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3320⟩,⟨⟨(R u6 Z650 6),Z4119,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),(R u51 Z2607 51),Z3564⟩,⟨Z889,(R u65 Z1676 65),Z2784,Z3778⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3935,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R u48 Z2022 48),Z3084⟩,⟨⟨(R u27 Z477 27),(R Z4023 u45 45),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1296,Z2374,Z3372⟩,⟨⟨(R u71 Z726 71),Z4159,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),(R (R Z2698 u100 100) u115 115),Z3613⟩,⟨(R (R Z949 u91 91) u115 115),Z1715,Z2804,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,(R Z1821 u44 44),Z2859⟩,⟨⟨(R u1 Z376 1),(R Z3962 u45 45),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R Z2112 u107 107),Z3198⟩,⟨⟨Z571,Z4052,Z571,Z571⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2523 121),Z3437⟩,⟨(R u65 Z824 65),(R u27 Z1545 27),(R Z2748 u125 125),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1895,Z2903⟩,⟨⟨Z421,Z3982,Z421,Z421⟩,(R Z1214 u96 96),(R Z2167 u122 122),(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z616,(R Z4089 u63 63),Z616,Z616⟩,Z1456,Z2573,Z3514⟩,⟨Z863,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2766,Z3722⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3917,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),(R u70 Z1947 70),(R u121 Z2943 121)⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,(R u121 Z1261 121),Z2320,Z3327⟩,⟨⟨(R u70 Z668 70),(R Z4133 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),(R (R u51 Z2617 51) u52 52),Z3570⟩,⟨Z896,(R u65 Z1685 65),Z2788,Z3784⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R Z2034 u39 39),Z3088⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4029,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1301,(R Z2379 u112 112),Z3378⟩,⟨⟨(R u32 Z751 32),Z4163,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,Z2713,Z3617⟩,⟨Z954,Z1727,Z2810,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3863,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,Z1852,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3970,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,Z1421,Z2541,Z3445⟩,⟨(R u65 Z832 65),(R (R Z1582 u91 91) u96 96),Z2753,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,Z1905,Z2908⟩,⟨⟨Z431,Z3988,Z431,Z431⟩,(R u57 Z1223 57),(R u47 (R u43 Z2183 43) 47),Z3301⟩,⟨⟨Z625,(R Z4108 u100 100),Z625,Z625⟩,Z1462,Z2583,Z3521⟩,⟨Z873,(R u1 Z1649 1),Z2771,Z3759⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3925,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1086 70),Z1952,(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨Z463,Z4012,Z463,Z463⟩,Z1275,(R Z2327 u125 125),Z3335⟩,⟨⟨(R u70 Z676 70),(R Z4138 u45 45),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2684,Z3577⟩,⟨(R u51 Z902 51),Z1696,Z2793,Z3791⟩⟩,⟨⟨⟨Z315,Z3944,Z315,Z315⟩,(R u7 Z1122 7),(R (R Z2063 u100 100) u112 112),Z3098⟩,⟨⟨Z529,Z4034,Z529,Z529⟩,Z1312,Z2488,Z3385⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4167 u63 63),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1517,(R Z2725 u61 61),Z3623⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1743 u100 100),Z2834,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448725 ok2448725)
