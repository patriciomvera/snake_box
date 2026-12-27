import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2465810 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203773386943) (lf 286739) (lf 286739)) (node (lf 10773132750418941878276) (lf 14362402902) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 105015844126878) (lf 1135028616763637916)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 14027366537) (lf 7449894983)) (node (node (lf 2080563219) (lf 3342667) (lf 2080563219) (lf 2080563219)) (lf 1080961229026328720) (lf 14027448523) (lf 139104127639725)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 1540282755446259734) (lf 679987))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 11275477032) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 3422740499) (lf 3244331) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 136905372803241)) (node (node (lf 1261021641035644936) (lf 3473751) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824099) (lf 16174948559) (lf 7584210991)) (node (node (lf 6375596055) (lf 3441023) (lf 6375596055) (lf 6375596055)) (lf 4094124085) (lf 9076798002144061472918) (lf 3080313))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508168) (lf 16644186232) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8338874188302428700867) (lf 23623090256)) (node (node (lf 29138736029715) (lf 3408183) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 1053962173263995074) (lf 131407546245347)) (node (node (lf 50031738724379) (lf 3539297) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 14295916691) (lf 140203773485263)) (node (node (lf 270367) (lf 12482723845) (lf 270367) (lf 270367)) (lf 95509714816837451367415836) (lf 50033349713947) (lf 1153058409375531192))) (node (node (node (lf 1417373) (lf 3195157) (lf 1417373) (lf 1417373)) (node (lf 58827026571307) (lf 98967321215016) (lf 58827026571307) (lf 58827026571307)) (lf 5839052867) (lf 15772442787)) (node (node (lf 117110136283283) (lf 3506497) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 15906513101) (lf 62129722712109)) (node (node (lf 120409073868947) (lf 3375473) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 117112149942421) (lf 1657386792527724592)) (node (node (lf 87650737709102135901454371) (lf 17046683653) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 120410684874907) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 4228358193) (lf 6376087631)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 117660227125306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15638143185) (lf 196819964149830)) (node (node (lf 87421443301523) (lf 3244369) (lf 87421443301523) (lf 87421443301523)) (lf 434227) (lf 13893198023) (lf 139104396091597)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 135804653084887) (lf 2023603))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 319523) (lf 12483436602) (lf 319523) (lf 319523)) (lf 6644359235) (lf 140202699612375)) (node (node (lf 82814444134824463330082835) (lf 3440941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 131955757547606) (lf 12684992683) (lf 12684992683)) (lf 113813212455107) (lf 61030211084387)) (node (node (lf 119307280507017) (lf 3391835) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834773) (lf 5839167571) (lf 7449960527)) (node (node (lf 12819112095) (lf 1105925) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 119311441764505) (lf 141303956299993))) (node (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 17046839422) (lf 128105521160359) (lf 128105521160359)) (lf 14295802051) (lf 193520355377184)) (node (node (lf 46732801122323) (lf 3522871) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 138555109113976) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 131407411962059)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 14698569923) (lf 1080995317913600174)) (node (node (lf 270361) (lf 14362001413) (lf 270361) (lf 270361)) (lf 139100906021037) (lf 1558297154224209946) (lf 25502392380))) (node (node (node (lf 647199) (lf 3162391) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 119858042454056) (lf 58827026554915) (lf 58827026554915)) (lf 14430036163) (lf 15906660549)) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (lf 26941189365801) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 136351858458776) (lf 990910679573217428) (lf 141303419363537)) (node (node (lf 15235063971) (lf 1187975) (lf 15235063971) (lf 15235063971)) (lf 1040447) (lf 990912328639266970) (lf 210015244501054)))) (node (node (node (node (lf 1335431) (lf 141304358969585) (lf 1335431) (lf 1335431)) (node (lf 11611218085) (lf 16644104312) (lf 11611218085) (lf 11611218085)) (lf 175926021685296) (lf 8523604055)) (node (node (lf 1450129) (lf 3375401) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 1044949476048404616) (lf 1612349146315407398)) (node (node (lf 711652314142883974) (lf 3391829) (lf 711652314142883974) (lf 711652314142883974)) (lf 483379) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 118211661586583) (lf 135255098540210))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 92370185240710) (lf 14362484822) (lf 92370185240710) (lf 92370185240710)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 14161191059) (lf 3309873) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 6107619411) (lf 8523735119)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 16711885013) (lf 141303956185305))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (lf 14295802051) (lf 811075)) (node (node (lf 46732801187861) (lf 3522875) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 7315497029) (lf 1071986469458690250)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 186922681647172) (lf 62129856946257)) (node (node (lf 1335331) (lf 15704342533) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 122610379350219) (lf 141304224653533))) (node (node (node (lf 1433745) (lf 3375385) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14564253893) (lf 15906709669)) (node (node (lf 7822230220957683957892) (lf 3162439) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 6376005711) (lf 16175177963)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 1761367) (lf 9445818464107210014928)) (node (node (lf 15235113123) (lf 11275395112) (lf 15235113123) (lf 15235113123)) (lf 4228341791) (lf 121510733455517) (lf 141304358953183)))) (node (node (node (node (lf 1597603) (lf 141304291852528) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (lf 175925887369248) (lf 52232909938767)) (node (node (lf 1812111379) (lf 3506473) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 2040041)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 5436465229) (lf 62129856929871)) (node (node (lf 2080595991) (lf 3539325) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 9076798002144061571270) (lf 139654621749462))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15704662122) (lf 26940786663461) (lf 26940786663461)) (lf 14161600707) (lf 1144036915530088606)) (node (node (lf 12013756563) (lf 3473717) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314800843) (lf 109411845445267746617638954)) (node (node (lf 7969822190145161576584) (lf 3440993) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 6107586579) (lf 132507192090831)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 1117012018962530456) (lf 1153058410315186392))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14295867589) (lf 1925347)) (node (node (lf 99516071190675) (lf 3375425) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 170428463366166) (lf 1531270608053633044) (lf 1657386792662171728)) (node (node (lf 2886000675) (lf 16643981317) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 121510733373595) (lf 140754468831420))) (node (node (node (lf 1695879) (lf 3522841) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 117659824472116) (lf 129204227498147) (lf 129204227498147)) (lf 14564253833) (lf 129757943185572)) (node (node (lf 47830433718291) (lf 3162443) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 7449731147) (lf 16980484331)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 29140078338083) (lf 12483354682) (lf 29140078338083) (lf 29140078338083)) (lf 8523341871) (lf 139103053717661) (lf 141304358756543))))) (node (node (node (node (node (lf 548883) (lf 1153061708850118878) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 139650796044462) (lf 1135028616360984732)) (node (node (lf 1187857) (lf 3522845) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 15638143173) (lf 7449894951)) (node (node (lf 5838659603) (lf 3490125) (lf 5838659603) (lf 5838659603)) (lf 1080961229026295952) (lf 14027448519) (lf 16980517101)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 12617996332616565440534) (lf 203416228479026))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 335911) (lf 12080021521) (lf 335911) (lf 335911)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 139652204838996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979607107) (lf 16175145129)) (node (node (lf 1261025489527685128) (lf 3490135) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824083) (lf 16174948557) (lf 69826572574799)) (node (node (lf 6375858207) (lf 3473791) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 9076798001593970114710) (lf 3080313))) (node (node (node (lf 9739988966106397196292) (lf 3326217) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333091880732491784) (lf 16912449553) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1613893) (lf 193520355377184)) (node (node (lf 46730922074131) (lf 3424567) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 136355548954736) (lf 7449485359) (lf 7449485359)) (lf 1053962173398212802) (lf 131407546245323)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 14698602707) (lf 140203773485231)) (node (node (lf 2214830105) (lf 12483338298) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 1558297154224275530) (lf 2072701))) (node (node (node (lf 1679517) (lf 3227925) (lf 1679517) (lf 1679517)) (node (lf 58826892337187) (lf 102265856147496) (lf 58826892337187) (lf 58826892337187)) (lf 5839118407) (lf 15906709731)) (node (node (lf 99516339658901) (lf 3522881) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 14832738501) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 3408241) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 121510599237781) (lf 141303419363565)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 999920078253867210) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 1148553160883421374) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 16107044871) (lf 11611185315) (lf 11611185315)) (lf 4228358177) (lf 8523604059)) (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 119859250413626) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15638143113) (lf 196819964149798)) (node (node (lf 118207768879251) (lf 3293521) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 14966972619) (lf 139104396091565)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 135804250415303) (lf 1859795))) (node (node (node (lf 1351813) (lf 3293443) (lf 1351813) (lf 1351813)) (node (lf 385063) (lf 14227767313) (lf 385063) (lf 385063)) (lf 6644392003) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3522861) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 119309428007063) (lf 3440987) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674136125476) (lf 6107603027) (lf 7449960495)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 16711885015) (lf 141303956299961))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 101716705222821) (lf 92369177608216) (lf 101716705222821) (lf 101716705222821)) (lf 1614019) (lf 23622975520)) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 131407411962027)) (node (node (lf 10404369013426501156891) (lf 3506535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163456660) (lf 14698569875) (lf 1144046262788145326)) (node (node (lf 88521290514576) (lf 14362386518) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021021) (lf 1558295504352788506) (lf 208915598770236))) (node (node (node (lf 647215) (lf 3211543) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 14430101703) (lf 15906660517)) (node (node (lf 6641530511650192507012) (lf 3195205) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719405) (lf 1695823) (lf 13429734148749316948012)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 136351858360472) (lf 972894631594852500) (lf 141303419347153)) (node (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 999919527894007962) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 141304224751857) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 16912449543) (lf 12148088997) (lf 12148088997)) (lf 175926021685280) (lf 6376054815)) (node (node (lf 1712273) (lf 3408169) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 1044953874094915720) (lf 16712081641)) (node (node (lf 963853893275631750) (lf 3424597) (lf 963853893275631750) (lf 963853893275631750)) (lf 417827) (lf 16040845519) (lf 1957999)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 122609976533143) (lf 17114800375))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 95668787273862) (lf 14630469649) (lf 95668787273862) (lf 95668787273862)) (lf 14161584323) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 7969714099905612644488) (lf 3342687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136010772) (lf 5839151171) (lf 8523735087)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 14564368537) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14295867589) (lf 811043)) (node (node (lf 83417800140907063963435012) (lf 3178813) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 12249124497688531386436) (lf 1071986469458690218)) (node (node (lf 120407194837147) (lf 3441003) (lf 120407194837147) (lf 120407194837147)) (lf 170428463464486) (lf 1531270608053633044) (lf 62129856946225)) (node (node (lf 2617548835) (lf 15704563818) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 122610379350171) (lf 141304224653501))) (node (node (node (lf 1695889) (lf 3408153) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 139649252048936) (lf 102816082665643) (lf 102816082665643)) (lf 15637995717) (lf 15637979301)) (node (node (lf 7822230220957885309060) (lf 3211591) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7583703085) (lf 7449747535) (lf 139104396091627)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 52232641470535) (lf 9445818464107210014896)) (node (node (lf 8338730055520019054755) (lf 12080021511) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 139103053766861) (lf 141304358953151)))) (node (node (node (node (lf 873787397950718084) (lf 141304157634800) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 10200743953) (lf 2751782947) (lf 2751782947)) (lf 1597507) (lf 69825364451415)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 128657088397396) (lf 7315267629) (lf 7315267629)) (lf 50033081294923) (lf 16712016041)) (node (node (lf 18143619768341) (lf 3359063) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 7583965263) (lf 62129856929839)) (node (node (lf 4228112411) (lf 3359103) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 8191327264458147414166) (lf 2039929))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 16107044881) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235342531) (lf 1144036915530023070)) (node (node (lf 14161240211) (lf 3506485) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 129207314768067) (lf 13355938164705535279146)) (node (node (lf 7969822190145161560200) (lf 3473761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 14430150867) (lf 132507192090799)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 1794139) (lf 1153058410315186360))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 1859779)) (node (node (lf 117108257235091) (lf 3408193) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 15906480331) (lf 1941613)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 186922681532436) (lf 1657386792662171696)) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 122610245066955) (lf 140754468700348))) (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 15637995657) (lf 127558517031076)) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 6375989319) (lf 15906726093)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 1540282755446358086) (lf 9445818463007429755056)) (node (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 1135028616763703500) (lf 140204310388959))))) (node (node (node (node (node (lf 548899) (lf 1153061708850118846) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044446) (lf 1826911)) (node (node (lf 139273) (lf 3457315) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564237449) (lf 6644359207)) (node (node (lf 5838725143) (lf 3178833) (lf 5838725143) (lf 5838725143)) (lf 1080961228892078224) (lf 14966989007) (lf 16175177933)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 122610110882003) (lf 2023651))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 3154436131) (lf 12080783412) (lf 3154436131) (lf 3154436131)) (lf 5033746499) (lf 105785658223678075989245982)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 16712016041)) (node (node (lf 1261025489527668744) (lf 3539287) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 837768498751226002) (lf 1080978823360118928) (lf 69826572574767)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 14564384981) (lf 3080313))) (node (node (node (lf 9740061023700435124228) (lf 3178765) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 16912621692) (lf 101716168335525) (lf 101716168335525)) (lf 46734412128323) (lf 23623090208)) (node (node (lf 29139004465171) (lf 3473719) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 138554572243056) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 131407546245291)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 14430134467) (lf 1144046262788374734)) (node (node (lf 2214830105) (lf 14227767301) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 12765570287405265141786) (lf 25502392428))) (node (node (node (lf 1679533) (lf 3277077) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 12027664488512300269574) (lf 15638225093)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 15906480325) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 3441009) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716906541208) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 516143) (lf 999920078253867162) (lf 210015244632158)))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 16107233392) (lf 12148056227) (lf 12148056227)) (lf 4228259873) (lf 6376087583)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 1044953874766020804) (lf 196819158614054)) (node (node (lf 118208171548823) (lf 3342673) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 16040714443) (lf 16980484301)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 122609976631495) (lf 1859763))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 101715094446217) (lf 3490139) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136125460) (lf 5704933443) (lf 69826438324303)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 14564384921) (lf 136905775456441))) (node (node (node (lf 368669) (lf 3293453) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 98966247473176) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 1859683)) (node (node (lf 46731190542357) (lf 3391803) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 131407411765419)) (node (node (lf 10404369013426501148690) (lf 3539303) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3422871575) (lf 8043744303020015894674) (lf 1144045712696787118)) (node (node (lf 88521290481808) (lf 14630469637) (lf 88521290481808) (lf 88521290481808)) (lf 139100905971885) (lf 12765570287405265141786) (lf 208915598770236))) (node (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 131952670539816) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 15235326117)) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 5436465227) (lf 13429788191944845393964)) (node (node (lf 1946378261) (lf 3359091) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 990909030104334484) (lf 141303419314385)) (node (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 121510733455565) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 141304291885304) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 16912539772) (lf 12148121765) (lf 12148121765)) (lf 1441185969645944864) (lf 8523604047)) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 1044953874766020744) (lf 1974505)) (node (node (lf 963857191877664902) (lf 3473749) (lf 963857191877664902) (lf 963857191877664902)) (lf 417811) (lf 8781650092566125297862) (lf 7584211051)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 135804653068439) (lf 16712130775))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 95668720124038) (lf 14630920282) (lf 95668720124038) (lf 95668720124038)) (lf 15235326147) (lf 1144036915530088654)) (node (node (lf 12013723795) (lf 3391797) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 7969822190145161576596) (lf 3375457) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740197) (lf 5839151123) (lf 110621361578709332567638062)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 136903762026649) (lf 141303956054201))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 119856968712216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1679557) (lf 7181459523)) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (lf 170428463464470) (lf 186922681647124) (lf 62129856716849)) (node (node (lf 2885984291) (lf 16107044869) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 121510733439179) (lf 141304224522429))) (node (node (node (lf 1302663) (lf 3424537) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 13356277897) (lf 15906414757)) (node (node (lf 1237015) (lf 3227975) (lf 1237015) (lf 1237015)) (lf 7583703081) (lf 5302214727) (lf 132507057873101)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 52232641470487) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 139103053766813) (lf 141304358887647)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 10201735192) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 50032947060803) (lf 1908905)) (node (node (lf 13745439023113) (lf 3408215) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 7583965261) (lf 8523751535)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 9076798002144061571222) (lf 3080313))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508196) (lf 16107315312) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14161633475) (lf 1144036915261587614)) (node (node (lf 7748434236364146507923) (lf 3522869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 14698586323) (lf 140203907735759)) (node (node (lf 2214846489) (lf 12080021509) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 52232909905995) (lf 1153058410315055288))) (node (node (node (lf 1417349) (lf 3522835) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834057990211) (lf 1859747)) (node (node (lf 99516339626131) (lf 3440961) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 14027432133) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 121510330785989) (lf 13577312605488510795824)) (node (node (lf 6644097059) (lf 16912449541) (lf 6644097059) (lf 6644097059)) (lf 516155) (lf 122610245066907) (lf 139104060407996))) (node (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 14564335813) (lf 129757540286628)) (node (node (lf 47830836387863) (lf 3244363) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 7449731143) (lf 15906726061)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 811091)) (node (node (lf 10773096719422698307588) (lf 14228185172) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551866543) (lf 995415378645057692) (lf 140204310388927))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153061708849987774) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342749859) (lf 15704342535) (lf 11342749859) (lf 11342749859)) (lf 139650795946142) (lf 6376087639)) (node (node (lf 270353) (lf 3522851) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15637979273) (lf 7449665575)) (node (node (lf 84023517438318590189256710) (lf 3211601) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 16040730831) (lf 16175177901)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 119311441748167) (lf 2023635))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 12482723857) (lf 3154436131) (lf 3154436131)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 5570256915) (lf 3326251) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 128657222615126) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 101715094462613) (lf 3359067) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 1728595) (lf 8523735147)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 136903762043093) (lf 141303956300009))) (node (node (node (lf 11342651529) (lf 3195149) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335497) (lf 17046683665) (lf 101716168335497) (lf 101716168335497)) (lf 1459208065340948484) (lf 193520355377184)) (node (node (lf 46731190509587) (lf 3506487) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 139654083887216) (lf 4228243499) (lf 4228243499)) (lf 5436448843) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 14430134419) (lf 1144046262788374702)) (node (node (lf 270365) (lf 14228168788) (lf 270365) (lf 270365)) (lf 139100906021045) (lf 1558297154224275482) (lf 208915598770236))) (node (node (node (lf 918828892453732484) (lf 3326229) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438747488291) (lf 117659019165736) (lf 32438747488291) (lf 32438747488291)) (lf 13893165251) (lf 15638225061)) (node (node (lf 117110136316053) (lf 3391811) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 15906611405) (lf 68727060930637)) (node (node (lf 981886983818403986) (lf 3457393) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858458792) (lf 990910679573217476) (lf 132507192074417)) (node (node (lf 12013838499) (lf 1105937) (lf 12013838499) (lf 12013838499)) (lf 516127) (lf 999920078253801626) (lf 210015244632126)))) (node (node (node (node (lf 1204359) (lf 141304359002353) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 4094042145) (lf 6376054863)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 972891882010476680) (lf 196819963920422)) (node (node (lf 118208171532435) (lf 3375445) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 14966972615) (lf 16980484269)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 122609976631447) (lf 1728691))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 14362001425) (lf 783718705347707014) (lf 783718705347707014)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 59930565173323)) (node (node (lf 119309428007061) (lf 3277151) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 5704933395) (lf 69826438324271)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 136903762043033) (lf 136905775325369))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 102264782405656) (lf 101716168319113) (lf 101716168319113)) (lf 13758931139) (lf 876643)) (node (node (lf 46732801155093) (lf 3440955) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 7315529805) (lf 129207851638955)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 4228177943) (lf 1744981) (lf 1974385)) (node (node (lf 88521156264080) (lf 14630821978) (lf 88521156264080) (lf 88521156264080)) (lf 139100905971869) (lf 122610379350227) (lf 208915598770236))) (node (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 963883583311200390) (lf 15906709701)) (node (node (lf 7822230218758660702340) (lf 3342661) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7583703087) (lf 5436465223) (lf 13429788193594314162220)) (node (node (lf 4093878299) (lf 3391859) (lf 4093878299) (lf 4093878299)) (lf 34638710399027) (lf 990910679573102740) (lf 141303419117745)) (node (node (lf 12013887651) (lf 11274616839) (lf 12013887651) (lf 12013887651)) (lf 4228341807) (lf 139103053766869) (lf 141304358953199)))) (node (node (node (node (lf 1597587) (lf 141304291885296) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175926021586976) (lf 8523603999)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 117661971955796) (lf 3288703013) (lf 3288703013)) (lf 1044953874766004360) (lf 16175145129)) (node (node (lf 963857191810515078) (lf 3490133) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959840803) (lf 1712209) (lf 69826572574827)) (node (node (lf 6375612447) (lf 3506557) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 135804116066455) (lf 17114783959))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 15704342545) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 1004422578034032798)) (node (node (lf 14161207443) (lf 3424565) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 7969822186296669536392) (lf 3408225) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 6107586627) (lf 140203907735787)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 16711884953) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1745093) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (lf 170427658059798) (lf 1531270608053633044) (lf 62129722499121)) (node (node (lf 6644080675) (lf 16107217008) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 121510733439131) (lf 140754468831452))) (node (node (node (lf 1433735) (lf 3490073) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (lf 15638143175) (lf 129757943185604)) (node (node (lf 1677910035) (lf 3342663) (lf 1677910035) (lf 1677910035)) (lf 91882494582086001678942224) (lf 6375989323) (lf 132507057873069)) (node (node (lf 10478020867438799962132) (lf 3539315) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94902964506261946789871642) (lf 47834326425623) (lf 9445818464107209818288)) (node (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 139103053717709) (lf 141304358887615)))) (node (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 11274616849) (lf 3154452519) (lf 3154452519)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 136353669906516) (lf 7315234853) (lf 7315234853)) (lf 58829979623499) (lf 16712081641)) (node (node (lf 1261025489527685140) (lf 3424599) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148170899) (lf 12396716465226540220432) (lf 7584211023)) (node (node (lf 4228112407) (lf 3408255) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 9076770979996205891734) (lf 3080313))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 1333088032240467976) (lf 16643981329) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 15235375299) (lf 6376005665)) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 14295916739) (lf 140203907735727)) (node (node (lf 2214846489) (lf 12080685108) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 52232909905947) (lf 1121531562716496056))) (node (node (node (lf 1679493) (lf 3178773) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 5302181955) (lf 15772442819)) (node (node (lf 117108525670547) (lf 3473729) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 14832771277) (lf 62129722712141)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 121510330785941) (lf 1657386792661942320)) (node (node (lf 6644129827) (lf 16912523388) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 122610245001371) (lf 1153060608667254972))) (node (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 15638077637) (lf 129757942939812)) (node (node (lf 5838675991) (lf 3260747) (lf 5838675991) (lf 5838675991)) (lf 797232803100295312) (lf 7449862223) (lf 139104127639757)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 811059)) (node (node (lf 10773132750418740527108) (lf 14362001415) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 140200551866527) (lf 1135028616763703452) (lf 140204310257855))))))
set_option maxRecDepth 524288 in
private def p2465810 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec41d8833106e266c4c98917192d32661f48410992f1e540128021192e2db42ce89c50a4e156264bc6051926278440689dd192b0edc3e44c9387d21fa2648c023003e08fa647cb8b0af532364c0891e99132c942bd4c5f933a246a5bacc5f0d3221dc4da836116ea27843c98c878b6e1efa5bac877136a0d841f48c890f7e2dd46434c8b9076266c6204c898b6a321e4e28bf71636310211fc223047d2dd63c489af003a039c5ba834505660d1a62fc9c90f2a21dc4da83610b5e1efc3de80f5135e008c00f8c5f13c2204464489d5138a31b4488883111261a6c4dc82f50485317e4e4879510ee26d41b085af0f7a1efc3ca80f50046007c64383e91026275434d89b905ea090c4488893107620c44cd891118be1fa2644c3610f2a16bc073853b16da04d42b48633030a072a643c7e1190b1a4c40b4c838d42205a640c78518ff084c34b867898fb19643c84c7b82c202f263cc3b713b931de011802118eb0c245dd4c7384261a5c638c6590de219e2616c4f1185931be33e856506912f465e889b898db0094010855a97a3088c5e84c5f804a0084302860b0ab627344e285430b4a167243bcc5f10ed315e1f48c1490ef2764010801f0f42261441b887718ad216e036882f10b531ae3f584170eaa192262fc0ff18bd31a61d6837a98cf14c4632c6070b8d318e3c686d2986b30d42ad4c619222264449b4c5f93921e5407a80250042007c0e4812510e621d44188833122224e462e8b6d0ab6271262ec6050c89316e41889110ab5316630287e898af07240924c5582c20e72629c70500cd226e41c889a912b260444a4c518e621f92627cadb0f9131366188332989718543f54c498db61f1a623c4570ced309e3848c2695b72b6c45b4c4595b6244a621cbf71389310630887e8987f191461ec7e518772e9449a4c39985621ca61bc2df010130d6489864b186720cc49c4b1b9636266a618cc2b11b530be43b8837130a1e82616c4f30fc930ae4c888b498532ef43f24c278e16019a612c93f10ed308e3ca8b6c9843115c33d4c1f8e4e1a4260ec8bf1837267446c4c19906625fa43dc98910f5305e1cf8412982b1c743f34c1391ba3046419897f0f3d303e3528bae981b06dc2034c0b86360e5a604c06d0292214c43ec98b10f9301e3088c00980b20ec4cd8c038e3a1f92600c7a1174e1fa25ffc99b0fd12ff61e3839697f70d0433e4bf9933620ec4b0875a97ef00940108bf097eb084c34e867897e711640334bf18a52155a44bc3a70f9120d641a889697df189c5f6c4b90bd52fae387806697d320ec4cd87e497cf1e8c3e48be592fa2f8e4c8898e97c320c44c787c897bf169c3df4b81804a00845c04bdd8a76167a5edc5ab0f712f66011802106120cbc1a98afb11652f5e418894497ab182c3f44bd38c0a16725e8c023003e2f3e5c9823e979b18ac2d14af595ea22fa5e5cb4306552f2641d8bc793361f9a5e2c4bb0bd522f641c88bc978724445e0c831177f25f43d04bbd974e1e825ddc7a312fa264445a832e977320dc48b4bb7865e2ed648b8bb3927e22ea5d8c99112212ebe1af87be975b1cc43f34bab8e3a2ea63d287e7174f25ec5d2c99d13352e8e3d2868917432ddc4bd4b9f92fe26044b24b9d8f1a0d0a5cdc6290b452e6641d88ca972f0c2c5cac02300420cba5c9c897106a260c3d14b918df21f625c7c5b10f712e36231857b09fe1a225c5c91f171326044d048f590aa25e447a4b878c9e1e0a30cc5310c322e16231857a9707116c3444b818a56155a5bfc53b0b4a167a5a1c7a3168622d22a9c55313892df629589c496f72204451c95d11452de618583ad06552dde4ce894296eb1e243c385690ad60d140c58b7389c6019a5b8c18b0c02136427386d696df14ac3c14b5189b22d425b6c53b0b4e16725b5c3091336268441d883311662364461832d0826046c1aa4b69857a09ba5b3c41f0992129422388f9131223a25b2c67b0cf21394383806696bb14445ae4b6385061b625b0c98d16bf26744a74b5d85c602025adc7931022200a5acc4db0556019a5abc27d07392d5611e8b53928626744484b5189b61f5a5a7c78f071217925a6c27307312d2e2a8845b088611025a4c65d0f212d1e39e8b45901e200a5a1c99112f92d06082810315c92cfe1a9868b167b231459dc96912912ce605f8554966f0cac0fa867c966b1e5c1ff863310152cce1f2806c96630e5c0db85e4965f05842f24b2d81fe0d52595c22306a52ca60678b278afa1554592cb1b12352c8e3ec87ef0f212c861cb878910092c7e41888b506592c763c286d0963720ec4874b198cfa19dc34d8216962f17cc0334b1587962bba589c3210646006a588c6d30db20adc26d8066961f08640fa81f2961b214c585c0531046211a584c7150d152c1e40e8006960b197c25d86d69607197c330801a9603001c029881d1312211257fc7a306a62bf64bd8afb933a22fa578caf110a12be62bd8af792362bd641d8af392f61e72578c98912092bbe38086ff00cd2bb625c862d0bc52bae1f987e695d30edc3e34ae788ce12d42204ae5845208ac571c00700da20844c5885295c3214c0364adf817e02f256ec7c515b720cc4c94ad98f061e7c4b6899d12f52b5e21a84310da12b56106831f0672006c228856a95a7039c2b54ad1842619ea567c029015a05ec0b1806f00cd) (ReplayFast.packedGroup 6 0x14a44f289af12f625f441d88311196246c488857d0af615446b18097020a10740688007104a209c43f8149144a0f746d4c3a106f534b62db8d2c9b4f015c4d981e7042d34b65168a310a5228746d38a25063628a46b78da51a59369e2948d8319bd3696491893f118d36366c4806f00e618dc2e98b270c0a3632097c12f025602f26d1cd1106a625bc4c888c09b4320ec4b687829b3f24744c8896e9b1b1e446c68a41145a28c4294807313d2196c2378093011a16dc34c8a1d092207242218cb70aa136365168a310f3a14a44f489b312f625f441d8831123624442be8d6301ea02fc05e8d6b8cba196c00d4b27945a28c46c68a41164e1814047808d1b3a287409980bf1ad536760e487a10c8a30ce619897e9b1b01cc037805900aa363431e880d0c0536366c687bd00e601bc3c9863c9b370e7c3e44837906e245c6b14c899912358a6ccc2231b2f0bd41204d9588b6123a6c6cb271b1228b451885290c0a01cc037805900aa18f43018793101a363451283611b2728746c8c0ff0392363e2be891b107624d43224d8d8f7228b4047808d00aa26cc1938d85143a04cc05f80f1015e358c3c88309122e20dc45d832d073e198c3ec4d85819e358c4888831126e2ca60e48644964f03d45168a310a5218145938d8514812c9e5168605164e289407a8a310a5236345948a1c9b1b289407a8a2d146214a4047808d00de27a408b8309015604ec1b18a211a26231c41b89230af92c9e047808d00de27a45938d8d148204541b0813a9b1b03d45188d8b8a523612593c0f5146202fc2948b269b13016402a85cf0bf9361e62f897a9b0336044bd40bb80de015405d81649b0b2bdc2be4d83921e360607f883b123615f26bacd75065935fe1e384009afb024c04887370de61dda6bdc2f50eb535e629485509aef181c3204d7598be22ca6b9c7170fc935c622d84909adf03fc2be4d6d8e26200a6b5c79d12fa20c44888d629ad318446ae4d67873e1f726b2c35f0f75358e2948554908b014c25283d5108935862948ad89abf1e844bd883b1336357639387e49ab712fc2f54d5987c62f526abc80f0fb12e6e3cb8b9a9aab0f8c6a9c1c90825354640787d69a9f2d0c1994d4d934e104c41cc83911c5352e111868a9a931c9c3444d478e2e351630887e49a8714a42aa8c450f99350641d896d1a2134fe1ee8d3d86222caa69dc31106a934e6393868a9a6f0d4c69ac239082134ce07f8d2e9a6314cc5834d2f8392047a696c3071a5703fc694c3dd06a9349e22d8d2584461a32691c39f0f993486296852f16012bf63d18afd06a9347e3d2897f10660f7446e8412978f20ec39383e9178d347618e831f0035346e02a89b306860d2c18f80ec9a33048c68bc8bf133a21c268ac9e5135e020c06180cd1601344e11183569a230c443c14d0f901a1f5a686c7d30729342e4c588209a13071c586cb0d00d9229e07f857e905f229c252882f1201341e14e82970831341607f83569a0717bc31b4d0187ce041467fc30906a933f635f86b70996129267dc727195133e60e083e7082d33de1af825c99eb032c1964bf1819e2fc2679c1c90c9133c61d0841299df07240914ced86160e841954ceb8a561542674c84500a53366302860b19b1339e00c84be99cb0edc5f34ce3873e2f9a670c79d1481337e2d585b71462287466ec52919b7033c2aa4cd98bc628d2583c81f160d2b7656e891299af1e740678cd399a6261266ac99719a72ee42aa4cd199962902667c0cf0659333636e8ccb8f8a2f065e0898e97df150c5f748f984ca09b42e385c302820514251849f16010f564c488f887a70f5403083d2999314f42f24cc78fb61f642fc8c26998b1f24661c98d1076266c5754cc1816a044265fc4e109ba19da65ecb51097932ee55785a715452c5e2fa8b16929f1f344c6883b129e25b435a85bd0f0532763c5856a916b327445a4bdd8b522f7265cc44b0cf532de4888831126e191265acbc30aad2f465ba8bd118ee26f2659c6db0ced32be303864497a32f445ba8877136a32bc3d0897d106224445fb85b3138932c61f98c40995f21dc4da89c90b5227145ba8025004232b63d08c5b12f9329e3d08bf718bb2ec44be4bd1994e21dc4da80f516ea1e844be8831122225ec41d899b12fe20cc49c8c5d17ee27140738137008e2f4262ec0f5004a00844e48c5d138a155c5c08527139a167431486051926278262ec877136a03d4073853b026a16740dd8c5c99570acc0334ca987d21f9a653cb7510ee26d41ae8bd0994b0d843de4ca386c21eea64fc83b123615ea64bc7d30cf132463e28c43974a26325ecc71d17912dd64ec8bd916ea26f443b89b50046008464f89c9192e0c2419788b5117620c441b8893122e310c3e0869b192226e2621c5b51885328639b8b5a993f21dc4da85af0f2a1ef443b89b516ea26f464bc02300420d8c4dc8309065e22d4418889319212f664ec8bd9192d31e64c987c497b321dc4da85b717b22dd44de802300420c2419788b3116a20ec418899b1126236c64d89e10f2631e43df869b137132764c8889297b32dd44de8877136a008c010836313720c2419788b51062224c46d8c7913c20fa41118bd898f3008c00f881113aa0bd411d834f101a31e42084c9b8c22324a64bc9d9139221dc4da85af16ea26f407a802300420c2419788b3116e)) (q (ReplayFast.packedGroup 6 0x14a43ce897d106224442a884430cf9386636e87c516c32d8435b47fb817620ec3c4839714821e143f783951bae17643fd4e17868a0d2470ac21306d5375e039807100de016402b805502ca005400b8287097a1fee36886db0fa2332c52240bb9076164c038806f00ae01544058dd7072a0e5c6818165017600543fd87909a07175c0b08d030f2138365f287ce9baf290418d832113d226cc589878d0b26202c02c805700aa375c3e88e0d0bfa114433e86770d3a085a706c9e913662c4c2c9807300e237a43a44df781ea0d526f4c78f09762c141c985ea9baf27a44d98b130f1e164c02c8055148a18046eb84bb0bd61e7c1c9897d160a20c436d8df69baf01cc03887489077015c02a87d510760c6c1ec483b8faa164c039805900aa180c300853d107620443c9880b0f22340c00b81610bd60e7436684be9a0701cc03889e913662c0c3a4483b8faa29141cf8be71481207e3cb859c8ff71b2c1434593903e1fec5208d031bae164c518860500e601bc70a87f90c6e174c522883b1bd224dc418898f1c1937a6047808d0c8a072450e85b106c237a241dca450126023c0468a25076e0c2434c87c9131a263c4c9883b106220cc48d8937116e191419681c9017e28742d884950266116c07a85809c2b164c5188dd70ff629043c9881f1a062914302807300de38543dc85b51b26287431b878101fe07242e98645126a24dc41d8831117e263c1aa88970f920f6c514839f076e302c5124e158ff61a645204e138a6235ba708c5270f21364e2da8d929c1f1b6c33c4e0b870e1b5a700c3ad0f911fee5e08d03148a380451e8dd7103e01cc037805900aa225c51487c5192a1f2436d86dd144a0e7c51c831b0cb2382c3fd86d1097a005c29f81650f221ffc60547fb86361fec40087910176302a705c53d0ba21e443fd86d09c03340c5228dd70b2601cc0378e010ff2204431b8a410ba61e844be8831131e382c706c8971452366c6054e0b9c0a2912704c97d1c0f20c44c78c949c0b32545124e01903e375c6818e0114821a545228093012237ec3bd4e018f263802701cc5f126938063498b8e9bff1cdc6fec64f147137ee36d8cca9bf320c46fbc98f0f89340e2c9881f00e601bc6814df580e601bc31e4df39a5a1a3a6f8cc931bdf0edc6f34deb8efe1a2a2c9c5931baf375c302807300de18ec2e98dea9bdb26744b04deb948a2924038806f080e324c4cd883b131a1f241cf83b7074e28946058a289bd3039c09d4de798861f226f2c7c518861f926f0c71d1851377e32287c91bb32f8c49b4dd7903e01cc03785ef0c75164e02a80590c52180440f86051bae29046ec8ddf103e1694049808f011a04e409d85930aca123a6eccdd91bc1378e38a864f0d11378640f8093011a169422b84969bb3207c2d28605103e015402c86290c02375c5208dd91bbf367450e4dd9903e015402c86290c02375c049808d1bb2115c2474ddd86aa376e1ee8a289bb3023c046859302661a745f44b638cc22d8a6ebc80d0f2e169c6eac6990f71373e184832a9b970f6c4024dc781c20d226d9c2230d4628825ffc40b0c892fa61b380e706d5207e02c8055103e2fa431485fc97d3232c40f860500b2015452485fd0ba2174c6d98a3d1b8e2ffc04880930de61ddc3898dcb17d2373a6e9c3e90fd53746365839c9b9f25ec3ce869f148137362d78ca497ff372c379807100ae1f543b288130daa1b4452081f10f1a1e74142897b072e20ec1ed8bfe9b971bcc04980911b921c4c3bd8813185229026e3ca391492371c6ae4dc9812602443bc87d10ee9371e4cd883b12f61e745208dc59026370e34f8dc18f2a2f6a6d9cdb3103d36fe4a3883313421f92602cc05126936ce5248a2d0c0a36ca6dec74b0da136ee5bb890e91eb119447a806c986730cc3ce4db38e3a1f944cd883b12f636cc3ce8a411b731e5434c8db78b561efa6d9c71d0fca266c41d893512f636cc5128ce11b6b0d845948a1c9b671c743f2899b107625ec4598091011a0c243cf8a410d3236ac10c822314420d8c12b8a1d03ea36c6067832e97af088c3c1868b17ae25ba6d7c2231b570fa46498d8d86a636264d088c39302230a696c9a119a726044a34b4b934a2cce5dc8550964f1be4368496d99a61e8a465c05900aa180a40fc07300de207c31e48278f42208e4bd883b1336324a40fc05900aa180c6c48a2d146214a4302807300de27a44d98637164e17442e988270f0a1e243c98a410b72208c3d0897b12fa25b441d8831123624442be8d6301ea02fc40f80bd03a2006a40fc327023214a44f289af12f625f44bf883b106220cc48d8911127215f42bd85511ac6025c20e8007103a207c42f80d302e21912411ca410a5218144f289af010627a44d98a2506121e844bd897d12da20ec41888bf123624442be857b0aa2358c07a8097020a107423180bf15ca02f41a9801b03a2208600388211046214c599482780de01cc31b85d10b7628b45188b271b1218144f489b31b1a1e346968a411196209c18f801b12da1e82413ca410f1a0c1c30289e913661e844b68b13104d25b6294897b12fa20ec418891b12222d2c2bd4827948214a4302807100ae28a414287a112f6209c41d896d1b5628e46d6c6f90dad36ae32b8d10919728b4520830700de01cc31b85bb146218140e88321063a28a43d08827944a) (ReplayFast.packedGroup 6 0x7a43898dff0e6e1a2422d8e3b0b4616a408881f1802e02cc6ad41e98b2629143ce897d1322263c71888970ff502ee05d85a503d102ee05d87971bad02ee56a85430b2601c4037807300b2377405d86cf03e21ec420046cf817607a44658ddd0f3a260c4b4894900e201bc203866113d201c411a89b316061e34326879b15aa150c2c98091011a01bc36785a308b61a342d684770446288412d825706d20cfc63d84008d9f26cc4f48b030f1a2b542c9807100de02cc2f584010d921b3c40187d5073502ee6ee879d12fe26044d080bb0e9e164c60a8a491c6a202a6edc6cf073902ee73783db0176376a6eecad50a8639943c8859315aa150c2d180f5060e1e744bd899d117e37741aa83db017639be1f48a488177164c05d88069bbb150c2d180f5060e3772736c06f00aa39ae05c81629ccb2b5451681e90a861e744c1896912921e442348e649ccf1c543444e6588b61e6c2d68477143a39943be8cd71c0a2892732c091011a1a3410c82231442096c12b833506d1386e1db832c9c0b26cc4f48d1d0f2107a673380f503d2291456a85430b2639942cc8b2714921e7c4bd8e05133a1c4c45f880b1c620f6c1aa83110ff71fec5144e0588b6150c03789e912fa260c4c88969131e2524344868f0c9a08641118a211c3602440468e6b06ba3812735c69d04b539a63ce897f130226846544e6583d229143a7807100e63992733c1e9148a1d3c56a85430b2601c4039859d1ccb1e143c487970e96292438e879f15aa25f44bf89911302263c4d088310f8a1f243f38aeb14721b6c1cf83db14521b442ec839683d307a46eb4e6387b61f9a730c06f13d20444660891181660e5a0f4c59315aa150c2f78a2d0f3a25fc4c0893912f6267445f88dd130625a44a4897d132224443cb8e430b3a03d4730810b03d20d541ed83dd100e02ec51441e9936627a4183878106120c442aa8a25145202fc1e38791069210ec0f4801a9cc3150c03789e900e6016450e81111982005c05985eb097e116c3cb81c90c961e4432686c90d12202c3aa8e5f87b6105a72ec7151471396e59d89209cb3116c5d14e57974e1f9272ac3250f21237e72388de9ca7024c04887130eee1bcc3938a3897131e0c3f28b8912e13946209841103920bd450e83631441238e47188e512821912727c93d127e269464d4ad580aa016456a86009c9b0c6c63e4c57931a26744cd8c5697b30f8c44b8bd91319392e5148e459782225a6c9c981123e15ea57cc6991c712b5651a8e4514822b5457c8a3d101e29245a4c60b104d2be67258ad50fa239145208d93146a164c049808d00aa26cc4f480590bfa115c247845b169228c4298860715f12d2622b87970a7611a42ce856b0156006c32e8b4903ce19f2725ce451482375e5248b278f3a25fc4c089a118ad2b567228a4115aa364c51a859300aa01642fe8dd7164e28f26ebc0930122375a593ce4b14921c745934e4b812602347188a310a62181c3d2897b133a246c22b848f08b615ea593c093011a182c3f289a1133e26044c889471252115c247845b0d1219343be864f0b8628e424c8b269c8b1a647224e4985ea1d7a723c96912cd39166c9805500b217f471cc4570126023424b4e2d96260a1256ace391c6a01c40398e2d15a938d603880731c6931763ce8c5d0aa12b5602a80590bfa01cc71c80710e961d246c98ad49c871e5c2cc4ad58126023402b89b313d2115c33b867d091e1a7472182171c8a10e42b58ad506822c8a722c9b313d201cc237801b0f2e14ec18f87909c8701cc02c801903ca12f436b4e398e2628d471c8737149238fc71e8a409c831a546234e3f8e06024c04888130d261dea71ec60b185138e651c807100e61d343278e389c7714ec2cc4e398e06024c048880f0ef61a4c520869714421c4c71bc7a5130625a44a48d4a9767245c5d9832c9c6b19643a44e3388861542718c7971005214e1ed8baa908f01b4429898b05e6211c0294e2f81fe35bc1f48da506a938b637c87489c57005400c854c9c531a34713c77f06a5387e1aa8b4106a5215642a806c9b2728d402a80590bfa16cc70f8a410b4e28c429886070b4e364c5184e258af62484711c96912921a22710c7031aad387e50e87a11c3e16945184e1f92fe260449c8e1d8c0e2ca270dccc10f21386661d86449baf1c0c3bb4d6b9b120d52637c64b107724fc49e48338c0e36723fdc05900aa1fec30048318dba1f123fdca4501761fcc1ed859313d2016402a89b30c0614f43fd8791060e2c4c18d838f144a17ac1db84310f92263c4c988311066236c4be88b708260cb40e480bf143a15ac2da8ce08ff7015402c86030cb214f42c9807300b207c43d8c01702c2356a0f8c9e9136635aa05dc59300e601c402c8055107602ec40688110f26202c30086030e9214f4522859313d226cc0f88395060e1e34589831b1bd2289436d83b708a21f3c4c98833116e0cb419580bf03ea15ac3d8867a83e327a44d986cb0d8a1e446f48b12817720ec2c9805900aa290405d880f148a180430181f10e6e202c3c28789072e176437886d083e307c41ca831b19ca28920f8c07100ae0a1c0f881ef03ca1e844be8831131e1f1464a86db18de289205dca41107601c402b8a3d01761e143c487ef0f2e0e541cb8a3104be375c3fd8a39050e1c5432781e51c3229143e885ef145a))) (q (q (ReplayFast.packedGroup 6 0x1e4c4024f0f88aa19fa786c6fb0da2135c33b4f0b83620e5a784c531152d3c1e060811e9e0b1bd437b80669e072bbc3ec4f0184f60e52428c85100d93bfe38e875e9dfb0aac1434efb877e1f2277cc2cf059a0d4a77bc3fb1deb185c3f44ef381960efc1964ef19d8619fa426c05312622132777c6dd0f8d259e4b3896912753bb66b98eeb988620c2685cd0b000d318e631839491db25e44764ee985820afc1a94ee78f0235ba772c90711d7262c4754ee38d4a16dc3e04ee1815a05ec0784edf83da07ac1ca4edd850e0e5276dc0470b6e04e276cc0ff14a13b5e5c58d6e9dab310c3e3498f9322263c3e34ed38e26202a768c61118513b3e11486530d153b363058d5c95e32bc40364ecb84f60e62764c2830729166e3c3859a9d8f11a42cf4ec586360e52761c1f5065536de3ca8db69d831e543df4ebf889619da488c32312213af623485989d7718a44054eb98a861e4275bc7951d6d37b634d87ba928737b44a14eb78d4a36da75ac6a50f7d3ace3278a9a9d6314c454c4eaf8eb61f1c5f189629d5b115433b4eab873a0e540be8b109d5301b4428883c98a71c1c62948f1931223c24a3c981128e1a2a753c31107e60dea60dc53d0bde1f6c6648b6d8bc60adc0be8b5100cd10160d981b716d9100e202807b0805246e0e48d6f0826306c48d4ea5932624e463d87c89d470b741434ea18bf217dc033425184a2093c24b4e9f8c1e192474ec4ef0af53a6e031806507a13a661a38343030e03b274bc3a715193a564088dc29d270c44748c3dd06a53a3e3508d649d1b25bc3c14b3f8446193c59f4e8b840e19e261bc22312261a225b7c03d186d245e2958551122e2dbc49f89749d131cfc1fe88049d0f00a4016856a9d0b1a4c33f4e838a76169c2b44e819422020273fc7930f2e2aaa6cfc5e50bce10f425f4d119a22367c6b748519312214273ec431097d39ee2d88ab49cef00a40c38c269ceb1e0c6cf857a9ca300a4016856c9a3b206c401499b8e26352a48fc30b0655232e46580bb0ae2024c04689e900e63472489cb3d06a5232e73a8a3d15aa232c4cd880d0f26164c40383db017617bc5168e77123e244c4c08e50923f39d451e8ad51196266c40687930b26201c1ed80bb0bde28b473b8e511302247a728c8dd0f26203437c87d9073e394466fc6990f75247e56a88cb017617bc51685290aa2110c2db8a1d123e024c0468cdf08b636d634c849099bf2b5446580bb0bde28b429488a6933702ec4658ad50bde28b473a8a490c2228f438e899b144a1f944d089811226337a4cdc0bb11962b542f78a2d149239d43088a3d0e3a1f94294808f011a26844cd8981133a244c48f89350aaa15f43228db5017e046c73cc0f50262287273bca3d0a5201c40398a390e921c546d98a490c221f944d0899b13022674489891f126a15f432285b7143a046c6b14db3901a36ca73ace3f119539ce3088e718392191449ec93d127e26946494e658f2620443dc4e618db61f12729c98d1c5b26744cd8c9a9c471b6c6ffc2f50ec1232e57c88ca9b2b024c0468d949bbb1d7c207864a9baf088c3474dc98f26292241bc897019e20dc4cb4db38f26200a68ec699092e1254225846e9a0726cc4f48d1c95f316c457c4b138f8a232662285508d9f260448940bb946202ec52085ab017629043678ad514621e542a1859300e201bc4d989e90b32232440688070802340c3c8838f1b922c4a681c0710d9e02ec52088c9101a2b5451887950b26201c2a1806f00e638c420087b90f1a1a7c68187490d9217aa43ac98110e92326524859315aa28c405d8a410d9e150c3ca859908b616742f7808f011a01c4037805700aa26cc4f48059080e0fa46d987d5102628f44648dd70f22193460a871d1c46268a6ebc0b5198204ec078831b063a2b3c00d8dc9886e17aa464ca3d149203d46e48355119223944d38c149b930c241888a2514520d847304db3946202ec5208d7d8f2a3752367c6cf01762904518805500b2169c3014af587ba07a24bfc3e903d11b3e05d8a4115f2232a0f4c3090ff6325205dca310d9e07a45248a45017628f457a879f012602444be897f132226044c789a10f8a1b6c3bb8713195131ee0b986449607193c3938d4a95eb07a43cd8814917f2bd41ac47fb9326230c1aa46cf946207a452480bb147a2b54038806f0bde28b436787850f121e844be897f12f626444c0899d119a25bc4d088bf080e0fa467d8a390de61fec3ea8b0306aa1f9c18483110e26289451486d10bb22ff2581cad513ca020c4d787e70e261cc436886d30bb2097c1cb8a2906220dfc3f48353033a027c3418ae50a5a1e0a3fdca4907d231ea367ca31017628f40f48a4915aa150c2c987fb0b4603d41f4807100de015c4d989e918f61f543e884070f4225fc4bd8981133a268445f8cfb0fce0d5451c871306221b3c5148b030216398263dca491ca62ea24a4c8e511911fee56a81e9017628f42a18a490ff61c4c73447fb95aa37243ce898312fe25a44c0894913421c0c22d807100ae26cc4f48cfb14721b3c3268db30d191b3e3c886d10da612ec0f78e2c83d302ec51e8ad50a86164c03980590f2e07a44078d7d1c621c4c6ff879d130625a44a4868908b616642d181f100de27a42d6811083d31e5c56a80bb147a150c2c9806f00aa27a403980590c061e744c189691292) (ReplayFast.packedGroup 6 0x3ea27bdcf7b150a2a046458a789f7329f47dbc7271c793dee1858f7b15962abc55c85310f4225f461588e50c9a33b40fa864f15821be47dac4570cf93dee7b48f7b1f673dac5554fa78e4e2a9a7bdcf691ef63dac5374f7b9ed23e9c79c89a118323dec7d8c79f15693dee4d08c190f3e269c41c8f7b119a30ac185854f13b2283c1f183a11aa60cb41bd8379123e10440a0814503aa07ec17680d510be2274583865504e13ebe3708ce89f5b14fc22884409f571b845854fa98fca1df43d0897b18be1a042bd4fa786163dec47285311ed62ad27d2c30b1f473ce44d089a7116e230c41c83e3074234dc48f4c8b8f3e0f8c645897a9f43035441488649f3f0c4442e4f9d828a2c027cdc86310913e6604580870c913e5e18488e49f2b28d4009800f0022248a7c9c30b0a521e844be897b130a2ec44728c5f1f2320ec2bd8f8f9efe19027c6c3a11f170bd44c54f89888e001c4774f7f885215542a880c9099a3dfa7c3c30b11c93e163c988069f07209443f4f818326027c0b581469eff111c4748653160d3df643688549ef7267c79c4f7991ca267a7bbc82511f93dd63038a889ee729ec3038a789ee32a643038a969edf21f45704f6d8a6215f27b5c7a112f62e9479c4f699ed2182c3088aa49ed32abc3038ab89ecf0c441a94f6584ea1b527b1c6310c66004a7b0c5050a1e12527afcf430876167a7aec3dd074e10427adc2831d553d6628e851b16193d5e23e84830ee93d5607f85809ea706c40b24f5198a6019c7a7c4590cf93d3616e82e103e53d2e1418f050da53d2678286d09e8f01fc28586d913520a127a2c07500f218da7a1c03f0076167a7a0c1b502293cfe287846e9a73193c69c4f3d8e2a1ad279dc1b102c53ce61f987e89e6f01ec3a54f358a261d2c799c07b0c793cc63308639863a1e4231ac63900fa18d2796c07900ea18f2746c53f0cbe1e4250cc1b5022d285607f8a54942300640f784bd0db1283650486010acd28262b581890acd281618f85410f21280615286d293fb2b6c3e349f991ca1a342bbc57706ad26460f2899093eb1964369867903de26424f8cce9032621424f6c3dd082127a632c853d08a2279e25d844093bf16c44d6c6990f7d26a636882ab0db126760e4841893230a9c10b498b86220f741118353131330742084981844609046b7804292f3191c4b3c9670ec1006e4eb801a92eb272c4ba4973938e25ca4b8c9df12e125a64ed896892bb278c4ae493f93a624fa498c9bf126124b64db892c925326ec49449279386249a491c9cf124502064d98080921726cc48549039362240a01cc027007100be4d5802e91af007446b497785a23cb2024c0270091010e0428042808b021402240438062010a022c031008902064d680808027004c040401180220202007c00f0101006e506801a92eb280400d497393fa006a4b8ca15003525a6508801a92bb286400d493f9412006a498c9f5003524b64f6801a925327c400d492793f2006a491ca050035242e4f4801a9207279c00d407780ee006a03ac075003500fe01f801a807b00f400d40398072006a017c02f0035235e4d4801a80f301e400d403b8076006a029c8d700a5001e46b80069087235c421486791ae219a036c93100d920ae498882a91ff24c4485484b92ba212a416c95d105920a64ae882891f7257447f482592f22092446c979111921b64bc886c90c725e4431484192f22102473c98b11f5227e4c5889e9117262c44548619316218244ec989113921a64c4886890bb260442e48e593223a32216c991085923464c88928919b264446648ab933a249a151c8e50545213e472884e82ef23940bb40a991ca02a2454c8e511a121e6472887889a724fc2694887927e24b2442c93f124507864b481e08f0725dc3c1488392ea1e0a42ec9710f0521664b9878289a7240c269442d91ce10b2151c8ab0545215e45482a283c322140f0484f910e07820bbc88302ed02a642e80a880db2164036484b90ae01b2029c84f00a521264248052905b212c0294007905a001a415c82b000d20a64148006904b20940034b4180662d02572c03515c907c62a581f08f63152c3d84f2f80463cba786c6591e19307e3278c1e9dc70d8c7714edb86c63b6a5fec31b17f9041e019810685ef022417b40d5804203520ffc02303fd0806011820083fb008c0fe4465806e1192223c025088d2d9e0128b668087007c021451f8116147a022c01f0089034e01080d2880b1e542024f2d81223cb2660c03b198111be01f846e8a4b024c29240eb805203aa077c02901dd03b601480ec81e300a407842ff81220bfa181c09106050c160488304839b023c0e64049807201220e7c08f039d2da61478b6896bb00fc5ae41118076044208ac03b0229044e01d8112846700f411941178076045a079c02901e50c0604883008397023c0e54231807a08c211ac03d046908be01e822e842f00ac10b4ee180523b8273ec4d71cf90816102820f050d3cbe3288653103b001c0fe881d13122222796c2a506013cae32c86fb0cf13ca60c586031e4f01941ec4f258c163002791c4b90bc53c861ed8ba8970f189c2f1496f932225bc5c34f1f89721b4278ec7730a0e1dea78dc4b90a293c662a1859892ab25a44aa4e0d9c1a1e8278bc04702753c5636385e89e270cac45bc981116d25464c889509e23)) (q (ReplayFast.packedGroup 6 0xcb41bd84111aa6104c04c816b05da03544318854a0331f641cf83e308220bd46e18a9c96db1f6c3eb8b6d0bc93f1618585bb07c60e847e287e89f8302647e049cf86da273c3584fdd82fa061c2f4856d1e77142c73e49cf8bde1f6c3eb82b706da01541e846b18bde1f6c3eb82b70a7a394460d8429030e019c5a885e9015a3cea214c53d0bde0dd62d8856885d310a44e782e9150a2a0c6e08a810f3a29dc53d852b0c1625f44bd88d1174a171c2e187e90fca0dd438988e51fba1ac453e50178ca2194c57150158e5e1f9a805c64f1b413fce45489a685d30c2c4e7842905d2278450b8a4714e62b345518ab90a563fcc56587a112fa260c4c28bb1185623444728e47107615542a88fe50c9a03440648423201618243068ced0886291c50b89e103ea07dc33e8b07104a1b6c37c870319d221545608ac7099a1c6c3ac500b8846170c32084c909da33a41ea8b070cae129a7f9caa30a5629cc18583f514be033c7f943f58f2a16bc3dc86931f1a2b1a174c30b139e10a480582e91ed6182c30b8615153227345018a33156e1e844be897b176230ac5d283f510aa405447285510aaa108c064882503ae33b27f2c30b1fc9405654c8a03139a14b4297882503ee33b2174c2e915422adc564860b1e721e5429589a1134e1b3c41c8cdb14ba16bc3dc869307c60e8420882f515890ba61748f390c16370455a4ff399b6246445e8ff2a0271e542d787b90d262acc808c71d15d50fd61fa87e70e261cbc7ee8ab0a01f07dc0fd8d20976f033c5db8cda85d3267c46889a106160db46e08a9f13b2283c51f8ab50a56182c42e85c70b8619340a08145028612641518abd1fba1be43ec87d70dae062c15482dd0bfa0a1427181e50cf90a8e215899f11a2269c47c8657093e12843578d0b160e33a457083a903f60ba41514dc18d323702806c52d0a5e2c1a805ca6914ca14ac30589ef13720c2c2b883e307421fa44d0899f134e230c42e88cd11a220e41bd83790b86354c0a2814303be10ac685886b020e0d52804c60501ea308a803c7270fcd40161f18fc99f921fa2801c539104940061f98d3c9fff182c7b54ffd9342269c45b88c310720f8c1d08411123e08e47b34ff58f3e29ba7f0c271114621927dcc5a70f2a1ee251ac7151af5273e7dc8fe11fea182c55b8ab5139e28d465e8ab11ff71e844bd8ba50e4e2baa7facfb91fc2278c56589e1142e291c5248a73159a2ae45428cbd0c121834560879f12fa3fd44c14ff98caa3fde29b88e49feb2cec185864f11ca14e429b8fcb0d161cac42a882504da07dc0f04fcb844208745714fb99fc23ee44f18acb14922b3455c8a85197a0c2c560864f0f3e25f447285390a6e3f2a7f9c3a106593fc628b86409f972b2c539879f130a20ec4be8c2b18320c2c50b89e10a9e0e846768fcb065a07dc583885f01aa3fbe0e386449fdb21444744fb99fc23ee47b58ac89f733fb44df8a25150229ec65e8fb89fdb3ce44d089a7116e334c60c88390f420e841f189db148229bc65e8abd0822247c11c8d389fd707d433f4fe98cf619dc15a82169fcf1c0c3b84fe587523f8e0fd832a9fc33f542144fdf85ea26727eac5a71af93ece59d89a315d532f637c8cbd1d421f5a7c7c5390a6e050c5714cbd8e1e19643ec82b3055219f436986d708a2143465e44299ed210a47c78aa11506284c4ee8aad159a0c2c7c9cf391f2314a44d089a50d9e32347c8885c9f1f3da47ea8f8f1596278450b8aaf15463e4c5424f8f9faa3da47d98f691faa3e3a64fcc9f12f53ea641d86409f1f3e3c5408a7b1f6e38f453e87131fb93e3e1858f8f15322ad42948fa89f1f0c2c79c8531134226943678c8d1832217441d857b0afa1e7401b8b751f1e2a7a7eec6590df21b443eb87d916a23f427eacf691faa2abc5518a850a520c2c34c8fd31582193c73a88e51b42116c48e8937121e15f432086450aaa154428b811b088612342db8a5e9fb7233c4958fd991f20de27eacf691faa2a5c5528a790a560c2c34c8fd317122a9a7eacf690d323f4c7ea8a7d14ee29ec2948f391342267c4d286cf191a234441d85550aa215ec2be85c30b8e191404b841d093e050408d8867888e034c43388ee9fab3f4c7b48fd506162a645588fd78a522e227eac30b1fa63da42988b891f4a29aa7e9c6590df21f5c3ec867709c63f460c585fc9f9f20a44374f7b97161f92214cf691ef610a45418a711f4a2b327e6c839134d10a62148aaf15722a1418585311492278c34c83a11f9a2b043278da111660cb42d88457017e1ee43c3856a9f9b196437c86790fae1f641598ea09f97072449c8644885310a45308a7907c631047e4c9a1118634f27e3c6930cf13e8e17a841088530c2c7b484291f46299a214c30b0a9e10a41f183a118823f164d0899f134e22dc46688391f870cb41bd8d53082605ac04c81911f83052406a8fbf90c621fa7d0c3f306a910a6185854f0a623e844dc89ef07c60e8462089a1133e269c45b8c8d10ba233441c857b06f20dec6a9842903be05040a28b0710be03541964b898c9e1c9c5c44fa18a620c2c2a783e3074231044d0899f134e22dc646885d119a20e448f832d0af615f41bd8d53004607dc04b8037085205047d04fbd90be03527ddc6f90ced3dee7b48f7b156e2a0c5648aad159a14c41858fa98f4225f44bd88e5174a) (q (ReplayFast.packedGroup 6 0x26fc20b841305ea0e7c53f8c270fb141fe6e1907ca07b28944df854316da2c5c2fa85f30f2a0db42d7903d0b3a1c4c1888aeb01ea35aa83ec71d14fd41ee3ed87d90e1e2c5a4e9ca8307c6274a7fec1c9149908fe08c8043047d274e51289bf14c21e844bd8987174a20e43f387e918821c4c30289d30fb21f5c1cf8b1708220abc17a8a7f0d2a1dca4e7c61120690ea618582e9139e0ea45668ffd14ba0f8c83050798a5a14bc68550778b56167283ac4430cf541ce32c8678a0e3214442a8825088a33a2834c1eb05093ff653885bb20d22b241f183a120e22ab47fe8c40a0e31e542d787b90d263e2c562506f916630ac5d28c41155a41b62a187950b5e2f4e460899f06aa1fa407a8bd2a0d7040c58350699486284c831c7a112fa30ac1f19051a0a233b21d4c9cf07520ba282ccb910df2196434c87d70cf20acc58b43a987520c2c1ee905914be41861d0903ea0b30f7453990591596291c50b89e1061616ec1d083f5155e14a4831902b1fca247c19681f503ee0324830864d20ce19e437c864f1581419e3498f8b158d41962db8dd4a0c30e84185885d1b42233c46e890f06f640cc830506387420c2c45988bb18562bec5cc8bb911b60d541a9837b2066104c2088103043605ac1789061a0ae052282fc8b315f62caa82ec529155d416e5d98d62a0b3291c50b89e1061616ec3d0897d130e2ec461588cd107240ac7f283a119da0cb40fb80c920ae0f74819814906f5415e43f8881104a11144165055810a0224121504d8f4225f45d8904ca0a31e844bd8ba50fd2185430b87e712fa30ac81588cd176207dc011830b20624144296855120a7108c472505190522094440885502920b241bf504d90a221546748445104a40c629780c912d9111629684450aa10ea618583e3074240fc2dd90310752412c3f3904d0c22185430b9053123e22f44c39050a0a716ec81883a9209a185c30a861107c6412c3f3830b074240fc69b90518f42413e1858a0f147e413c4598afb17320d547be809f06f5413e185902b065a03248274d3792f6261c57d88391a6d413e5078a3f1efa413c4604f7d86aa3be47be8106a09f23341bd8c0906f141362dd904b1e7130b66168640a097268445b8fe520560c2c5ca89a71072267c4668c1907c60e84819841106f60de448f832d05da0754064879d0292283c451c87f11022094451904304e10ea618585bb143e27bc53783e307420ea43d087e70fd225f430b861518562334815832d06f60de40648c08a093149c6d050478192155a818d031208e413c1b690512092181430887e313a60db482887130fb21f5c1cf8e9b0bea247c1e88c2b055e236c82587131aa6104417a904ca09340c4827904913423ce2827cffd06da3ce4302861120a2185c4e9904ea0a3015402b88cb07a21f6a4e9c9d30df21c3c3818b1716da150c5548717154d413e1b687d90fae3a6c2fa83d10fb20abc3eb85f511960e7c3f186110c0a1c4c1b6904f1856236c6a9841105ea412c826504f8fb20abc3eb85f511960e7c0fd81f70e260c2c2dd836d20560cb406480cf2096413417a87170e4a104446d88cd06f60de45bdc14916f609c2826c05d14b240f4554504b8d261dca4e9c6f90e06274c38b89d6a08f411c57589a1209322dc676504795d640c482386150c2e0f8c4d088b7205616ec82489a710720e842098411010e0bd460d8703141541264d088b72056267c46681fb03ee0c2c2dd87d9073e0cb41bd83790192052444088a3134e20e44d08cd308220bb411c8d3904e1411e8188ffd0fc941162d58496a08714b432a885ca083391c48a5031944226ec81b86050c22299c2a18b6d162e17d42f9830b06da40c438987e3074240f4525903f819e354c618cc31065940f63ca85430b5e16742cc810d0216058c2f58509086e12fc7a1903b95de40e633082790da540c651089bb206e18143088a670a862db458b828d0c2e16ec1f190310fcd40de1f187e90753269c41c899f119a268445b83a107c616ec48f9033075240c281ac5290af940ce1d081c108250ea61d4830b05220f8c1bc5031934222dc815899f119a0c2c1f183a106f60de448f832d01320754817c14910fe22340fe502d8a522172815c30b07563f16068832c9837269c41c899f119a268445b830b07c60e841bd8379065a104404c8149057a3dba4e7c2e9139e306c7e28acca053004c007803ca04f0cb40b6837aa04b194c47250238d6e132c35f4fc5959229c42dd8fc4913f21f444f827106fa02640a44fdd8cb21bf433e4fc59486284c1f18fc30fce1fa427f86172041306e1b68c1b13c62924551853d0bde1f6c3eb8b6d056e1be47ee83d09837306c54f8a6513f628ac7e286170c2a40863cf897d130e30ac466883920370c2c1f183a12035407e43080d4983717bc3ed87d7056e14f4728836d203a3ce43028c1b1992178c02c8073159e15b437c8e7ca03b16ec7e150198c0a3ce24e7c2e90b76273c5508acd203218445568fb91f861a4c8088ac4a0333ce47e1c9a71072267c46689a1116e0c2c1f183a11f85273e1b689cf14921ac455149cf861616ec4e78a2d138e299451589fb1f8a181430b86150c222a5c2a18b6d162e1c3c1f183a1203a40643f388dd11b622dc466832d06f60de404c816d18130b24604501d87420c2c4d0899f134e22dc46688392037) (ReplayFast.packedGroup 6 0x2f4c8378afb119a236480d4e518fd2185c5d687e71486284c2dd830b074243b486d88dd11b622dc46683ab065a42ac1bc4acf87c616ec2a78acf1f861f9a567c2a30b76153c1b6871321e23f0c29e85ef1ca21fa462086052132178c66485690ace135c218905f01ca036c567816300ae01f403a903b1cf943c62f785bb0a9e3f0c86d87e9027a181466450e98b624242831d0630bc50a8e0ef82a30f862052828c6f10ced412e33e89910dad3f864c8867885d303446b142a39fc2077c1748bbd153e28fc50789d9159229bc4cf88d1134222dc185902b2096414455a852b11ca170c2e3864d093205140a182a3157a1be436b86d1132219e43b28818a0970ba47f08bbd14de2a7c2dd904aa1cf14743204fe185d2439c8748a6f156a43bc51f8a0f0a9e269c41c899f119a268466988b706163f941f183a12066406c1bd83790822247c196806b028205140fb823901aa34e47f050ef934e20e4876c3e321d70e846a950e9977a0ba2873c2e9203b153c80e50e58cc21e42871c1410b8d0ba61748f38a1c323442e650df8e4e2afa831c1b10bd1417e0bd80ad01d50ba6174830b06da1814305906314de2b2455a85ef199204f41f190db20bd43760bd856ca1b70c2c1d08d5306f6435e46688daa0bf182c55a86111556181452d85a920be435a86cc2230481435e29e85ef1ca2159c2b48cc90bc602fc0bd80ad02c610c426b832d00fa01bc1cf84bf15de1f72831c2e90c16418c8658a68a0c7418c8658a70a0c718142f78cc9027a1e844be88cd07423a9a604c30b065a0dec1bc80c9033a3022174c2e91e7241463058a03146629a454c9063156933d637c87dc85d33ce418586170c2a18441748a1f137227bc5378a650f420fcc575903112fa25ec5d88c2b15f63df47b38ef9019e336c570832f03a641e2174c6150c2e33d417490cb153d413e3cf897b15f634f2174c2e90c22185430b85bb20a20fcc57583a1209d4146185879f12f62bec1f1905121ab00cc01a835aa0a31e7c4be8c2b20a1408637c867c99eb418451589fb20422a7a1d5c30b075633d2864c4690b4541861f189f4a00307dc83849f586164182174c08b010e28fc619864a83bf0ba40ef8a8513ea42b486449f583be2a1453089f51342230c80050d1875e1f1c14a837893eb077c1748a8521a227d452690d3912e266441c90129f430c447d0501387c642124fac3f31e722bac65889f514f22f8c80950d183be43368668a84a19f133c58650cd95022984865c31107e62bfe1118afea193356453d50b1a15a35624fac7c90f8a0ebc1d889f4a15b0fd44cf50a5a0262934842c3a71aa5404e3ca85430b5e0c445e94fd5944a003c0098011126127d63088a790f2a150c30a86170db6288c4f989bd0e261ccc5708b0b0dce1b8c53f8a7d0d2619644fa8790893b25f41facbe3112d077e17481df202629cc1d68e01131a2e6418583dd15720dec0a08145210a2a8c4cb883b1156264c60c88b7123e3f9419681f70f3e2b2c7ea8b29148e285c4f08a5f01aa0fd442f8865155e2c1c4168531093a170a7eacfd51ed1404e0ef82e907c642fc852879f156a42fc5198a03204e404c52a90ad2161404e85f8e01131a2e9462090131549431e29d856aa17f182c85841df83be16ec17483dd217e431645e89991c01430e416888106aa43060cc809f029142fe813830b075a0cb47008993131a26644618b9910720dec6a9809901aa217c43d83550332052285ec0f51a2542ee16582c1048142e60d1860f15c142de5a1832ca16b004449450b3802225a2813c30b075a409a836c30b075a41b4813cefb1326263445b8b99204d41b683690b18fd242be851899ea0db27ec51585bb0616184470090ad152e2f8c8368a50a15b185430b830b075a38044c9898d116e2e645d2832d06f60de43f390ab81823022854cf9b01a9429e3cf90a592fa428e5f18e00a143265c41d8644a13f025c29a857ca13b196433e509b8e4e2af284cc5a70b6a294a84bc64f10b921de010801f10ee048284ac4570cfd424e45d8c250241424622b8566a11f247c7f2908d83ee2c02845c535013e15f2844c4510acd077e17481df210a29ca843c1950c8942167008993183222dc367830b075a1e8448f832d159607d40678a5f07ea2abc2948d7913a72174221864d0d671a6433d41df85d20f8c4e9404d8616264c4c688b710ba2e641bd837903be1acc138804d03f605240648330a10721ec6744c2d8616264c4c688b7173242041bd49d386160eb4700898d17322e941bc87e70fd20b2461689d29feb1acc1384c2d9c0226345d287e90c2a185c3f383ad06162e641bc82c906f6265c41d8993116e1b3c5f185bb18da41fc6168a1f13de212c570888102920344198855503aa41e27e4c0d1066130b6367907f0fd2185c3f382c9188222dc185891f20563f9419681f7019e30b48368fc893a7185c70089931832274c7fa5081861640ac19680c9029141fe29780c90aa9274e70089930d9e31b44cb883b131a2e9460c88b706160eb43d0891f20563f941968a0f147e07dc06489d2a07b2cec42c4c8f89fa15ea311c623191e31427e4c9ff145e274a616ca1b13d6274e83883a98c2a30b2174c2e907522a145418a6113a62a041f18fc9144a26fc302861114f2150c5b685f5207a29340e4908111b241fc5e45081944a))))) (q (q (q (ReplayFast.packedGroup 6 0x43ce37487c6a19b110c6bc4dd78dca1f1a0efc967150a29840ef8a8313a6204c53f83e3219a1814305861114f629e42a187950b56166422d871d0fce26846698dd6a19b0f8c3f489a71072298417a8417038210441d183a520ce268c72389a1112a288c4f989bd0e3a1d7c28e8f59161620fc02182210481419e0e48416a0af0c441aa8f7d1fcb14bc04b896c843b194c10e868a9fc33f843694c2d8bca417c2b649eda0fa1f924e9d0cd12cf01344b390c5214e2b2c8338aa31c02264c461830b075a333c52f8b7903ea27b430290f70d9e0c2c4e9855093db27845398b7903ee38044c986cf2056291c7f28a17075a0c2c19680c920ae266441c8dad1a6e07044f6898d1156264c36782ed081a41c461684ed0a56170a833d0a715962de40fa83ad06160cb4807c0bf193934de8508e00993b16c434c8457193a19ea4b3c04d03be2b3469b8a7310262b1c17a83a121e629cc1d0891f03ea0c2c19680bf12ce18144098ac7201e2a8c6678a5f21ea237446c88c321ee42ac56086f90cb2419c33c50f78a4e14a455787950b5e167407a8d28a1eb29cc86ac2f513d9403e83790bf0bde3da42d3903692cf29cc4098ac705ea0e8487983a1123e07d44b38aa310262b1c8078ac10df219647e1500f94e640ac1d0830b123e403c17a900b21a9403e53982f50742291c50b89e1201e147432090f713d9259e5398813158e0bd41d0896721e730ac46d89ec92cf153c5398813158e0bd41d08a47142e2784185832d123e02fc0fa90f321ea17bc55c8967038e3fbc20c90f7907225024b3cfe505ea0e8487b8967126a236432086450822146c28e81c107be2c324b3c30b1156170c6d085c708560514847851d0996259c32050f78742247c0fb830b065a0bd429c8537211e20a428e88650c8203544a08839133943d685f878b1f8543ce1d0830b14e60cb405f8813158e0bd43e886f9158242fc29390ab21ab23644f650bf88ae15b2855c30b2015420632081970c9541b628e84d10eb140ee32a88249a6f01345398acb06160e843cf897d185633b41ee8d36a04f115c7e04fc9817e15b27e0c53b0b4a159a1d5c097020d0cc629e85ef0ad10b2629e85ef21210a8e2db89ac809b0c2c1d583ad009a287c4f78fc114ca38044c9898d116e2e645d283e3217e0dec1bc87e9175a1f9c0ce82c915c221f4840404d87560eb4151830b1f820f8c85f83311c02264c4c6899911862e645d2883906f61fa45d687e7033a4354026808913d90cc685f906d15310136185898d17320de4164837b132622dc198806d10962b844528881009a14bc83c814903ee3f227e1c6990cf12b6e56d832c9f830eac1d6830b0a9e3f0c305861707c640ec8138e011326263445b8b99065a3f041bd503ba0763802837c53b0a7a3da281dc999107242127e1c54f07c642fc7e187e8a06f115c2b5501d8a6615ea198c02100460cc27d2c0890ebd36b67008c1b9bb2190244fc08b1eb10eae151830b075629c450f89ef07c60e8444f8a651836181430586150c2229a453387950a8627d452585af0b3a03d45e98355185623344a4902b1812269c3f34c1b87420f8c4f789b9143e0c2c3f489a1133e2334468837904be40dc534852b10ba170c47c864d093236b4535489f85460eac538836d113e1814305861114d2299c29e85ef0b4e308c2f28569035a02cc82f80e502c5227e2a783ab07c627bc4dc87e91342267c4d388b7107243b480e8a6906160e841f188cd06f605140a083791b56247c19682c503b20a4485543ab85460c2c0ef83ab113e284c5218aa107c60e844fa8a5d1f4a182c30b86150c222adc556906f0a861e542d7902b18362bac5e988cd181140462d78ec0959f03d481a48a38a5215ea44fc30b1026228c56783e307420bd420888dd11b6236445b88cd174a0cb448f8fe506f61fa43f38bad02da07dc0ce860b0e4a1c5c5018a33113e2b82567c30b153a2acc50589d5147640ec305852b07c60e844cf88e5119a2344326837911f2170c12f8abb093236b2451c5bb159e40444d0899f134e233441c90f3114543be4798464914722dc1858a9d141627541f183a120661044196891f06f60de47f282ed013207dc4519080a02316ec18590111806185c1f183a105ea1f9c20887250e2e237446d88b7119a3f94196891f06f60de404c816d03ee2dea808c5bb06162a745058a3b14b20f8c1d087e918821f9c5d68aa90f2a150c2d78bd3185623348158c08959f2b3c8779010a1b71b44830c7d10bc52b3e8308a9c87570c2c2a78acf0756284c4ee8ab70c160f8c1d087e91342267c4d388b7119a20e448f832d1fca0de41bd90ed082207dc0a0814505da42aa6fbc8ab12690eae2a782a303be204c1d58df71342267c4d388b71072436c879c3e321e30e847d150db919a0c2c5598a0b13aa0f8c1d0841308220cb448f837b06f23f940e382ed013207dc855c0d510be22745838ff904e137de0ef82a310260c2c81d83e307420bd43f484110c0a3da446e8c23118637da81dcd5915650eae0ef82a321de0eaa80dc64d1705394628185248757204c1f1830b0fd21f9c5d6860b0c2e280c5198ab3074243b486d872511ba212c45b888107560cb40608148959f0a8c2a785bb07c62b3c7e18a43142614f42a7830b0fd231045d686050c2e2ab43ca85a7184603d47288a5d06aa) (ReplayFast.packedGroup 6 0x3832783c78f001a002c0048f07020603dc4ba89b71fca25cc2d48e869fcb00340058009232a25a47f28f079e0e271c183800d001600248ca8969237225ec57d8355206226fc18d83dd13853c1e183800d001600248ca8969237225ec57d8355130a309462f878f005a00a4743856d232225c42f7892307ba14e4493831b1262473c30389750b5224b40e48f06a39f003400580091b3a15f48e6c9b70b5225d28c8d1b9232225f28e5c78d005a00ac8c651c984520d4a8ddc00d001600248ca89690f3a25f45f191baa38f0fe477c87e6a38b0a0436951c38f1e00b4014800d001600242988529124625cc2f7856ca383072449651bf87d20d4a8decba5195146ee3c6802d001a002c004802b0cfa1b6c38187c512e146e6006800b001246548dbc79d12d146d63cf8bc712f546ce0db81b1073145ee8bc917b0395209e006800b001246544138968a36307248d7cc13082546b639f873d010146465f19190a357016c0148027027604dc08681caa3530d8c3de51a785ea4696111823c93fb27f41964d758a52033c6ba8d6ea3470d844db51a1827604dc0d381caa33f1bcc368519d8926394424b519b844624a28ccc07f0801465e2db87b8a32b1e34016802b0d65464e17a8928a32300340058009112e249c18d918f992a24c28c6c6db0cf9462e3e491899b4226328c3c1bb0c89461628585e8a30716dc0995181835e10028bfc9bf0636249a358c9b3001a002c00480ff06aa231c4428d6f206a14c44b986b1124545f62d58974a2f706a440351798356072a8bbc3b90f9d45d637e86fb00cd45ce111865106ae040c412517186c245be0738344a2c30e7c1a44e5b8afe396c346514f8d3e125a895c4390a0611ba82cc46108c62b8a81ec3cd079e019a5b9c7d90fae0f341e78b7293171e5455787ad0f561e1452489e30612453c4c5916114be0d8c539822308ae2a8c294845520b22b043278cab0e062b1c81e912a99571f643eb8679031632aa82cd0591fa545b65d88d78a2c3262c8a78795155e1eac3c4844322da03fc1848a4913c614a406791610aae0e7c1d0890f0fb21f6c54a8afb17d605fc1aa916b87b60e5a8b1c52b19b5262e8a78795155e2b344c58a5f08860c248b7498b8f0a1eb44c586db0cf207d45668309064e1e241b18a731322088c1db832b11662bec1a983db07ba2a548aac39d072a0acc8aa498b959a0c243ca8aaf0f5a1ebc3c487851492291c50b89e313c2458c563916b1126230446d894512c645c41b18a7304460edc17a835706a644ac4c5823d0eb6090420c80f5020604141ed83e5152a07d40fb87130e3e01040dd8eab0cf23cac7ad8ae102660aac68580670836035c4ae5171959a453c22183090f2a2abc52f916f876e45848b6c457154545ae5f18ae9159945a60ac85e8a2cf35e45515165876e263a8b1c795155e453c22b8aa30a522b3422183090f5a1e141db916303ea22ee45d832aa2c719e43788ac10c9e2cce42e89930f8d22ee2948b331175458629480cf1766155a8afc42f08dd45763078f54a2b72394460514f86120c9c3d687890f0a453c566915b06c629cc1119153076e0cac4598afb06a60f6c1ee8a950cf63fa41058991072a0e748aac17d07b1453e18487ad0f561e148a78a730446454c8aa8a950cee45743ed8a4913c61c3c5c8907b0e063a845608ab9158e2a8c327852b11ca1c544a2868aa2bb088c184839f065622cc57d8e90a2ab1e143d686771492278c8aa83cb17d545568a787850f5a0c9c3d587891492278c8aa87daa29f1e5455787ad0f561ebc3c4878706c6453a8aac67b17d626440bf839aa2a707d433d514f86120c9c52489e314be03fc8a7915d152a457c43988c106aa0f6c8a98aa322aa047c205832ca2bf297c8a783271492278c5d88c2b065a0e7c3ec87db22be3374551515f8ad63a8482f82ab0735457618483dd07420d5458fcb1f1181456e3c387af14be453c3ca8aaf01fe0c2419387ad159a386c459915515f62a8c1aa856b14120f6c82f915722b30f7454a51578f120e5c1ce82a907b1386e1848e1aa2ab14a445988bb18be30942bf812108b6010424951538ad6159c82f8ea122a30e5c154839ca29f02fc067856b154545361d38f8aa2971d645cfcb9f0f3d452616281d904dd3bf6605839b05b63bf28a3c2130cf145161dd81c30831450e1aa913107ce21428a0c77f065544fe01b8b0b226944f64a1875aa2770eb489cc32d176a155289bc1ad022144d627d913383462b82898c35505960d5a897c0c1061e0cb25f9c5690ad6062c5f9512d8d3a011c249512b95822c263278b08a253114c7e051278022004c01d461f8c3e3142892c5331a15448e014802d0add4486295911f92de2efa88ec52b0b8d446e3898c28a23302fc85b5117819e42da883d10713292f265e4898c9c1f07d4707511581922092849c021003e2dd45ca90931369444e43c8924a223263445585c2993f1e7c2948c9ea21f22a44cc510d8ca22172885cbb9110544261778410a20f391c3ac4fa581163e925f5c70d17d5441601b80330afd440e38b87e6a203214487fc83d008543f6295896ea14b014c48649d39f9a1fa24b3c0cf0aad077e4b38a8503be274c1f190ad0c16184453d8a79112e26645f18839214942b61f190ad0fd143ee344877d0af543e637387c4a1ef0ec43e450f5875e)) (q (ReplayFast.packedGroup 6 0x16b48d5912306ce271c11b8fc5019210343ad875f053e227a206c79f130a20ec4c18b3b136226ac00e840d05e63d648268f2f0c92485e27d8688a327363c4db83092326485c1aa5193801a002c00488c3129223744c38411236e003400580090b5e3a548d5801b06c6464a90bcd8f136e00a4013921581ea16b40994afd8f2e016c0e58d8f136e0c9c02e800d001600244b883d901022bf42d78ce512d12bf66c789b7061200a4013800d001600248d5813301ea485457e8968a42b0edc6c789b7001a002c00483631252325469ac3091326266445b88c310720cac69a83508103209c02e800d001600241ed83dd124e0e54040880aa427381c46d521185b21b4a907c2e3080d483614083fd0739482e01588dd11b621745f1864d15d21b6c7e15209876e0fa418489a1134e481e45b88c310720cac1a98239240d1fb639987eca40f0edc20852058266045c50c81b3100d480e1f2822b06a542360fd908c9f8b0ed47e251ff837604ca678c3dd19e1020616e80810e820a1a8fec5710612209c006800b001203d408b81ad06aa06cc1ee91e3872e249a0d3c029004e002409b813b034e045a8efc3d9072d3bce32788829b1f003400580091b1e25a4193811906d20c24013802b03921e844bd898715f620e47798353082e086417391de9de70024005800d1de625c46c789691b3a478c4b991eb1246181c4ba853b0b4a3a1a8f1c3e5136226ac1f3800d001600246c789691b3a07243d089851076192c278884b125e0fa44be8bb123fa336c2958624a19f181c6b74ef3801a002c0048d8f12d21e844c38839130a20ec4be8c2b17c6072418483b71de60cac6a98d0707ca0f9c0e489b1135600746ce87cf0c9613c48674d8f8612003400580091b1e25c48fc91e312e547e61db91f8a3c7363c2d891f29b1f0024006800b1b1e25d42d58009001a002c6c7897523c6271c9008309240640fc1da83b3101a278c409801b019e1e540e491ff01ea03ec07b92050c8a1814305859d0a86248a902c309136226ac00e8939126a250436788b711862e9441c832f06a61c8c20b81d305de41c2901c009001a002c6c789750f2a046419391faa4031e54413805b001a002c00483db07ba0fa449389e3101a201440386290c6218cc7a9808105ba0e728ffc009001a002c6c7897523c6271c067879503920c24413805b00be047c439887118562bec1968355073e0e841ed83e9124e278c1cb880d0fb6201c2e985fc9b1f0724006800b001203fc8fe897323d6248c29886071b1d47f607f81c9019e047c4398bb119b92ece0678bb319b947ee3de87b90d360d928fcc0cf23ef0cb445b91f5932632528f9c05b005a00a402f856b224614f4300472d8e5a21421fdc3fb06aa06843f451f18132051a8f7c3fb01f60d526c3c7a11b0e15fa8f6c02d00561a5c33f51eb805a00a48f4c5ef23cf14f42b650578c161fa42e383db027a0e5a46ac82d11a90fde1f989b113561e844bd8ba515f631041fb87e7175a415a8f2c8c7110a35ba8f1c5a723c314ec74346b193860fcc18886110d61477e129919a9fb7425c7ed51dd883e12928edc94906ad40968129058a27714ac89d51d98f0e200a843c613210d475e082857ca3a318bc2f151cd8c9a239289dc0cf2275472e6cd8348a37736844bd51b9801a002c004852b0a5247425ebc7150c9e2f5a819c3db1deb18144054c4b87c240ca1fbc3f71de91c8e3918c4a82e7105c0b98410a32b13346bc517f9e0e104c0b88d629e0f05d46b14827a39a0c1c006800b001246e44bd8afb23b20d5407a8353104e46ec00d87890f1e26ac00e8f07045645fc44f810501f625d44db918d8b5a16728bfd1d9001a002c00491b9130e20e40e38413074a0ed48bf4f07801a002c004919512d246e44c2883b2396271c8e6830712f62bec8ec835501ea0d4c4be8c2b17623c1c8dd801b0f1a26c44d5802d0052009c00e802b0c9619040dd81970392071c4db813123ae3ba417a840f13760d74498832b03a641c427f918d2295475e006800b001246e44c18e472376006c3c6802d005646343b051cda3b2003400580092372261c41c91bb00360bcc8eb8410a397472c3c7802d0052003400580091d0e15b42f789230c9619040e48607239947660058009001a0fa44f188270f120f6c40587132372260c72391bb00361e34016802b0cf619f434e86db1af624a28e1c9851076260c723875f081a192a413d1c313c6181441351c38f1a00b4015918d238547561c38284a38746e44c2883b0c0a3fbc183800d001600248dd801b2372260c723897b15f6473c02d9179130e20e462f897d11a230ac5d886051e0e26c44d5801d23aa0bcc3b0851b23ae104420c83dd124e0c6c8e183e7039224c44918ae110aa0cb4195887d10c203540fc81470a5620942e2841f0aa1470e00480510c0a472c4d889ab0052009c31786291396045c8e18d6f0afa15ec4db810502662b842d988eb138e154420e8446a3af0034005800907460ecc8bf51d5860e003400580092376006c8dc89831c8e25ec57d91cf130a20ec3028641001a002c00491b9130a20ec30291bb003626ac00e889f23a7070432251d192ea18a449151cf85de3be43ad51cb801200340058971239e249c18d8931237225f45f191cb15d1473e8e78993183246e28e7d1cb23230e9c3e34fe5875a) (ReplayFast.packedGroup 6 0x34005800900560d241cf8413037604cc8e0405f8f2e1e4202dc52b0aa900b600e89bf104e00a4006800b001200ac1a3835f2335007600e89e307d2016c016805f134e20e42c7402d805a272c00e89e31186069e4d08c9a80bf00b44e5801d1936278a02dc02d139600744f1800d0016002402d89690f4238b44bd405b9b1e16dc4db401d805a363c4db83270052009c006800b0012069c493801d069e017c02d83ff138d017e00e8d8f136e16d40f4405b95fa0c9c004800d0016069c493801d069e363c4db8029004e017c099805b0261017e57e89b31292261c00e87930012003400581a7124e00b41938a19035a3d64403405b8f26209c02e805b0f6a3c44403805f0362477a57ec3270012003400581a7124e00741a7802d1b1e26dc0148027138f045c8c149b3864e0024006800b034e249c00e834f0052363c4db80271366460a02fc82700ba016c005805f00f618bc0d885fd073a1f5c3628286936700743c98009005a272c193805d00b6045c50c81b323fa26cc403434f8f26209c02e805b039606a40d28afd22f50076004800d0016069c493802d1396363c4db8327104e017402d8029004e25a43d0897b130a261c57d883b107200742c783db069e25cc4e381330376072c0d28645182e0e5a4e3c01d00120034005834f12e6448c4b4802d13961e844bd8afb130e20e42c783db064e017402d8a1923fa0f643ea88070f0e3a1a1a7c009001a002c0d389690f4225ec57d8987107200742c789c71e3200b44e58009001a002c4b487a112f62bec4c38839003a163c4e389851076363c4db8029004e03d4081834f0266431c8c3458f9b1e26dc184805b0052009c1aa80f50b1e04ca4e3cd8f136e0c24014802707ca3ba4898841701ea47fa4d8c3b31fc50076006800b001225a43d0897b15f60c249018309005a272c006800b001225a43d0897d1856344c4e38fc512f62bec6808987107240941aa83530206464c114801c93570ff41ca401d8a521e844bd8c5f136226ac00e904d0c1e41642bd519387660cac14bc297082140960168d130612272c006800b001225a43d0897d138e14a44bd8afb1a02317c0d389b11356007478c8103069e431c812857aa18f1e844c18b3b12fa2ec44d889ab0af242e46bc89ab003a1a3432984231a153c66184802d13961e844be8c2b1f8a14a44bd8afb1a02261c62f8bb1136226ac00e8357206a15fc30390b90c1e21f40a580a91af2107457240a9819202a2689cd8f0b6626da60bc3d90c0e47ac4914b858612344a2c7c1bb039606a40d28c1687ef0ed40e391ae834f363c4db800d001600240d389730b660024006800b034e25cc0f4858f12d107a60168d8f136e016c014802700121e4c8f9880d22f648120d3c3dd005a272c6c789b7061200a4013800d0016002429483f70b1e276c0d3897103d2482c07a91ff19e1069e006800b0012363c4db802d07ee069c2c789db06c624a43c983a1101a1ee434f89c39f16006a2c7c32700ba016c1b683d107420f7401689cb1b1e26dc01480270f4246bc4bd81bb15f647f409943f79b1e26dc1fb87a10b6e276a1fbcd8f136e16dc1d0897d1856247c01689cb07ba25ec57d8f6703a634041848fc5130e20e462f8529136226ac006800b003a00244b48411052e3ba4826860f170900b66c789b70b5a00b2040c737103500b66c789b70102043403d882700ba016c0168029004e00340058009005604cc0dd9179035206941fb859d0f16163c4f1880b138633c4493839d050e1b1433e49c38102363c4db810d004e00a409981a900b645e41fb858f13c6201c004800d0016069419388dd11b630645f18f591386380478c89709eb3209c02e805b001a002c004839707b23c6640691b6982f209c006800b0012104c678839f23c5163e6c789b7010204347ac89c700120034005805b004e00a4099917907ee16742a189230a4e06ec0c78309135600741f4860b192626844cf89a7116e230c42e88d110723f141aa835303ba170c88e8cf10856027c7c1814687ef363c4db8081021a009c0148133034a06a40dd8f59138e209c006800b00121e5c3ca89e312d20fa41fb87a1124e261c1cb8839182d16162d490c68103363c4db800d001600240408f5912e5020604089e307d2363c2c280090016003404089e307d2016c0e58d8f136e0c240148027026603d41aa88c3129226844c387e90fce182c4918543236e278c413800d001600243ca872718fa24fa2c2c571136e0c244d889ab001a002c00485af12d21e84818897b174a2bec77b87e7175a3df2040cd8f136e016c0e580810b0a0024006800b0f2e0c2441387910c9a163c2d785a912d2271c3d091b92375163e4138d8f136e016c0e580810b0a1e5c3c8802d0052009c099856b01ea163c4e34afd872e26ce40683d88b1f02048dc864d001200340058309081a264c64a878311ca25c44a4897d06aa48048db45858052009c2c2858f02651036326885c8103363c4db8afd1eb21e5c02d81cb1366017c206839f0102464c4ed85af101a36cc40387db16ba3c642fe51939b1e26dc1848029004e1e844bd8afb242a0d527acc5a923c1103657e879700b6072c6c789b706120c9c4d5800d00160074004919307b60f941f392010102201c40589690faa203c389801b0f3e25f44c18c2b1c8e2cec195832d1d9e))) (q (q (ReplayFast.packedGroup 6 0xfe004803e9ebf00247af4ea180123a82629c00918a53aae0048eaa9e0b00247824e9980123a62663c009198d309e0048c26962f002458b4b5980122d625b2c00916c92c660048b1880cf00240334b1180122c42577c00915dd2c560048b149e8b062c0bf8398866f3f643c7833721d225a219bc00900f20cdc37c870d097e242c5f58fd90f121e3c01d803f23fe2dfc22b856d02f617a47a251ff80123f6419b870d00f21be425f893f0f121e3c01d803f0b46178c4ba89230a620c1c88f51e38c361f928e0c4db097d46c62d980ea9fb3002419b890b0e1e3a8219bc0090f1200ec01f833716fe25d219bc009236225a47ec83370f3a261441d80790bee14942f78923007600fc01c86070c8a06ec8f191c123fb16cc09951b19fb646c44ba4fdb80121e243c78fdaa363002419b85f900ea17dc0e580791fb214942f78923003600ec01f80390c0e478c2d884950d4a24a417a8133125a0724322894110721064833839f07d21f64406895c866f1f5c3ee91b1101a00244ae878f00ea00ec48585b10ad2159c0c3833708a6019c0e5893101d60f2476d804d124d46c63ee878f12d246c485f51f389ae12f28eac2a923a947b61578300a3632d0c1cf8307017e0cdc19689309fb7169c7a14fd980121e2403a803b007e01e47ec87d70fba3544409839f12ba25a41f48fdb23da18f45ee91b1125947b63c785e5169e47ae0be81629fb725741f48f2512453f66004890b0f121e3c03a803b007e01e4017890311ae3a842f7828d12463f646638d571026257431d89690c16168c4ba85310f4225f44bd898511a22e9441d85c70b861fa41d486410c8a066c26383eb02d62c327ecc00900f217dc2f784bd1246242c7508789060e1e3c3c68075007600fc017890311ae0e7c1e482a9124e1b5c49f8fdb12ba18ec30583e30b4625d42988c41133e23344688fd89fb7002403c85f70bde12f43c6890b1d420aa436b893f0792249c1cf87890f1e00ec01f8fdb1d2a168c5ee89690c0a36744964fdb8012248c3c48307005e240c46b89751e8a14c43038b9f07b63f6a8dbc9a1183246da8f1c1890bfa15942b1848ea3c30a9c1424c1587b630528efc70b0fb1472e0bf816497970c245e5513389e244ca8dcc52b0c162e228d7c525091d46b63088640a35715fc27d857ca34703fc08f50c5a18a2de28cdc80f100945f630d8d72a2f714c4303857aa24703f430e9034a18f391c6bd43bf877e032c1995025845e0b849084f198a623c62810c51705ce1dd27f1c51709213d6617384109e33186c2be4e87a3f238b63c08cda9b1f19146ec8c949a270fb45864c178c361fa25cfc80f100d2bf629886070af9278e29488e493af14a42bf49cb8bc626fe28986d093771d04316880a936f06540cb87e8904f0b5418042bf90161d9440341e98e2a00b617a83b71d5d00ae3e3802997c6236a013cb9f0eb50036165800c803b076c0e9832a801b0afc208400b8cb24082004c827005200340058009005600744df802d12d2009c4eb8349073e07a44dd91ed0db61c0c706897083d300744df8827005200ac1a4839f044607a24d9c3150a5e23920f4c00d0016002401689690f4225ec57d897d17c607a400e89bf1ece249c3e48afd12e1094e32584f10a3d009e006800b001200b44b481e9003a26fc014802700561e844bd898715f620e460b839f0822104c17382f5037607244dd89b706ba04c412980f504320d620f4c009001a002c1ee8927003a26fc57e802d12d225c43d0897d17c626ca02ec757083100b6016801d137e209c014800d00160024015834706920d7c1b087af0f6a0e7c494892d00ba006c17a81e907b60fa44f181c9100e106430288e283d300340058009005a07a48be46b198de238202ec00d0012002c00e89bf104e00a4015834706c224b401687b5069201744f18d1312e20f1c6c786b11395363e2d5802c9a270fa40068009001600744df8827005200ac1a38361125a0d241cf8d1280bb00b44138029005600744df83470f6a1ebc02e800d001600246c783db07ba249c7888e89100e46b439b828703620e726c7c00d0012002c0f48e9512e9344e0e489db8b1e104a0f4c00d0012002c00e89bf104e00a4015834706be24a41118361125a03fc1ac88c311ba0d241cf8d52805b0024005800d003a26fc0168311124e2bf44b88827005200ac0f489e307d20d1c1a4839f0f92264c4cc8c1910721e7c20989db0392468a0f4c0090016003400e89bf005a0c444938afd03d225c260bc01d137e209c014802b06912bf64138029005628661e38348938f03fc1ac41e980120034005801d137e209c014802b138e264c4cb8999183220ec41c879f13b61e4c1a3834906be0d841cf8929125a26740e482f5082619144eb83db03d1271e00e89bf1367209c014802b239500b600e89bf104e00a4006800b001200ac01683dd124e0d241cf83c712e21f2400e89bf00120034005802d104e00a40158349073e0d1c1f489e307b6264c4cb8999183220ec41c879f13b61e4c1af8361125224b44ce81c905ea19144eb81e98c0a2044403402d803a26fc4138029001a002c004802b005a230c4a488dd130e1e7c4ed834706920d841cf8d53125900b6006800b001207a446e8c19236e00b41a9458f97c2236a1a7cf9b01a507a61aa80f5003a26fc4138029004e) (ReplayFast.packedGroup 6 0x287271ac6db1af5017602e86489b2b10ec2374d158536104266cc3db1aa52b562f78ad49933024c0468457092119a65a09034869f49bc4d0834f148a196468a8d95147a392c05d8cd9149228c464c8a4101260234038806f00e619a430286291b3a3e5450e85ad1c72125c5168443229d19a67258a310cb228e41a78a451a2a365451e8715193229043c587850c9a19a472c85988cd349bc4d0834f148a196468a8d95147a392c05d8cd914921e1471a880b07b628c451c871511ba3264520864d012602342d6879d143a260c0e48b3b08261a241cf845b0fba19a42484cd980b201cc32c865b097e28e466c8d729c97196c039857108de345464c8a41012602343ce897d176212446fac44308ae35e45164d958126024403880730e061dd43bd880f0e99345668a86951479345668a869d144134563268c991482196451c87151c6d164e6018a48869f0d3c56a8c991482164c03980590cb2196c32e890b0f62392a512c16107350d3e1a78a25145a1e2c8484a25944a02fc6fa8c9914821e2c038806f00e6016432c865b097e178c7ca8bc39786016a512cd15143a37d41a7878b0ad228b464c8a4100e201bc03980591b2a28c429487a112fa2ec42a88f070cb2289425f925a9e0f110c049808d0876123a6cac7851bea0d3c3c585990876167468a8a1d0ad228b4038806f00e6197448580b30bca28947ca4d159bea023c1a7878b0ad228b43c2808d026603d468a8d951462166421d865d1215365664c8a410f4225f45d885291b0e36546bc4d15869e3264520810b14622bdc931434f9bea1e2c038806f00e6016432c865b0cba12fc48585e31f2a34545189265143a0d3c51680db217d0d3e298865b0cba242c04a8659147232645208083135e1e844b6897d17622f8c4b78d790f921f142688f0706521b941a7526580de01c4039878b1bea016432c865b097e178c7ca8d15146214c464c8a410cba242c02b828714721f0c3c680550f4228944be8a2d12de115c2b680ad01c23f541858a2907b20e6a68ac06f00e201cc3c58df500b2196432d84bf0bc63e542d68a1d144a16945164a258a56196451c8c9914821e34326809301221e844b6897d130602fc0678bb117c62cec51285510f921f1441884d1073e0a8436d8a3d0692199c109877514421c4c10e8689083a34526facdf5149218144118c9919c137d664c8a410f3a25f45f18e6124ca28f434a8df4a14b429428f5271920e147a937cc9918222902932cc9914822f04932514f8a5631726fac09301221dd43fa877a99331e2c049808d00e6232c64c86590cb628e487485ab0d3228b4518846f0a5212442218669229e28f49378df51a1e2c4c522526fa4de196451c86990126023432d8073193216ac23784910cd2453c51e87151c6a19b42218a3111961e2c8748a2d0a5216dc50e8091162629146d987d70fba29243da839f0fca09744d38a2110723f7a589c6dd162549be64c85ab1462016403986590cb612fc465878b00e201bc936c6050c0e496a8a7c093012201c403987750ef620443a64c3f839230fa64cc78b119632648748a2c9bab00a42094cd98f16336264cc6591baa024c048808d00e201cc64c8a3d10221a4c3a687750cd2453a80dc1610bd1326632c8a391932291434c8715012602344188993092a334c80d4d67846a095a64cc7851baa1a643df86591472232c3268093011a20345248d6714420bd424b84950cd2116c3ee8d49073e253441c8c989acf19744658091011a01c4037807306be0d8c11a8fd5143a0fa41848257207e19ac6b3526b99a6352a934cbe3106137563c28dd4a4cf1e042aa52659062196451c422f9dbe08ba05bc0b7016a1e42931c571011e0234038806f00e614a44b680bf026603d408b857d15fa02dc05986050bca3e52930c08f011a01bc92e525f87f21c943f5525d827604e40558116a4b7178c7ca525981ce15a292bc49522be125a6cac4431b29495637d844f0da214442204ec5878e3b122bbc7810aed494e54a8b031519435e86b8378a4a30a0c36b5249868e0d0c0c39248a49f0c6c1a1924d87860f14033524b863a19741a383430cf219ec0c384e524930adc033524790b6257a922c281072a0b8c36952438f120e5c1ce818b0552019a87dcb7718be43ea920c35f06c2012291fc159031948f60248490a477221c4d252378a7648da91cc65d0cf948de2d38566a46b139c0c58066a00714dc8015233863645ba918c17902c948be1e487d8a45b1f6c3eb83cb184d48ae2958ad8a4532bbc1e787daa44f15b433a83489fb70c7418f8fdaa44b3a44549522393660c4c412522180a6256c37551858a7a4614664521f81a23fbc6308d6291f7129c47d8880a43b28740088013001e24b290dc30906a5486628e91aca257125c8958492a42b02c40775211830e03aa905c71514f948165308a7f1f1629d2900cd3d1511407620e901ca3ff01c403780730a4e14f42bd86071f2945d64198f9496e71f741cf8418801300245b9503d801240f2893c009224d2fae0048beaa0f700248ba4f0380123c0a655c00919552fce0048bf296db00245b65029801241ea7ecc00920513d460048f50997b002465e4f4b80123d2a7adc0091eb501de00480769e5b00247964f4980123d2203ac00900e900ee004803a80f3002403c403d801200f27a1c0091e85)) (q (ReplayFast.packedGroup 6 0x25f48c18be31472225c5148c7d2586150c2a284bd24a1397636d8cd11cba1d6a97ac34f01061b6c941d2831af1346e1a7805700b219e468d92f39b4e33443e987109d3300541068e98a5b7399c32252d3876e373a955c7dd254b0e7c5e5529b86421e42684c1c11a11343e4658d0ea3071b740414c3b987646b2899c7970a761e4285ec0c1065d39e63718b0c9cdb0d3c038807314921d2c36992a50da1399e038806f00e618143038f95255639b26fec20d01ce15b42a0853f121510f621e84bc99a31b6c37c8cd09bab1dfc8df4bcf84462f3a6d3c6db0e0633460418a4493cb020c522897d1762369c51e8d79088625946ea8cd11bfa27926eac083148a288417a875b1baa1be472e4dd58e260d3c33e89910da639726d3c97d176235e4221834f0e0634d634a867693cb25f45d88d790886334437c87031472279451e4cd1869e1a7433b49e58d3a25f45d88d790886260c59d8093011a35c473347b7841a34d2041c7c51326306467087b725e633443e289930d9e26345d289971076266441c89af010608341a789e5146234d6961879093cb1edc9798a2d19a21f144c986cf191a26345d289971076266441c89af01060834038806f00e614a42aa80bf193629244f2834506c2287407f8afd1f2a4aac96949e5841a0d3c047808d00e201bc039833b0f224aac7ca860715fa35bc73c49af8f261e546d34083a5ea2884516834f13ca020c4d78d35073e1e442938dd5068e0d8450e81c9133a15542a8864b0c8a104c17682f1019a133458591329bab149c59c8a2c9a6b0d3c02a834306920d8407680b10f212b7607a89ce8f6f2b7463c8ccb148201cc038806f1faa33449798a2d069e27944d788b7191a34d4518852919ba358c6bc8a1d017e110c6ea87b70f221e4c52483090c224a6c42e8f911d871a046a247b780e601c40378fd50a964b6c1a7808f011a01bc08b83b7061204cc19587b722a53756518834f011e0234038806f00e63e5457e80f5026204cc1b187b70f5e3fa471587909a6b332c520807300e201bc7ea8cd125e628b41a787951a6a384466d4d35918622dc6658a4100e601c40378fd525e6023c0468a1d0b5e0c2494a836314420edc19680bf217a04ca668ccd1060e4bcc516807100de01cc69a80af064602d418f8a291faa0eb43e68993116e37546678a1c9bab023c04691829a6b3b0c5108d35063628a43e289991072375434992fc9bab34d418d8a290f8a266441c8ec31442375497eca3d24c30e9c86a4dd58f8a26345d287891baa2874651836124c220442d78da79492326c5184d359a6a28749798a2d00e601c40378fd5060e47e269ac07300e201bc7ea8ae913261b3c45b92f300aa03c47618da700e601c40378fd514420c1c51680590f86180c1a7808f011a4b6c1db8ae913623f14195832d03ee032469a81330b5e1edc51890cd0cf534d64cb883b13ca020c03789af01ea04ac08b8d3507d20f941f383dd149228a4190890b0836342c5838ae119d21464320878f00e201bc03986050c12390c7ca84370bc54b6e02a80f1011e023403792da9d8701cc038806f25ea3f5434d830725e628b41db8ae9132622dc761836323f22872761c30701220234761825ca5b74a5496d8130a5f70244046820703da095a97cce0712394bde1f48b6b19254bd634d8091011a33da979cccb15f22902978c0e725df0d741a352ed8c0e170a67bc21319ed4bae1d687c6a5d30fa490d52e7853a0a6411e51dba3b62532972cc6f12d5498693087bea5c745944b152e186c63ad296fc3b713f932962db8ca4a5bb0e9c8c8802921a94b6e2d78116a5b30f1c3ee48d591aa0f0296bc0e70ad94b5614186d29737150c5cd4d3b87ba34ea969c793069e37543c852d187ba421277acef50c8937560e4831b14520e9c1ee8dd50f8d0b06209841905820bda967c69f1cc94b363528496a597024404680710d4a359a964c43908dd4b1e1af8deca58b18146ce526d946214a422d807100de01cc518846f0af610e421b926ca587151c2a2890aa5830f6c1ac52bf86120d5a95ec8d10b8547fe29d91ff14614aee30a8c50a5730c2459652b7802e03aa95acde70fcd4a6e3088529253615ea952c07100de01cc302860b1f2a4a942f2429b85360a8420c52b3899e192a958c29905ed4abe1f687e8a54b12ec95252ad85da2142953c25b254e08d2955c54b0a92242a954cc9125454a9e048808d04ba078c12d52a580de015495280150506058a952c07100ae242c0b08284a547182c64952a18a8e1e4294fc6f30fad31ae1f48925191a20e449c89a118d54a7664681a6a53737e448e529987761f22930c79524c14a5e9048c92a52b023c0468055027604e405580f0908f0bbc42352938dd20bcc3ad52918a523172947c5c30f8a126436d86d0a51b2ec44a885510d6a13dc5b3528b8a921e42392c77f08c2488a1fcc72507f21f9a944c3b90dd23832647c4ff191d2cbe2a58b2ea50f08341a4528587d61ccc3f35283888619da940cc9324ff26844cf86cf17c6154493ec7c51967110c659527b992a311402d4e6d869e17943c8831b1cd9164e3cb8592a4f31e3c2a380ed069149de1dc8410a4eb13c427f8758a4e70fa4596526f8976178a932cbbd1ae5498e17a84189b0336043d14dfd8df237f292dc4330f213c1e3a586d29cb3193c35b4e4b819e) (q (ReplayFast.packedGroup 6 0x292a520c04704b528f6170806e947347e4529406f80aa01ba518c77d1efd28a611b8a28809b0c9c02644a98cbe12a2465c3091ae91d1e3c288ca8e8b01540bd80668bff1d1403f87468bf717ec03185fe945b1dfc9114a298fc2077a510c03720b101363f0804c943b00d47e544a989524952508c30b227527963c68a109317144c7a3490b8c9e3522465c78b1ebd165e01b91348b23198492845878f26262a1a7c65b1f590ce616c9068812707bc8ea409183ca4782047c0b3226d0236221848c8107124c281849680e7036c05e407180aa2dba037c0111fb1015e5508acd139e2ab202ac34f00aa1a6434e86951482288451e82f50f3e260c72388351cba088c11e81f50cfa110c22b84831195015619c8a4100aa1e844be8bb100de28b404685ad1462433402b8339148201543d0806f145a02342d68a3118320d3c33b86db13c901be039807100de015c7ea833914821e844bd8c5f12fa30ac1848083148a0d3c22b8c9915aa19ec22d81f523fe3f24197408d80ae0ce450e807300e201bc7ea8a410f4225f46158309069e033c6d881f50cf6110c62d4055867238e4049808d092e110c465807300e201bc02b8fd514821e844be8c2b089612541848091011e01548af858706d2164409980bf01e20cbc00a81f51acd16461a7810b0b22165c48592fb0f21232e039807100de015c7ea8a41145a1e844be836718b64a5472543398106291402b834f0126023457c8e3f147a0ce40fa867919a228e44658a1d0b6e4a5424a836308b6288417a8e5d1286378a465c34f067207d433d844300e601c403780571faa2be451680cf0392232c2d58a310a5203fc2ab89af823e246e43c891891970d3c19c81f50cf601cc049808d092a457c08c834f067207d433c8083148a01cc038806f00ae3f5457c8a2d012202343ca8db923f60d94965880d0fa6095c97d81eb1492101c1ca83e913ea28a219cc083148a0ce4039807100de015c7ea8af9145a232c184808f011a22dc4618dcf065e36c41cf80bf143a16dc09987db01ea20347378354867301cc038806f00ae3f5457c8a2d061224e44b2891b143a033c0e48339176e191443985270a52181408f8a3101ea1e5483b491b80ae2be40418a450b6e4a541b18a211c7e28f417a807300e201bc02b8fd50612088c72e823d1a1e22445248afb237d020e039807100de015c7ea834f01060edc36d867903ea1ede6278dce8b27264c3e4458b888619fa2c3c69d0122023403892a6867330ac5d8807300e201bc02b8fd51c5a36c205dc7a5073e25f4615891e80b325ec5d28d4680af02ec4d08c19067232341a7805700aa01642c38a4115f2162c2258d030b261e546dc85ab0f220d843dc92c3041a19e497992788b27161c5208af9145a232c05d89a118320ce464686cf01260234518926d135e125452285b71c7e287451e891b18d637222c5caf9145a232c049808d092e12442d5926c8b0f2ef405d43398d32338205dc7b714820ce405d8593148a161c34e86950f4a288451e8983130e0bd472388391cba37d22c3c33914620d3c049808d1a36125c248858b0b0e11a47024d1b8f6e290419c8a31069e110c22b844b145a340c3d0897d12f62ec457d8d7f0f2e292467d8a3919a2451c68d8a209aff0d3c3c88d6d8a4e154268dc593148a0ce405d8a310f2e1f7452483c707d2088c7b38a288b270ce451887b714820d3c04187a10db625f44bd8bb115f6164c8a386770cf228842218457089608345168d0325861e442a887970f02292411191be8b271edc52087a1130e20e404186db067202ec518869d0d2a288451e9261230628a451c831b25fa1e1c3cb8e6d0b250ce63db8a41069e0ce46bf8a4486731edc5208d1b067228b43d0897d13062ec472390cd069e19dc33d8da7042628f451082f51cb90ce668d83390f0e1edc52084571c722b542b685b3017e28745b9c1c901fe30bc08f43398f6e0d3c6c18a451a3635b4516845716e62b5433d878f067215b26b6cd83148a346c3db8a41069e024c04685290f42260c4bd8e4718be435433b867b09221b6c6d38cd10426083422d8a3d147228842bd8d4705ea18147338a490eb61f446b650d58f6e29046fec7a112fa2ec48664d1b8f6e29041a7869d0d2a1e945108a3d12fa260c17a82231762391c41a823d1cba346a6fac7dd073e0f1c86a8a289b071edc520834f1aff020c3d086db12fa260c5d88835135e1a7434a8a21147a0bd4111823d1a3707d46fa867c935f020c36d834f0cee4bd422b8a2c8f6f232c57c8699145a1edc51885291afe26bc15187bb143a346c48d820d148a399c6c192f49aff28c434c8093011a01cc6bf87af24ad35fe1b08a1d03922be4516869911960d3c48d8a4501064bd436d8bb10cf224dc10692da92372be45168529119601c40378e3f147a31ac524880d0fb60e7c1e38d7f1452201c1ee8605123531ae07f81c90c2231ac4e747b78d320d3c049808d00e201bc03987950b561ee424b844b1a061edc75c880d1f2a4a8c52447b78d32024c04685ab092e112c6818795069e291404186db0f6e19e25b9c45714820d3c56a92ff0cee19f434e86951bfa1e945108a3d143a261c17a81c910722dca97fc457069e369c51e8791140a14fc485820d0cf61a743d28a2113060bd47238e5ca5fb020c36d834f00e6016434a87a5147a) (ReplayFast.packedGroup 6 0x83499a8a789ea314ec5878a891e6e29e42938f51266b1be45538f538c9e4cd27a8c78b1f693cde7a883cd079e3cda7a8c78f06923d4c2af8beb0fb92c3e3d0897b174a2c3c9a94c21873606bc0b24c15a5a629e2587cc150a761e844be88d10a8214fc4ba853d154a1e3c3c3852718422c3c9ab80671ea20e541cb827d027a0544008873d101618142e34f518a763054610878f0a7a150429f8975161e4d5c03387a112fa30ac4bd83db1ea207d4106934114f24d2c6e783b715593d4657d853b0a8214fc4ba878f0a4e1e2c7a88283154e3d4c805ca790612402a7a9c78f01d20d227a8c39b03e605ec10c9364961f14ec60a8c210f4225ec57d897d1856150429f89750f1e1e2c1cf924d14f23d441ed83831b9e2c3c90d4f51873e14ec60a8c210f42260c59d897d17c6150429f853d0f1e1e1c3c58f5107961f245564f5192ea314c033936304160aa455381f3073a08647a9864f1da61a2a610c53b0a8214fc4ba853d0f1e1e2c03180651ea207d40f2820d268a4a9453c4c158a761e844be8be318422ab47308c14a6cf1d2440553658692486c53c535780c209dc9a2c39507360ffc0b24c158f1e14f42a0853b0a7e25d43d0897d17c62aa460a8c21155a4d5c3c5867d08b215849b18aa70dba3bbc574839f26894d8e14186d30b221d0425e5361861225ba9abc20d192a29e2610c53b15521e844c18e4712fa30ac2a0853f12ea30840fa8207041608345338ea114f20bd49ab87dd26bf0e7c6e753578db61be49ab875a984330842aec78b0cfa11642ae935d8fba4d6e1e593598792019a610c53b0db61be461093578e2a2a9a9aac7db0fae0f2c5f54c218a761e2c3ad82f514ce1a746104c158a762aa43d0897b174a2abc60a8aa70e2e32a27a7c49f16193cde3c5806717d63d3a60ac53b155e14f455487a112f62e942a0853f0f1e1e2c60a897505060e541ce8eab02fa059403e8f36a6a714ec557853d154a150429f89750f1e1e2c7b48bd50fca0f6c3898f5b1f4d4d46407934b198e4d3e1e48ea0a69b07d45e5534b901e48b29a4c34317d20d229a3c71515514d161a48a789a2b0a8468a4297853a0a5a10dc313043646fa9a1c16500ce06bc1e4827707292e9e5d38aeaa5e7201440382dd0a26003a91ac39125e5015602a9234a4830154920524380aa490a924c0552491493e02a924ea47b015491e522d80aa48b2925c0552495002602a8008a07b015481e4beb80aa2faa83dc05520f53c0e02a8f02995701546554bf380aa2fca5b6c05516d940a602a90289ea301547a84cbd80aa32f27a5c0551e953d6e02a8f5a9e9301547a4401180aa0042007c055001d004e02a80129ec701547b14ea180aa3a82629c05518a53aae02a8eaa9e0b01547824e7780aa39da663c055198d309e02a8c26962f015458b4b5980aa2d625b2c05516c9012602a804896bb01545ae406780aa019a588c05516212bbe02a8aee962b015458a533f87364cfc1ca5341802a07941cd933f835e472a99ec52d0a5e2b9299dc6f30da94ce602a85f10bda019a99bc0e7030606148b7878f0ad14cd61858ad8827f212409f8854a667196c32e8968a6630ad41a450b380aa004c8594e8180aa18b43178e80a65f01547508710a65b015410991470cf61394924532b87d22b1a994c77f06ad4c9e1f48354a64b1e143c392a6a647151c088524d80aa4932990c18b07ad4c7e15b82b506954c760149190a63719047f790a4a633015457786d2a62f16642d185ad02214c5602a854900ce2c5c25785e2a62701541e583c9070a019c58b84b30bcd42d602a801321694c461098346a61f1434986c5430bd62e6c2f1930b82fe369a984c0ab02214c1e1fe839505ba202a785c1b71e154c162f685e8a6071b5c36882dd05094c0602a8011001e004c49352f58da24bd436a52ff8f0a1ff436852fd87ba387a97dc86110d54bd633092f385b60a1296dc0550be617d481e8f02a453015491487d6a59706241a252c380aa1c0c7568caaa54f015422b90910cee19ec50484e7056a019a94ac6770cfe125c32e8047042d49e62848437097949b600c84b7050d498619183211261369e0d68da6a4ab1b7453e51ff836e47fa928c1590735488e13d86d2a41711ac2cc4a418d4629028ffc1af0bc947c65e09190a3c3193c35a51d587720bcc20851bb913a33a28c1ca2d06a60d54472809703ba2c1a89dc5cb0b8606748f851378e7a200a89ac529062246ea893c10f00e943560d980bc9e2f0d8c78b5077821201d2834c1df14e941663e28fd99886324a7e5c62f1fa93f2605281469f5b14a42958a790c5229ea7bfc25f0d6d3d7e5758c4323213d1e22d890a9cdf0acc1ca4e6d950a399e3938a7c9cbb0c4453a4e4b89b212fa71fc5291c7346243e24e2d94ea0e9c9024e05836610026fac5eb0bc605fc0b14dc980c2180a6d3c0b302c52b5602a880715aa200a6c1ca4d25a229d26bfc055001e449a6bad20b14fd359e6a485eb0bc605fc26f86029a93140426a85249a5f06ec76d4cb7839232dc66d4d1b819e34ba687c1cb039a060402381369a07061c1ec4ce18a5239d43c1846308c2252470f4cd18c621d044014c9985c61d22635c30901fe033c0e48b2d1a2e047a58fcb1f1659316e02a80110026003c4b84b6f93ea297257cc2d504b52b560d98b5c9493110c2494a45a3f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2702a2ac96728a615242a5943b00ea1002a29c5e50bc606bc8ccd1991cf9514673e843100f1513e1ae8344a89b003c00d544b84462c223d3c7a70f21512631685e3288f15242a58078a88b05f46d3542b815a50aaa21c3110a522f5a9faca9f15922aac29493f4a87715242a58076a7cb018c03283d692cf4f944b3943f002250ec32e8673287150ee9f28967287e50ec0085441951a29ac74b8f8aa87f06dc0d78cc8a87b205c3de543ba87619849cd543b80f6259c29e8015278e50aca124967a7ca259c32e8673286a50e4008815f036e179c73e82830da61a543a5543986420b7ca1bc27d03e550d61fe83ff002131a68038d2d1605259e33293e508e6121c24184430ce61a7422a86990d2a31a473e939b002206dc9cd8011035e06cc2cd85e512ce100aa19c79f152150c63f487e70e3a4fea4b3c78f0a4e4e6c00881a903660f6c11981f304f21b3403391d910361f7481e839f030e481409993df176230aca168a9f12ce296aa16c309065a50b40678aff14c950b657f8a4aa7cf2a445439117149d4e6e17182db0da531a61ed942d286218140db939b002201c436882db03e61e3c183831d0bd204f40be81790fba31a49f387e9134230643cf8a6f14522a429f3ca7315fe2b2a634c1b707b618a41b3925d282e38b49f393df281a233463454318bce054c008807105b607cc3c785e2a85b50b4a17c1b7035e179aa16c015002201c40b182db0bd21e3c0f9542b82f6058a144c061051150a60ef8a92a84f2e948035425890615a2a11c30b18d14f969f2942180fe01f4200541f94de2af456482f50e2a1b747574137826e04e40c080f0a83b193c345541b951e29fc4fa8a58a8332a742948aa8a7cf4fd49f4879d12fa2ec4472941127ce3acaa0bcac9158a2afc53894158e2a504e3278e36a8232a7453f8bf114b1503e2a18e42a81b2a242948a86a817120c2398598a8130a249fb54078c5a179aa02d1f514f9500e5658c5d15454f9634a93e4a803088c69c53ff86be0d0a9fecacd0c222ab29fdcac70c222aa29fcc30305714fde11981f2a2cf459c55753f5a7ee2b0a02cd3f5158a2b345648aad157e01643ce53f5a7d24fd49fb879d12fa25ec5d88ba51882459a9fbcabd16262a7a9faca9d18ba2b0a9f9c1f30d3a08ca9f2d3e527dd4fc63088aaaa7df01fc03e8406a7db20643eb53eb86860d241ae80eca7cf31745898abca7cb18b49f3869927c94fa654b8aa916262a9a9f3d3e709564d729f3c5e7070a1f729f2c6730cba18b4190807f10361a7411981f30722179c2f2850d23b14f8e1848afea7c30c245eb53df918225f43ce8a5b25722aaa9eec3cb00cd4f6e05d9090a5ff05640c3839aa307018c009800f02fe1e844be8be32306225c9218926a3071004009800f03161e844be8be3176205fc030816900c600bc48188d70f12490c1cd83db050e4f6c9ce879712ea4bfc2f889731af21e844be8bb11ac614a44bd8c5f15f62f8c3e487c5192a0ee4268884919d2218c8c18003083a229e45380d2a5ff12f473092fea7b701843c4818b02fe0e6c143806324860f6c4bd8ba512fa2f8c00987850f8a1f9c3f486db0e26181436884bd0fc2018c3c381590bca101c92153d995ca0d4a2cac1590f2a1e242a185e50c5616542c4800f21664f642038396a7b3003c01c839f249a060c0c38fd50ad204cc1848973222e48729ebc4e70da14f5603384b31e914f4e18d86d30dea3c14928d24d24a14f460d680b3022d4f3e191839ca4df152493753cd87de0fc457053cb8dba1c5432786890d6e25444a253c984421cac345539d80224e728efc3cd23bd286618d8a18a78f14f48c28e7d0bd14f163978348a23344642b653c38bde14f481487d70df22fac0be8187230a17a473e856c8eef1ddc3b882d1054a1a5c17f53c19af215442958aa4a77f01ec03e8748a77b1a5c99653bb863236829dcc791063a0c7c01f53b78f1a0d1a9dacb5f10e14ece05d85a924b14ec607385849f3b05047ce536f901e4dba9d7c3ad25d6443e887837aa75b33a49d5c87b028d466e39f919aa7530eb4777520b8b4a482a9d3c56b141203aa236c01308da3d8a9d2c4bb0da14e8e1db8412a73f4e6c9cf53a18932170a9cfc1b70a260b8c9cec00f002625729cdc513036e0b8c0085399911e07fa3bcc7790ee20ac417f539789764c0a9cac2f51d5d4e4e009800f002225d29c8c3a5113d4e3e41e8044a71b206c403538b98264d8a9c4c3a70b1e42129c3c25b04b20ab418053858e82202a9c1c20d068d3d8e7b185450b454e06098937f82f2072a9bec2fb0ee930f661e86468e5f0c7c18e895c8e5b1cbc396537b8a52361a5ffc0e3068916863088bc10f921e844bd8985174a20ec5ff8c408b37166c2d053799d0648dc0c384e500cd4dd69ba85e4a6ef14f466493758bc605642598066a6d30fa43419368a6e7230c42e86511c3d4dc63ca85a71c753c061e48f00a6df331c384936aa6db16c4967536b8fb21f5c2fb903ca6d337bc3f3536585520a226dfc2070cf534e63938dbf1a714d8e17a9066a6af1f6c3eb87098e1240f29a9cd551f9a4a8a900d20114cd4d16106867c961f012424740bb8a7602ec5568b0f1c8a2a229a0c311223d4cd613f80109ea32d0c67640bb8a762c3c54485410a7e25d47a8820d14f207d41058ea10a4e4cd405d87dca66b) (ReplayFast.packedGroup 6 0x52f4a6392db06ce527c2ea859128c1531e58b931304f60ae2a4fc3ff07fa0f6c3018159030a17ac92e84b9286a003c859939312e614a4a4f54c3957a29bc5618a8103d31b740f454a787fa0c0c1ff84e307b6110ca6185270a96175c08b94a706ce531c09b8b17293e0f2415c827712d1529e3c784e308864934a56839b00ce09dca538968a9870ff418183ff09c60f6c22194c3298e2c5c1e482b920520e343f98790a98f0d9c30194c7030a4972a5cc6292971531ea0b93f50f3a527c4be878128322f8c41894c595fe29aaa61c4e3063652b43c886030fe60022a60c5d10da2144c3a540af815e100a69ecd45151102be0578665070a52f434c8d3ca97f30749b14e2d9c5a2a0aa5ec5d110021b42a4eca911c022a02a32c897294934f61c280af28a6115c69e54538a92514a69ed4b9015e1994339838509c6120c243869d0d2a4b6c9cd83db08860d9c2008e05035204e469e88dd28ca2a1c5328a9d21e229daa32cd3d11ba506ca32879f1522527453752db87b64b6ca5e878f0baa52b436886d70c06019c3fb82a9172152f63c88f31060e0c7c4b48aff12514b6e3c487f3295a4b6c30154bb8f223cc418f8074a8a7005c25d9452a973120c239940ea96b2a8c5428cb714bd02be22580aea8cb25f44bd8bb115f635e490040af88ae02ba6ddd4b528ca1f12057cdbb070a19cc33284831f86121c34e8695015e100aa16c81900114f7e2e78603295a1ffe3c4831d063e3d0a057c1b70b9e0f6c22186290ff21ffc3c894b90bea40a40049179073e50b405a80af06ce481409893dea85b0f6c08b8367240a04dc9efd3df185650b4a5854b98c524fd4a52879d12fa2ec45f194b9296a2a846bc8aaca97318b418e831f290301dca4054b79536401c55154b59c0252ce53f883114f952c654f8a91157a2aac54085291af2193c185910aa95f2a849488aaca95b06240c583489b77115c6dd54ab951203fc52754a985c6200a6ddc6730cca0e14241848708e61a7434a8dbb08055296543940d18b952768788a80a88707cc03b5199950e2a8c0268a769b77138c7e18443281e510c58b85f5293a02fc8cc94a7153e2af45378ac30ab636eca25549d88865294293949d294f149c3ce8c5d13062a6c54e8a651676512aa52d36107b6072c200807f05b60b5473e82b90bd60e7c81e813d1b4e4814099830927ce528e1bd94a1919a4f7aa4fcc5d153a29949c58a50a8873f0ca215199a6c250ac8cc85eaa887503ca21549d95222af45378ac306222f5aa21c4e307b6110c30193f5031205fc0c594170f3a25f44bd8bb117c62bec3e4944306921e3c18e831f28a217aaa21d2011af2510c1d68a86a937144c009549995262ab46588acca92f0e84a48504f95262b248278a709a7b230c60c879f152234f453754958f922afaa48ca93158a3e2c538545392ce17aa9b0c07d035e39f42f551b7a07a39524c5c3111ac1259e0bf81af02c50e161ed896726c2262c3328673273646dc228853d287e1164a298385290601e4a4686930e961b4c13d838d00ce31f4a47c5950c790e16a29939b165e4ddc664807904f60e1436982b90ece1d2aa29c53d28a620043ff86d3071a1e42a29c53d26ee332413d838f0da61ff463e51b7a6c219949cd898b12ce0f6ca479453036e520c34c844b236d523e332898b26c2523c40087ff29221b4c2ed838d18f9523e4c583ff26c219949cd867312ce0f6c221926f165e523c4b98079007600fc2598b9b1f861a744ba90b3125214a457f8cb5060e0c2405f8fd5292749341a454918da21b543c583910bd1523e2f185e70f160e4436b548d801e46da4c5c45726c219949cd89670886514c4c58699036e003c009860507b65204a435453a6c219949cd8967088649bc24184730d32522c791803b0b36514a791c54b1e46003aa45c1af00ea152c2f2545392e625a49488974a6c3259ca29866507b64d84228853d278e52140b0838f0f221ffc8db86930d36522a8dbc95d0c0a46da9b0c69926c1522e4ae893f003624a4a44d44b28db34b4803513da8960bd438a86dd22794d864b3867328a651b49b0548792d230044ae51b7a36e1fa2a42cb2f28bb51442f153618ce64d84a2e8406a8db01fc16d82d5287639f480d85e900ee0e140ac844f28d9520e007850b2037152c80d5361a8ba110c1fe93610c5a52063148e810026003ca3fd39328fb4a444b9536187fa51742218b2f28a251242f185e7002642cc293878f070a25cc49f879d12fa32d405f834926c23f529d4ca91157a2b2456193a91501371e18f8dc68d5b1ab41bc547b957e2c0c5385479a8f2510c53c547986120134546940d14c62f5c547544394fe29d453e8a7728862982a3bc30b275d51d65668ac1159633345635253a4a6298a514ca91159628a4537547395222af45618a8106161b749d754718e3a2a3aa29d453080551be5488a8106160deaa36c2b900cd51ae06e80bca8d3391454a546790ee26d2a32ca8d0dba2a3aa2acac10dba2b1aa29d45d0cca259ca2a84510a7a4f1ca2987ff0f2202e403b8400a8ab1a64a2a87ff0cca51743168e7d12ce110ca3087910bd202e4200844b00ed518ea068a891ade293aa30c5270a92152ca2fc97318ba25a2a2ec07d1cfa50ba6d4c30b1b51516e5518a9515822abc5428acb061651663278d60a8af077c54a4b97972e)) (q (ReplayFast.packedGroup 6 0x432e0268a6107c63e8a13ac3e91f45045e08b82750fae1a5440c42758d2a09d25d0c1df17421e7a7fdc79d13062cec9298ffb21953ece5488abd14de1c9c7d98b02a1972a348658a6a9a7b53943938d3c857f179c15f8162a88b2a9c6bc8a9aa7ef2f9c55f42bf8a96178a13ad44504ea045c15f4b87970e2b2a8f8c6dd0eb52e1e54a8e4515990afe34e941f29fe505c5c382bf0d3a47c42a18473090619cca0587890bca4fdca7454ff95220fcca4454ef817e047aa0fcac715962b04a0a8a72857f115c22182bea3e318148f894d31852507c56154a3951e013453f54a1951a013453e5471816600ea92ad25514fd507ea0f8a91074e2b228f8ca9515962b34a2a91f0a88b1a54a224ba19742494a5e6c5431799500e82e9402a88b09d403e8e7d022e511429e9062a7e34fc4565544580fa39f4221944520c5417682e8aa2a88b51d42a193f50f3a25eca228ba527f6539438b8d3ca88754143f25411a82e149c2a193f50f3a500c9f4897b29a62e946a242bf857e4fd2902c7770da534f65758d3c84eb1a5413a4b8783be272e6728a74890f12e44e5427588ae1a7408b8443209e545c15f854304ea12e45c34275822e115422184570d3a413ca8b82bf240a150ca0886730cca5284302827528ae077ca3894ee84eb510c1a1834906d6038c06c80672a5209d424354a188aa48142a18473090619cc33285e52816166c3c480b300764cd424349bf897226faa4cc17d1cd551163d2897b174a52646499468a8871e2418e831f297601dca945411873e1a748278ce328214fde2a185e5288a166a902c54300fa53fc31585e4890f1b4c51e94430e950afe3ce897d1762459c3d2897b174a50c41f18a930b422a2208bc66500b20afc3eb87dd1aa2045c9fb952f27ce05f473587910f2e1fc42f184d7207a120c24384570d3a48129f3c5e50bd218b473e5205873e481472e813d02fa50ac9e881cb27cd4fde08b82bf0fba0e7c3eb8d510cca2bb49fb862f0c521fc43fa879129e61b44369830709ae097c1548093207a019c03b8187030602d4a50437d86fa0de40cd8148a943120c24384570d3a04cc902951107ba52841bc53f7822e2bb415f87dd073e1f5c6a886650bca178c0be84d71b4e019c81e94fd0552535c98c81a50fde1e44183813d0906121c22b869d28163b8490293e782664f9c1ee94a293873e2c5374117857e35443ee853d0a86152c9fb89c3022d54d65538d6f14ad045e1cf84430906121c34e8455207a045ca08ca9114de3e2c56141178a4e1e7c4be897b130e2ec457d8839022e481472e83672a4a04dca0891d1222e295c5eb8a4aaa27202ca7b85e693871e1c1cf86730cca01644dd869d13861b442ed880a9387152ca8c80112602270c85a53f7857e152c3c38d5100b218bca978075101601ec3c786730cca4fda8e8ca511fbe299215fc6730cca0164a89807b0c5e0afca9791d10f0e1e3c2a5880b00ea4fde34e84552a6a4fdaa9bc37d06f60b1c13855358d9a09e42f3815300cd54ce7008a88a3a30164a89862f057e54bc03d86730cca47442f284d702ba53ac03a86cd2a661e249f95533aa2618bc02c82bf271954c653c8d7914ed54be317807b00fa39f42f1878726cd0afe317807d00b20afc3c391d10bca135c73e873729d554b600781572a5753f4033551388ae544aa94d0b32a4f4c047228c5a972b2e544de55259512548e1ee9200aa3b0e9c4e1551380b25474a895521a166004462e8972aa3b152c3c787870ce61994221951d0c5a1a54a4080111e9a547e40d8804aa3b1e1c40382bf1035546ea0e8abeaa331e3c7a6943aaa27110ca8986950d3a413ca329517952229bc8a68ac2a8cb1e744be8be328c954567228a86a90318b4a4055138c521e5ca055511a7ce29d2a87c31111c95436115950b82062882a84c529062238ba055c0ab0075541e36882dd0dad541638e8f39151d4bce40d92f2aa072b1456694db175554060e591fca9ff01ec3a594eaa9fb1d0c13a86d2a9f7535ca7cc15d00e953de2868e7ca9eb167c0558f42a9e7198499a86d2a9e3198413c86d6a9d7054c0ae94eb00cd53be0ef8a9118522a52a76c5e329c617a2a75d03900e9347e0e483a71a3d53a6a158348a9cf0f7457f4e5d86123972a72caa729b23102a71c1b1285553862bb868ca9bf1fa43f2872729b15376118828b05c9536e1f18a92a9b30f8c54654d7801e058a827ca9307ba413aa6ace9717cd534e38e87271575016602c86650ce63f0a02cc44b00b1526e16d82d5057110d621a84310a921b5c9cd8ad7072217ac0db949aa9a309ec36b405988ae0162a66c40726c306dc9b054c786460c847a15493811e166aa07caad15064ae452e4f1b8c5a1d0478d52db8e6e1b4a1c2c629281d02be18d949280b30e1424180af0cca19cc239869d0d2a4b6c02c54c3a73609ec36986d709721d2aa4fd4c315910166221949f298e149c2a1854b0baa01649cd85910da201e43a5405987b6532c02c54c7a98e4e6ca6094cd09721b5ca67c3910bd553369cd874b0da60e3463e87990b3606cc6bf54c7a98e532e58b83c92993206481454c7a98e505aa44cacb157a29bca448ac2a98f530c3cf897d17c6529e64a94b2a93f138c18d94ad285a180aa30cb17079240a296dc3850d2a1a7424386730cca120c05784e3088652e4a5383fd0606) (ReplayFast.packedGroup 6 0x1ec4a3f869d0896120c33986650a86502cab98789045e517aa90c4570b9e024c2718059088655fc033815903163d1492183970f1e0c8419185eb28a212ec25c828109063d0ca90547fa8fe057cab78074a8ff42cc008947eaaff024c22b84e31b9155d6566947b1a5a55d2abec22314c955ee64a8a7caab702bc18d82a72ab555e639b8ad6aaef193c3464767a9a209ec2ec84b92ade45443b38398aaeb33ec55f5573807e00ec2cd55718bd655bc8a8832328a1357e3088d5eaacf29cc5608a952a27512c59e8d3e8b9f1a642e754af9022559aa40ca73152a4f7e3ce93df12f52d361e48b4ca7ef4fd4a5795130f3a25f45d88be3106251122e7c44b0b9d37865e0953a8b9f024c02c811709c6174c92185cf0c0a110c22b93f70d2a0c8c1908de100ea5202ab7c32104ee0e72ab6c5b524b147ae3ee87d70bd2418c3d3838923d555ae18d8790aad3193c8c455678f2618b431788050e7e004aa6ccabf14ae3a5ca6c8d52aacb47aca7455619a0a294272bce570f394d663ee844d26b1557e53e8a9b1a36295aaadd24d0729544e54e92911551024e2258092a91f152483184872a0e004a9fbc6650f21446e3c988111d113cb655388cb14ad3c1e7a18f2c81271a640494edf87261b5a6edc78d0bbe376a764c3211d9116562ca955a8ecf0c8c1c380771e0d0c0e30295550bbe557c1cb40938d2a3b7c04993f70cca121c33983030c0a045c02c844308ae1d9caaa85df072e4e543c49560812719941818edf27ee045c02c95130126556c26b85df272a556c2ef860522360e74a47827b036a01d403381870179446e191838712d2257488d86d2a91f556c2ef848718fa0e7413d8281291e019aaadc5e92aa70e2c36b4093a7ee199424381170e6e18bc51e86d329e611fc03b809318fa1fc490255138ce619941818edf27ee045c02c844308ae115424387672aaa16562ef8595272b0c84aa94595890e1814ab08789073a09ec14080670b2a061c796863d036a02f23b3c62f147a52041908766947b18bc1918161241a520a3b3cf5b1e9a0042181c69d022e3b7c9fb937504f619943698673147a0ae43b382d7060528f676f811727ee178c25c85e502be4dd413d86650da628f4339955b165e0e7c5a7945f12d22f9c4b84e57a9a6395a932d4d30fc93b7e34a811727ee4994a8980591dbe4fb434e9394aac7178c2f284d702b2019aaaed4d3195150de8fa8acca72b1994190867308aa50dc3028f3b0bd205640338277072a0e7c9ca94d31852527aa1bc3210bc6179473e815900fe019c119945e9dbf045c9fb866524ca0c843c8867300b2110c9f3879702be55742f1862d0fe250dc00887d71dbe08b41cf845727ea2f9ca0b555da7ce056433283210ce6135c73e806700fe09dc9f952658d2a045c9fb94851e76406c4b4893f0c0a557400d926512b955863c8955f86463782aaed3f7022e521422193e70c5e058422b9480aab74fdc08b93752ab30f243ee4de192d2006c6f0895ca24b2b8429a912497f335cc38b8bf8a8bf09dc0f953f78d324fdaa08cac727c229ca5b0c6dd16c23bbaa03cf4d0e913e5e7cb897ca07740ec42a4ca7994e27124d7c0ff135d4fa69f48aaca8070edc77753f78a7a045c22a935d0cca045c02c869d0d2a152c293844328be110ca0393f70b2250429fbc4430a86500c3c784990bc255641cb839d1eb60e7c12f93f529a61e744be93f712a2193c35f54078f1e1e1caad85db0bba16441cb94070739556e3c3938ca4c72aec9318a6aaab31e3ca7b85e12aa70a0c1ce555188b202baa89c11700b2544c271924d0d321a5460581612aa54fde9fb8abcaa271a64aa85407871609f4a8994072ab14e565668ac714e62b04a2a8715272950dea1b8010aab318bc00855518d2a045c02c95512036554aaabc59100f2555636895070e9554864b9897500ea14a4a9055538ce60c6c34e8455249a02bc1ca8c0b0e8a09ec13b8969125224fca0a801aaaa30c6c26b924d0ce60e5460580af02c21d1413d827728a13cce03f8f32aa9f14f4a768568a8fb51f4566554d9b12486aaa5cd8d15d555265f19510aa8f352c53055458a7a53b49e38e7d00fa50aaa8ecd3f14c152e67c58a6aa94b541c2438dbca8fb2a54563914d14e550b6a8e8928a7f3174440594f70e861b349fc53df95f634fa08bc699022d466654e914d14c945b61a4834306c203b208bc11727be1a7434a916d233250b451451998bde110ca169457294646640ef8a630e3a31743be8e36a2db045c9ef85ef0d3a19cc22194b928fa2a445378a9f155634fc8b688c0a8fb2c5c2f794a50f3a25ec57d947d1cba549494894e714c951f61e6947d017e25f44bd8bb115f6156caa1cd3f14c951f6a3e8348aa8320e487853df8d2a4f7aa9fc897132654f64618d3eaa5f2f8ca9d53dfaa5e4f7c5658ac30e3a2b24a32ca911987330c44b53dfaa5e045c339844308ae1a74a3293df0f3e25f45f1953b28514f7e2a1848309c64f7ca058789295a180aa32d465295d54be08b84572a5d54ee3e49539874e0edc53a552f89c619cc2218603297254bc5648a9f155635e43678993293a52b418e831f12d154bea52879d295e25f45d88be31c0254c4a56947d863a0c7ca3e8974aa532f04a88c7c90f8a3a5c36e9253912e2a3a865d291155d09d6a51879f130e20e4865827514c5))) (q (q (ReplayFast.packedGroup 6 0x289c531871d1c6e088c1fc83fb0fca19441ab868f0af213ec47a54898a7a03a4ad9548782ae1792a30c85522e7194c8b9515584ca33a2337c66f00b1244e72e8abd14de2a44581822307e6244a731c3030ce2455437d907b0dfa51840ac831b249a52b41cd94830d8e1814731546186061a5436d869d290e1b6c3cf897d17c651843e283e92b0d521e5618acb15922a0438e8acb226e2f245744e63a03617a43c7854907360e5c1418e62a9074dd42f3878f0d8e0e6aa3ac7e90fca1c749955461959a2ba4542541fa7fa49928aac69506061a748aa91372911455636d941f22aa1e729f1d4d30fcd20be417879ea2ab25f44c18be316761f14a3d513787d22b2a859d33919913dde1ff83fd001e3dda84ed483165d3dde1ed83fd07fe3dda812d59528913dde85990b527c63f52790c62d226d1d9e32c82b329861d9c67a47658cb21a5c3b28eeb93221b4a72bd4610fad0c0e34a830329964fb2512c211162e4fb22f0c22316060c2459e91be8bb70c841ce82e502be00422d0c3231449165696c8215162d0c0e02c86950b4219642f085db0b2a395c4ae854b1e4226fc181939b036e4e7272bc5491cad176e2ed89bf06064e6c0db95a48bc319641908591050634e425984b90da6082c033874b02b24e6c9ca45db8bb615242a589688bb7395c79089688b2b168432c869500b2165418d867d0426085410690250bc2395c2ed8605137e555425985d10bbe49349228f0b1816520c731c3db290d17862a4854b2aae006c3ce84b30bc21c744bd924d174a398c60545db8cb2395c7908c7d1eee4dd4aab807900ea01dc99c84b32306180a2cac5a10cb21a5477589bf2aaa12ec18183db273606dc008948c860726fcaaa84bb0bbe176c2e884b3272a16541814eeb9dd61e727bbc6591cae3c84aab8971096612e419082831eee07ca775c5a10cb21a5402c897b174a42748aa8e571e423bac4b89557158a0a0c10584b30e3a4dd403387e707b63d128aac5490a96555c25c85e122aa0a0c9ca94658da6463e9cd874aa2ab15242a595570bc21e3c0fa893100361c743f383db254a0e5a775c0590d2a168484e897d17c6196472b8f212aae3bac25984b905063dde10586d326ea019c3a5939b1e893c8619181612b2e2cbc2f594c3273612cc25c80672b46003a775c059231e395e25d84410da21444aaa4d398b220a0c0f984b90da60b843a545a18d2a1684a3a482f95822b1c934897c8b431a542dd94d322aa1684326882f0c0a49944d0899f1346334c4a88e471cae27645078ac315922af499994651a721b7404a86b50d6e1d6427684c7084a12940ec8f76905f1e2c18d94d3105e3baa5b4cc910fcd20be18d94d30d3a1e2c3cf897b174a1f9c1ed95972b1116868aa869529a60db402c85bb0cfa084c2d0860524ca26844cf89a319a630644a88e470f3a29bc5618ac9157a519410e86dd0c9e2fe435a86b70eb22da427684c7084a20ba2d0d15500b219f4106821506361a542d08ac315922af436e8f210f0e152cac54f21959256c44b495ab2b6225a418d958f0bb21f14220899308b6334ca3245a1a9a63c842d055b3a67215b2ad8c31b02c2563c59745a1841a084ca6985a10a92152cad845a18426083418d9597042a534c2d085e50bc6056403384af2b6324a4a09893e8b430c6cacb958f0bb21e7418d897d12f62f8c5d292652b624ff49fd87c50dba168455355b1a82e1f241cf8395050e01dcad7c46908813bae5618ac9157a4cccacb83db1dd61f9a72bc6051cad455634e9154ab5b1524ad5c5e50bc605642578066ab532afc6f18ac4a93f534c73451558d2a534ca4f91550c9a1e2c3c6958902c2565c1ce83970c0a097c1cf9265134230643cf8ac315922d8455e5589ab124ccaacbc161165e45441cb85eb2672062c26c8602ab13197432d864d1c6e24a28aac695293e01648aa815f0cfa2644ac083210739527eac4949ea2ab569c02c86952b2e085c190899122a9565e4c885ff055a0acc105949f2b120e543c7832304621e7c172898316762b9c009959721692b9e5738078ab4f016433e558987b65622ac0c9912b02085aad1c1b32b45569600790b2ab47062405e55a18f1e0e728e2c73b238939be73782169baf12e439c86d0877b0ef46eb559f877a1f22acec31b0a7a00540b08b2f01c2563c2f68215015d566e8a89338ab330acc99c5597960624faacac4b500f1564e25a80129b9301946e4559199ca2a12ac4c79f12f630645d29588ab1f17ac26c924d2b1b302c1cd82db050d562e99987910cfa15241068968ab131f9c733900723ea2afaac3ca7115924f8c541558585660f62ac1c93112d24f8c494558185660e62ab8c65b0cba00eaa90cc95150951964858abca8171524009815f0bd54fe61db8a80822f05fc2f5405980b2112c08b467387ba31aa332c3e322b1173e5468cfb152908be5338aa704465072049d4651595016634c940b0d2a19cc332809300b2548458b83c90d3a08bc78094d10f124fe2117c0590126548458b8b230b9e55c42ec822e96471e3c2eb9150845f502c22595210d2a115c2e780590bd6058411787890642202c03c847f80ee1d22117c47f08e6024c58b83c90cca173c271805916460e5428a8273045d502e34c940aaaff2b04542905d282151fe926831b22d9502e34a809329965482117c44b0886) (ReplayFast.packedGroup 6 0x25443e38e970d6a1c548c88a8e9a832a4c5508d4115595a461f88ae4a4171e5c905568fa842202a15fc06309ce0afab46caa1155a33745414e77901e39dab45c3ff00ea57462a595d0ad131c1c62981592165375e32c8dd6ad0f2a4c55f8a71155a5a0632789f8acff25ec57d897d2d0259fcb41568589b217aab41ca872afa3d9ab40d13514d61dfc57f567f8a5225bab3ecfd5075a4c02b3dc7370de24e92a74c78b0cce53a42f256799992479c0d7942aa74b19649cd86d3012219f2385cb170e1648ba51ece810e7e0ff49d28a3d2ceb0c8cacd4117897259d408b8aecac2312e4b0856478622338299dc6f32c8d4a7e16d933b0ba24a7ab3bc80f0e6e1bccb238802aceb3c146eb56738f2e3aea89aca9b154e1e7489a8a8c93f325ec57d8983167625f4111831113f159c69a58b170e160f246ab559b8ba6566ab37cb2f1b9256c2b36c68d069a3682b35caad1a662972b2fd65f154d59a62949600accf01f403f873d08022022b32c017003210fc72a54d7a9ae004c6ad5663ab2612fab30c31106f54496615830b0742312c472801d2249596631481b32cb135062948d40acbf34cc52b565d95262a0cb2dc3a106164462b2cc7972919460e0089182acaf0ff47ad8076acab25f45f1919112fa2f8cb29cae914e9594629e964d8bca50ac2b65647ac8e5932a47c65f0976523ab27cb791b05593658b8d50ac9725f45f19649aa76413ab23c0610e6e1e1498c82a91aad59060099640a9130184a445425a84a019ab20c00f2c8159163c4834493cf15244f35643955a225c5445641abb625c2b1fc8492c7b28b470f563b87fe50d4009800f12e558e630296379b3a4872b1ac10b007558ce1cf87c918b548d63fc92350bd54206390875121022b82b18d4ed23cd35366a69006ac5f1e047e2562d95de17d4b15cb150fb5589e2b496272bcd58a61f38e1eac4f417c9e356259a92149428386d0ac4709ec2d0562182c201e2b0fc53d2c3b16cc2b3561b8be61f5ab0cc4b326b5585e5d29474ac2b2bbc3ee4f1582b23c54928561387b63b12b08c9a926ed4c7e98f9338ac1f0a0c0f94ebd8f123af43ff560d949e225c52e560b8a5e034ab04c5b324b14eee80693bb160d56e637a95d8920f33a45858851120e0704adc56078f922b32a2fc32128bd5816190839aac070b6c1cb560186163682affc4990bcd3dfe5af8f7eabfb02fc6b155fb84e60e52afcc8c106a539de2f78cc7253e1f5c6138e7702fa4f1c8f355f79e0a1cec7b255f5802a03b2af9c89d229157c680d8972abdf072406955ed874210429d2cf5b0a7a4e944b486f71e0a12ec99c9168abd73ce453a55e9a14e29da4dbc9b70c894ebe1ed86db275d34862ad855101a23482af3c53d0acd57961e1820f06360d0aaf1c079097d4e5e00c865f272d578629385e4abbf080c13c82b8abbb197c25d89a8abb7225c49355d989661642acbc4b30312019a86ac3232b2e435400755d7a4a212cc36b55d5a596019a928c31b24a2019aae5c9072b95574e13d8b16a74b3d6c4b4865f27493d6e33083211eb55746191959697430fac5d055cf8e62118c34455cd8a3e1902ae5cae10a3e070432355c9918234fa9bbd33926ed56be32f84bb2b5d509699c853d291203a4a1255c79b3a293aae2c6f50966148c22985ed09d1570e0438089082d570600790b4a7bb56ec78093dcab7f40f43ee55bda49a0c6caddc397072a0564ad555b98a3e192a4f3c65f13cd56de04580870c9556d630a861715c24a6458555b38112021486c55ab84f6019aacac97d17c64a62aa0c037006a1a32a64cb1726e9520625984e8a4ef0bc493b4d1389a21f125d0d2991a2523d60e3864a8ae713ec2b9842708c90c0e8f385b320bd09d68a486be804f09d456588f50cde009c32c86f9060619f454a81f50eca3d445424a2597422fac1e794c88b9f03848f340278d3a09d42e78ac715821c545658a7305ea2894a4086db004d52062e788f51743532481e85f327d9289613a85cf158e29cc17a8acb15821c543d089831c8e1d6c36d830328ad173e13a8acb11ea1c0c18185ce8ecb5654ad545cf8d2e520213ac8f50cde1d945d085cf0cb21be433e827515861c745128a6f15222b0ca648aeb07c656544d39541150109d633788f50b9e1be432c867d0eca289433788f50b9e1be432c867d0eca2e8413a55ab842a2c5c67a4275a9920e7caca8274ab472884344559585661be432c820d207a12cc981553d962e1f72a7fcaeb150d3fee5758a748b9f1d945d085cf0d3a53fa2e7c7651742173a7d9caeb151d173e3ce897b174a4f8c1f185ce9cc735ec5354ba191ea0c0c5f583cb0eca5322489c95513451d9647a866f0e060c0c3b289130cb219f410a820d162e4c0c67a84b32079244e48988f50e060c0c34b8fb2970f54f44d0491391ea1c0c18186971ff51d9647a870306061a5c33789130e06196433e87650fae40a41598b1692272e8448948f591ea398c5c3558f8bd605fc83d48f58d3a23d434a8e632a2e2b22ac5c5b315a52e9e562871d29b61f9a47ace630d2a1a7447a8ba70f395416071834a974f25ec5d28ba72a0a1f8c188871d15fe29b2ac4c6510d1123d65478a630e3a38dc3cf877f130625ec59d8ba515f623d2569c53d15a5532e93a84fb12ca334c485541394c6504c546548d8b4611dc2ce48f593ee)) (q (ReplayFast.packedGroup 6 0xa2e05c85430a7a1e3c3c3878b06de009c34a95af0cde4764405828b13d23b848558beb0ce21c343e989670692179c6cf80e31a9214243ff50ab8a921e2c33e820d291650ec2004ee18f1647644f4878710161e3c10994210cfa1c343e989671b3d27a658b87d10607085433e428b804e02e43c3880b07b6476429e869506de56bc2a1866f0f3a25f44c1897b130e30ac72388390d3a0a2c18186db13d242ac2458a35281127a65478a8d0e2a53ea181c7dd073e3b848558fa309150a2e2a585490f162c5c3e8867d03ea082ca23943b00ea59fa05cc36f004e1a54ad780b90e264efc34e828b16da17942f187ef093227a418187dd0db6504c3d2897d12f6254457d91e120490c0e09e949928260f7418149e98d2a56bc05c93bf004e0a2c1b7869d0cde5ac4389948d13d1563ea7d848b1af642aea0c8abb215629faa7dca8f1af6298aa46c5e30a1a17949df948c85171a5434e802706de56bc33780b9277e5ac43898b170be617d4387828b13d208541e6867d0f1a563a4f4d4130f3e39744be898312f630ac59d8afb172a08bc81294fb13d2193c57d96011ac214cc1ee96a2ab1f196c1a481f1285617aaa8ecced14f953ee32796a6a8132aec8788a7c891729ac3278a6514ce59a4530428ba77e5aba0f8c50d097d02e61b780270d2a56bc33781f109162db42f285e30d3a02e4a0487850f121fcc4b387d302fa0f3481e867d060a4c54255820d04620a2c17294fa92cf1f745f5867112cd53a68f3948917d653765fd87dca813178c24c85e5027a202c1ed91ff060652643ee86db0f4a25f44bd895115f6504c8128f3d270334fc53650259a7e29aa181c79129d20e7c3d2897d130e233441c96611dc102e62f185e516da19bc181879f12fa25ec4c388cd107202e43c287890fe6339c031806102fa054c0ab83050fba19c49c084bf00fe5024812538180325374ac94ce797d61f7433e82b307a102e62f2813d0bc6202c1ed91ff28424e043c880b91cd60c940318ce6a703193433187dd073e3b84b56837b06163e8c5304ee1951e3e8c531496782f60d22333c1c914ad122e1b780270cde2c5c387869d09160f3410a867d0f0a1e3432d865d0cce202c1a4836b2b1e036403a448b8d2a0dbcad7866f03e21a7458b870f0bde17d42f9879f2826122c3c2867d03ea5472245c3670cde009c40594210a4a122c4b385eb097e395600c865b1ca9122e013880b002e509425f846f0bd61ffc77081af2702072c245813483e3009c3cb8ebb2cb207c42f285e3284252320f8c0272cb21e5c75d85f30bea50840f856b18bde594223fc54b0a92511c23f548d8f2e5232b57d30f03e144960069124ad5b5064b008a7ea91b52346d380b300c64c5c23484bead572a246998a4ead472a5cb5196a993f628ac70f8a96ad4f29dcb52cd6114f1356e5108de283e31e5ca468d5b0b5a07c408856a388c6378ab2cc7972cb23aeab50ccf50bca5a7e159969d82fa019aad7c36f0d2a56bc32c86f90cde19f40fa87650f3e260c41a91352a3b25ec57d897d185633b4a8e5135951e298c17a9134acff3f546769300ab5f0dbc33786f90cb20ebc33e8b17272e07d4109820719ea1e741e8897d02fa30ac2f2854b124e33b449843038606579a5bdc41108260af40c88b7aab1f526c20055658a961e3c28694470bce0834ab254f98a2214342208078a9e317aca7894f89e3f1d0478f554997c636ea987c511261d54a62349316a84b02cc0f885eb09b217921b7c6950d3a0dbc3ce897d2a92505a587c79727191ffe2dc8b0e86df1a74827869d06de009c3a187410cb219bc3ff87870f121e744be8be32a4e398433e8091160a1b5c259952f041a085403a806702ba03742f280bd031604241b596448fff1ffc34e836f004e1d0c3a086590cde1e744be8be32a4e398433e8091160a4e942a58075041a54ea9d2c7912976079c03a821702ba37242f250b9a4de372485c47ff8d3a0dbc01387430e821964389866f0ffe4e9455689dd1426290c5498c5b14e2063c18882230f4a260c4bd8b3b15f6317c6a583571ece1df408193f787de12229d2c0270cde19641b787430f3a25f45f18e610cfa024436b84b32a760854a125135a34a298a3ffc53d0f2e56bc2d2948d226615ac50487ff1afe043405a80eaa17312ec937958f272d0ebe1088fdc86df1a541b783af0d3a505a1d7c66f075e0dbc34a869d14e2088c54983111486284c4ee8aa10f3a5a7457f897b155a0fc41f78afb18be14a41ab81031b42122632886531a16288485c857a875f1964a4084892ca10dbe34a95290d3a4e94a09969d0f3a25f44bd8be315f61f2487b93f70f8a59fc1d7802509a20dbc4f48831146e281c5358aa7226a45cc424567f92f62bec9009413062259faa09d413151e1c5454646678f1a199c1a153a58cde009c34a93a4aa5b53cca968076a74b1e744be8be31036202473093a4ad3b009cb40c81b1c6154a601386950cde206c40488032cf21e14a4095289e7b193c79e49e995522aecb408a6c891314f4a4090911992122423b89e8a90317c499c907b1fba0a9c36949e982a641ec4f4948129d526a625c89a8ad371e746a0897aad33118c23092fcad2f0e8485b569588c611845a052fd86224bf21ebcb1105520f5aa87d4192a1d4f5e25993d69ab752341c28da708d2356ab49c97d17c6) (q (ReplayFast.packedGroup 6 0x417484b8ac09e37266c78d96c70cb21bc43be86770886232278dd53b2d8e26343278ba529ca2b02735ca532d76297a4cdca97154629dc3e6ca5107c643b47e68c408bab1e4c3e685d5133639ac74cc361054539ae05c87931ace2a24543940d149e03fc735878b0f1e152c2a48927041a3a6433d835f2482110c53190b50aa2088c3da890f1f0a2bec9604e6b8f2618e4735865921721e4418f89269cd702e43c98d672aca4c843da92412169266e2ea8a75076e2a24543940d13ee1f345478a2713821e4c05c8d671cba47e482d8a4f01920a8c2db8363216a298c02082f5044609044c4889107b60f941f38b7718be202c244899a9adb227c32545d58f9a1e4c05c8d6d2dd63c6c4d68d67216a49042ea83631c5a39ac3c58527218a23240fa907491932324a9d4e6b9c5a02e46b393870cb21e4485c8e5d074e02e49d293e5027a39ac0ab817f064a2bb400881e70e8619e49d7880aa7cb02e42f584b92a7611bc4c9848d0d9e230c22193e4a74b42e432c80b9274a19e433d86db08861f1c4c986cf11864f966bc9524a70f3974aa488c127024094a92864f0dba38fa6b3cd670f1632fc29285072d1d42d624a849722be1444b474f1b8f261f34b758d6d017216dc3da85d51e361e2c3c7854b0a923a64996942c9e3702e431c8d672642196485c94bb0f224ee418f8f1b007200f403b801b270e0e9c7c590b4a64318e405c96ed26424f943c6831f1cd6018c030817f0e2251442f153218bca17ac6e484d90c064c843888189068a1e3418f9451a8a219dab76c07d277e202c0d793610bca17ac6e484d90e2212fc90ac65b0ced17561ee83a72dda149cb7992150a92152c3c596ef1cba0f4c1bc837b04be04f42ea880b13761d0cb7b921d13ea3f52b7bce5d2dde0e9c1bd813d022602e40dc8075039e06142f386c30cf219dc10384431c5a5adc6bc8c452a7517563c587f70db21b4c2ea907b2deb06340d481ccade739743e48993133222dc42e88390c9e360c6678a56addb0f74b7656f183ce19e2b76d6ef1cba0e9ca0d837b027a5bb2b77c8a9133254eab76ce5d074e16ec2f285eb09b2180ca9d8169132626344cc86cf173220e41bc837b1b065adc83f852910ba193c32991d516f55bae8cc91e12dcf0d8c15151e187ba5b9a6b6c7cd0f2602e43dd8f8510064194ab283db05c61964b738401035e35b41af823329761e3c2a5854900ea08348f08678a977196485c94ba9adb19641b28d6d0a4e152c2a480752c9f081c33c867b1cc2110c4644d6d8cb217ac361953b0cf2264c4cc81f5116e20e4b2747cd81722d6c73288110e7e1cf42db8f8507b61f345438a892602293c1448c6b14e91f364088f8507b61e4c05c87bb16b61cf439f8ca1080206bcb7387cd051320447c2879301721eec5ad873d0e7e328474782331ada1e2c3c7854b0a9201d41068b65051207ca6b6c1af26c217942f584d9097e196c3c883350cf51f361d383652dd21e2c2a5854900ea081c33c867b0db6110c3e68997177235b2b74c5e50bd6136425f96b31ca95b9e54b8a51210a5b9660e8d2b862234aab71c45b0a2e1232b70d49926c53b8654983a11dc229741b19490adbf2a4c5418ee115414b2e2f58dc909b24c849658602adbb4b4452956db933220e496856d98622456c69f502da05a2682b6bc9f506c62972b6ac5ab011e1672b64c85d23e95a7eb648a849f0f14a479c8f87133d4f96b698345068e4f94b4f56d3815a05ec07656d1860e1e0459c8344ad9f28842bd56c7ad8e2b3452f8a852d9b0c2c8fc56c7ad960c2cb6356cb94f25aec54156c9a3f2297ab5ed6bd150d2dbe56694db16dd5b1eb618aad27fa5b166c28a5cad8754ec4c9885d0a5228e2b60d1592d7f297c4fa8a84aa13542452e56bd95422a8c54b96bb8c2242b2b5cc4e709be1deab5bca89152e27d452956b5901a36cc3eb86c30bcd53c6a78878b0dad506ea0d8a9cad67005c2a581f10bd5178653185e115195ac6814930b20795abe1d08b6aad5b442c2a853579026477c58b93568e131c243ed56a792ca1d7a4c4c98924355a8e59e8b2aa92f525c54954a3a9462b1ab46c2df046959fe562871d159959a65498aa1159a297454194db13e95986b468a5c8c73197431c565980ea01e403b94d6aacb1e4cab28f84ac3700fc03c91aeabff534c38a8ac081731a6405c544d80225132ae4d567158d56be18e8e98ab27045405e558f8e3a3d7aab2c80328423262883d1070f895466536950f2b9153ee4c98896a933307469f548d9b120d62a09c3f3150d3e9e7d38aaea8132a6c3938aa2a6171c34b0d510f968e56921d7c5e3261617aa05cc69d017229bc34a8ac3075e2a44a898abc93872cf4a2543af8cde02e454886951586196488786f90cfa1d9454083a11386196437c867d075e081c58b939712d24c0c2a584b32d41478636281f2a21f1a7405c8ac90d2a545a855d07f14413e7e188828a9dc30f744fa4ebb86161e0c42c88a912aa36a479e813d2bfd339e3cb94211d75259e5af896088ff3e7c4c9436f86220e9c8c883dd221d0a2e8168aaa81731a541b795af0cde02e43c5828b277e11fc3ff8b1712ce559410695190e91259e1b786952b5e19bc05c878b051611fc3ff8b170e2614f42a185490f3a260c4bd8e4719ce018c0f885e702fa1f7436d869d2b1d1ffe387820b0cf9) (ReplayFast.packedGroup 6 0x34be4618e5d14ee5a0c6948cf101ea34ba76bd41915764fec5c448a99cba2abc5518a9513c2285c5238ac120ba2b1c8ac8a850c9e0e8467096010f06183c309890f11b222a48bf8f6f06f5351e2f08ed71a8d3f8e22d8fe29a8f523436493651a8e2a529b2c6c90bc252343329365286226844d38c8d10725aecb688a531ff65adc9b1839f14ce084c1af96ccada31b24a46866526ca50c44d088c327ca14a41888d2b21893c3e3e98f0f20795b361a1834b0f1e5b4c2f256bf949a03fc4e756bba8322aa452c93fb1add4d965578a5f1582417432793649daf150c2f285430f2a5b526a3ca89281a2a3c5278a8d0c223b5c6a356b79aaa294a9f2ca971a5629429b2c31122b7456c6954b9d951250349f245e185124d9405c8b170faa1f442f096b706c208545ce8678ad6f17849b282890fa21f5458b948d0172085433c867f0f161e349ff8343069201243da96d30bd6352473e850909295ad62d58baeaae72a8c3fd8a94a05b0c2c1f18aeb205a3feaab2c3e328351fee5578a5f0ce62a122f0c289162e4d943e886c901721fec2f08363042219e4aa5c78505451fee364936505121f4458b948d01721fecaa582110bc3515c0ef85e114e9552e2a187950cf2196c2d5859d0b32526623594988ff739743fd81df042219e43269564a8f30f8c6a653658d92523414480b92ae61f5c5b687db0f161e1c3c785430f764c2cb588beb02fa367c03f944726ca552c1b1947928ad552e72e83650ff6081c332899b03e60864b5f94d32a9555ce364948d051202e42f985f52d622fac655864d0f0a1ee42d585b72acb39743fd899b0cca3fec29488e51b42267c48794310aaa297c0678a84a9e311f43bd54d99dc6077aa46c289102602e485cd0290e06359c3eb8785162e1ee415782b30ef611f474247fb9512503454a8a4f0c2238ba364c289017220346d98f8505c61fec20081af2d6a17cc2fa8b1728a63c0c57782a929e21b246554ffbad6e29e27c9ca9714ee294476cd0eb183a4ae23fdc289101a5594144935701721e4c4068db31f0a0b8c20081af0ff61e2c9614d67a6161c0c6554cc390f605225edced9152d1fee79096772dd10a26a6c82890a861e5405c87fb24822f6c3da859d0b32330c40b8d67075e411475e846b18fa39f2661d4d917b61ed43fd924105121e5405c88111ff63e4c05c82890f2a53645ed87b51ff620442a1859d01ea1fec1af836119853fee2a190b91ff5330e6618a95151a298c1f48223291a401a661cee121a6330aa4cd6bb075d2f6e144879501722f6a770ca5f22b229cca4c908495eb2a847708a82904f07246a647fb8512150c3ca80b90b561ee42ce859901ea11ac2348af5102e0ebcb5d86590f220c1c05a957303ce07b433d867908ea1b6c37e86c310160f6c41382571c5a525c71687fb151e298cb63c3b704460bd44c447fb8ff64642b5dd4251cfa12fcab8945095eb0a242a187950b56166423480b90f7253644088ffb15ea2a4c5508a83159a50a4a6d96d69ff7150c2ce86590de21e4433c80b503ce55ca57ad4d90512150c3ca859d01ea2bd41b1945712fe41a257acffb150e2bd453b5549aa922a8a7c9ca93159a437c57589a111863e4cb47cd3f14e1330e52b8727198553666dc82889ff75524a9d8993131a26643678ba5107253643938ffb19863a1c5275549950a2b3454a96cd14bd52ee8fc8a58a8a3136c33b542d9b365b42698c5351a61492e106924a86b71a141ad408d9326263436790fb1af2116c046472f84264cb433d844b0e5d43168628a56963f033c58f4f178b6e3c5a9f2ca8d218b18445c44e278446389c6a54f9384260d7c925825d04b20bec11a43398cf207d46e7428986722a4c5508aad0a520a2456693fd29b63ce44d088c3191a15ec23084631486284c4ee83111c3d33de1ee81c901fe34ac46388c3184a23740919363082e010453882e719ed0a2619c8f93051202e43c98aad15422a4c6b390c5275f3a6452e50c58a52072407f8d2b1182231c5d88c25110a35e4091857f088601046b8428996b61cfc39e828918b53e4e19c8aa1155a284c4ee8a9315060c2c8628acd27fa3e4a7b7d05b082203247b750c58f2602e419c8aa115064ebc77087bf15262ab41ee90c49edf05241778f6ea75f2a0c5568aa11cca20447c283db218b31ac2db8a5c9a7b43149d78897132634f446186f11a7e451c53350c58cb243129d7c897132634f436786f125054e964b7899ea70f084c9775321951a55a464a52cb918621743279024a0eb541c2eac0910dad0ce605c85d5067241d49658a9526372a24308940d144e270464990591342267c4d2927f0d9e32345f1883b0cb235e42bd87c9235a2a34266846307721b7498d52cb8172175419c93210b6e0d843df87c10f0a1e1c3c48817259604f41d388971326263469e86cf17321bc433b84431d4e459a965d2cb0bc94c862ea8e6b25835b6c44b50c5912e34f61888d3ca0eb2a1c54b8aa307c631044d088c320ea42d62db83610f7e1e143c4932d2a8541d68f08a86867317547e681df0672205c771899b1cd654ecb63899313321df4367883919b6360a7e6ca89152a394e729953a8673175405c81df1e3616dc1b180471dc61efc3c287871f9a1bc485c8dd70cf211bc10884950ed21dbc369833914813f3672e953b1a7b264c4c68ba51a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3caff537980aa4de2668c79719a132f69e18cbca7b30d54082810327b1302627f8c089fcb021c7f25515938a5aa28dbd35b236d3c5678a8066a1ab058486a4a31806e28c29a1c0392c35481632c920482cf4d0c0b3462388c6188aa58c31b2b193bf618d8efc844f194c11354818cb2520208bc62d022d27a64f496b0a933203cb334ae7a88e2b9aa46c0652ab5522e2b29544a90f06dca4553c98c9e4f22986c629261934a61848d28815314bc0544fd3997a3f4a75ec78f1d7951be03095f6a8b71d0cb2b5453a8a649ba7b1c7971ec511b63cb846ca6f30adc9bc53b38ae24eca997c4e7265d01ce2a08072a60b14f49824f4b8cc23d2a332c36d0cc91ffe32e87fea73f17bcaf35383863a4e0a936c07f24d9477626491dca4c320049cf5231863649820d2c1a5246147ce21891f280ab0adc02a5401961633a45708227160d462618591891c014fde8368446a7a31e744be8c2b19da07d44c388391896261441d898316760c2c1d090b7019225ec4ff8a2f139200344158aa72c02378c584852d003a342c4798ae10ae64a0e28d8640a24b021c0448418917719fc33d8beb0f16196c32e85f5290e24fa415c6f920e51b263d089871072260c59d897d074227ec51589c515363acc6f18b0908c64492144c2890d9205e405c8a81117620aa854c0d120b53f960e0863f2d9d3aee30991d2844f1c84113868a91770e841858a9f1556196437c86790cee07d422188ba801b1c84006868a93971c7c570482b82f22a7c555852915022af4327960111662b0c1d0891f03ea20ac36d8beb0bea0f7475d482b82f202e433f844329611b260bc89cb02f216ec36486a71056425c7f285bb06160e843d090a712fa25ec4c389dd1426290c5568c2b119a317c41c832d2056312c0648529061635843288653105222040a493f71b51425ea8a8aa0905727645078a9f15562a0456493f90a520c2c7008993131a265c46486cf05162e6441d842320fe1554329882b1052001c06888a5110223bc2238051099a54dc3258c8b83220522364c6c9191642a47f2ce451505322eaf48aa08d932a7c7f28a80851305e405c86c905121bcc6458a91150e2a243d0897d1762196494147ed87d61fb2645c1790d920a24b3b86f3017216ec638909714f2322c54250978f4225f46158ced03ea41ca638c9d9141e2a7c5558a8115964fc4294830b07420f8c79c89a1133e2694646885d119a20ec4e786510ca651bc7f790c121163e0a144c6c902f202e41448a91150e2a2454687a112fa25ec5d88ba51ad22a54407870320521f5c58b8d790566162a5cec72b04565072144c6c918e205e45ce8a7d0c9e39741444b9da12e1e844be897b18562e946768b9d07c6401ca724b9d83ea05e43d0897d061602e49e88aa7155e193c40788e52cce149c3818d670cfe1e1432d865d10062e7c5ce8974a7a30c2c6b0945b0c9a203c6b3509782f202e455e864f15022aac294960111660e8448f94b103ea110c381867e98e31b240bc80b9153e29dc75987a1061625f44bd88e5174a31c455183e3296d31c63d0897d185633b40fa8527101e599c38192c30cfe1e1432d865d10062e7c4b98b9d8e7e4d8400746c982f2272c364817918e22e726ebc6f11bad31c684b80b927a21e844be8c2b19da07d463853d1861602e45558ac90a523804464899308860a2c3269050973b2a7c5508ce514ed1b263648179173a272e54889cb15252e7608c8179173a42a45418a7d14f2193c2949365aa76264c85ace5d10b942a61858fe5214e2ab4a2c8abe9fcb0c2c5558ac9157a14a4ab48e00973b2a7c55089c514562a5c53b8a9b0f423f941d3830b12fa1b8c3728be3185625bc87b832d0a6a42a2364c179173a1b2466bd1e115412e765488a87281a293c66b8a748d932e74364909795023fce6f08a828d930c2c3644b9d94b629748538a4c8d9347e41d0911715910a26b528a8082f302e414481791a8e0a240bc8b9d0d913ece55196c115292e762a187950b5616743ca86590df23f0c75c80b503ce0c92364c179051202e46a38b9d0d920a240bc948d0172196437c86770cf211540fa96251ede22a42db94a313221b4c36b87130a1a457c24a804103be2a24531861105ea374c5d2889104853dbe7b78ff30e3a3eca7f9ca87151250345278a750c2232da7d9c6f90cb219e40fa899b15d619944d08ffb116e323467696be9edf55945474b9d81720a240bc8b9d1a8f196437c87650cf12e76364828902f202e4a2b957311530d8c2db87bf0f0a1e1c37c86770cf211541088b172d4105e605c8d4702f21e542a185af0b3a166423494988bc30f8c5758ff31b5105e6a4680b905121b246a381791152534c1b085e1173a0a8c3c28789265a3dbc5448a8d14c61844a004f6f95d626844cf88c312a20d8415187850f0e1e242f1932d0932409479e86db1d5a56fa76bc8c321692e765478abb1f66193ca87899e91532b1cab383612a961cba0bcd48d0d9216ec72e88a9173a52342dd86c91152534c575899f119a199472e85e102f22a9c53c864f1b52239409e95e082f30a246a386c90b765234454866529a62bac4d089a71072397476b8d2f0bc214a40bc8787212e534c57589a111865b9c8124179a9a62bac4cf8951119a268446185e50bc604f49e8849906f60e7c3ee86db17d63cf40bc8edb2049) (ReplayFast.packedGroup 6 0x33de5d88be3285a2392659c529112e264c4cb86cf191a217441d8bf71af2358c882901d06320c5c7f78645160e072442f80d295eb3aec510498195ea2ab45218a131506316c5628529057622146598a70910b0bd469f88c5118e230c41a8b3b110a23745c6898119f23aa2659caad158a1a9460785b719ee297257accb32a322bd46c2d14d14cd32ce57a8a792c86303c4cc85b710725b7257ac529062236844c6889688ff05e4302847f19664d5c5428a792bd614a457a4cb398e2181468883610d3e55942db87bf0f0a32cc566900514e132ce33283112cce14a442e8da11326268448791910fd232cc8b34d119a222ab4a848acc9a2339acb3385291a2131c6b658a8488ff05e430287930c5a18bc23f9357137a288c4f98a791faa36141ed8e5d19c111fe0bc8c7102f220443c98e8f0c0a5a9434f847f155a29c452e852923ca34fa23fc62d0c5e20443c98e8f0fc2181423f8d85295e003c00883dd120600bc46b9647272511fe930840105aa11fc36d877288ff46444c9847f118614a4a924c719f5a4d94541428982f218140468a7705122a8c79c89a10d32230c76b93e485130a2455088c9901a5ac2144d5ff0f2647848cc85b7181d02360468f1b0c9e2af43268a9106162a7c5558529141e28fc4ec82890c0a0c9c2dd8c71074218b43178e810e860aec46486f929e653f458b93972ab625a4561809507ba3e2c79688d91166464c7978dce91932a444648ac89e5b2bec62f8d01243615ec1148a209e37023454f8aab15220a241858a0f147e276430295329c034a7c8cd4d2f8df22b025b7d369237d2bd685a89a093371ee42c387c0811b0a240468d2e906f1c7452c46739b4a4ae2046c08d0efa1814193867315122a5441b94d9151d20de85c8fcd152519ce0468f330c9e1934302832713363cd40ef86732cce2a9c556869b0ff71be441580910da519ce04683271336077c3be88370efe2bd4ab2832703be1fec34d8f6f0ce6431257ac32703be20dc302956511923e324cdc08d21720c9c41b81df0d4255944cd4a399c022afa4cdc3271e362dba41bca8703be55944cd408d8c5e18b43c9864f0c9a4c84046880d147220dc54688cb260128e655388cb272520de816880d0f2620dc327864d119619cc52b48cb8df21d0c9cd8804906f19cc90e408d91964c84317862d0c9e181441b8a89151a023454948378ca61944327877f0b7620dc4e489ff2c860e844c9898d133222dc4618b991072373c6948cf107ba0a5c0e3958d2a6d20de41b879315ea23263be83272a7623246d68993004a1b3c6468a310af520de3bf96251f1a0aec51c86530ca21dfca5d88371a6e36b44f589b50382071caf3889e91974c84317862d0c0a42e446596a91511232e327877f0c9a5a94b128f2d11962ab2796c3a71f0e3cb2465c8cb14b9589690e91f918b54c86317862d0f2619345438eb31b961d0cb128aa1101a1be499056259b963e1ca5ec7932dd53e1e3c98f871b094c8640294bd0fad424e66e8a5e9fc335bc52f4dcb801e004c9904d8590221cfc4024d2f851218147f08dcb1a5e2a24a068a8f1b0a424c54a94d98e3a289c4e0830907d2374c4d088c3191a34041a983550af608ac114950aa1272a4c816c79329b1361654386051b0a293a697c2891b9634bc193909303be40b4ab2c5b7008e1a947b0863d036a06ac76d502d864e1fecab2871d2059424e1448dcb1fc2424c3c98af529b320348324af5864e2bd415150938512372c6978605064e424ca6c561b8ebe26c444f50938616424c4658a1b13d654ce1ee8ce0a9b30f747fd48cb8742232a7c6caad0ce62972697c605064e2a747c68aa307c63ce44cd89a1134e20e46974f8d9fc23e345504f9386c637b27c6cf93101a3e32990c01112e53e367718f8d14c9462638a8a9a9b970a247f08dcb21722a4a6c2cd851511400632c8f878de24e6a6e5c28920023f8430283271b96077c8c48f8710263b8a7c3caad1f0e2b328c4d0b916dd372e14490011fc21e4c316862f10221a4c85c8e650b6e0c2c52e8c5b074240fc39f8dcaa0033f84550900123123e4a85cc8130d2642e28c4c813064e5362800d6a51f270c9c1ee8f929fc30c9cb0d91891512503418493211f9a02365438605243e0edc32c8a8f1b0a293c34c85b7064e1e4c316862f26020aec83282a30fea0d8c5318f0d05ea088c292898907ce02343e386db1fc102365478a6306120edc82d80c9144e27044fb8993011a1b3c44a88b70e3e44d44d89000a31318148c49656aa471a6c3e051898f265b04b1291892a66264c46182a306c6548ab60c7932c365baab5bc4e10a49586e193961b15122a1c7e696a98c0a361452796a58f262044832561b8c0a586cb2bd6572312599e8568aaeacaf18148568aa2ac4b0c2c19396c2abff20443c995feac371e4c40886930f760c2c19395ff231254cc4c996c311860d8ca9251898a524622affd06523c157de29984611ce957a695f86850afd5636ac68824aa6f21fc45090c12a6d1d7627f84f10eb9579e87a89930d9e0144294907f1f121542af0cce9160e5636064832caae70f846d4556981a21552144c17915220c9c14444898efa1222a80c0472a0150c63f09430a40b1bc49024167802a059a58fc309163d53a64f494e8a5871a54961555b8de63542aa5c52b0b9502a618780a8aa8b)) (q (ReplayFast.packedGroup 6 0x15c07f8a5c98873a1c6218a5e834f00ac3cd808d0f264c6c0d3910194fe446c4088f211faa3aa63178ccf87fe201a0d3c7932dce21d40d388de987f0c2466748df94ba033cb3541a78d361b3c2948e871af2296422182b114ae193c754402b8f36023453b81a70056264c4d08c3f0e3a237c5514c3f834e35145518a7711bf4c6c9b48aa080571e6c04681a714ee22544618c8d11be1e6c046871d15464c6c9908aa10e3e1c8461f8a6505ea00ac08c8a6513f628acabe8d0122020902015c3b70056474261fc71d15461e4cb738c3ea53f078c11a4c3f8f261c4c5288c3f061240cc5964c3f94a20c247aa86872ac1237e3cd808d11be2a8c4618a77187e466eabe92e8987f1e6c04688df15464a7c61f8aa319a6230c53b8a2b138a22a475995cf23361a2261fc611187e294294fcaa314ee310c55048df834e29dc1b685bb0f264c6c550932111be4a7a965c3b7083244be8b288da91bf184c30788b713f628ac4e288df14a25b9c9b248dfa5960edc0e4912f11be0bbc4238ae11df6032c43e8999029a05da46fc75b11be10626ecc51d0c823764574529fa6364c84550929f26cb00b4532532195421b6c36e9364a53f4c6c55083b726424a7c0e38645126e2f8c9b4cae928061b6c9b2ca9b0cb23f3478f8f9f216a372a990c2f30dd23aba98dc80d261740a4985935aa53f0edc94f92e38dce4b2e28e92e30eb14a7e11b8a2b138a21344478cd3116e373c945cecf03f9069e53b8a9d24fa2a8c0d38a9d24fa42e455083b70d2622dc94594090cb20ce63788338a5172a7485c8aa124fa310c551527d8f26446c4088f211f3e372c3178f84a41b071432251ed8966576480d8974a3cb0fa4a1848f591ea2c2a8f0cd1b222640d2454c6a52aca22a28efc57b08c6466e230830907d24f624d7c1c91d76227c06689af1ac54666177875aa2b703fc68d5155a18a3f52621cc9518863512862c3ff21693f367e6832302c2483285ac15f272a414603d862f2d16401625d940a9f9b1d0c140945b0cbe3eb625d86d89f3f0ff4b1d4f8d96ce3cf2385c8130e1648b27c3c4b90e723ccc5b180789edf230c6468d0124360d54a86857a9e6b1fa43f283db0e263d6a799c65f25153cb664a89931d530c2442e4def861238e267ec07b02be17942f584d91e523724301839b0312435463884bf00320a1a638c4bb050601d24c0cdef19351c26082950a85132ec45f1927d1af102361448a91011a2aac56593f1153e14a43118f391342230c646857b08c20f8c51f89d906224f62180c21324960b4a046c289011a2a0455583010c9a193c55e870911971be43b295a71a8d1c263268a91153e2b2469e88970c0a264c05c86cf118635e469f844315a229ba180c289011a2a0454f8301159211fc3844885962e1792384cac3155614a45488a0f147e1c2405c86051d020aec44288c98d3a29ba384ca9106222aac2948d47157a544c537870922b6296a384c21306ba492c02382d384ba096416982348ccb07246958d17234511fe40791df162e1c246a8430185122a7c54888971f3e264a158c65920a10a26144877d0c9a05e4302808d0c9e0ac45448a75150e2a341808a8f08fe2a5438e87e50d32351c93f8a9285630a24327877f0efa05e4302808d1302232446586650d32351c56094df13420ac4965466582f21814b5e8f2d0cca1dfc3be8d3d13ba290c5098acd1d522e9a465c179150a31c40ef8a7d0d3255947b748c9930205e4302862d0c5e232c46481790f26181467e8aa9155a590c1d389991f1620e453392d106be3ad42db8a5299fb33f43c9877d1a7a39ac9d74d3d8ca619443be83a70f92264c4cb86cf191a20ec6bc8bf71ac6441481a8641012e46547c44cfda97a2a82465c7930c9e19344de8a2314f229dc53e8fd5057633f4541880d119533f6329877d074e1f244c989970d9e323441d8d63206a15ec75d8097144126060bc8605130233f49ab96bd1a7a3cb6b338aac9a7b1dfc3be86650d2634f44ee8a4314262b3479c8ea98c4634469b989a099fb42e463849818c9e05e4302862d0c5e2604327864d19fa2a9c7c3939299fb20443c9869319461df43268cfd1f0e39ac52b4cfd9cd648724c0c64d14fa3e1c7ea4289811a0a2453a8a89150e289c4e0940d02f218141808a8f13022a5438e83e90fd626846468cd3139e15ec231846116821a2a4c0d40d151211fe0bc86050f26364474c8a4e86032a24543940d02f218149ab8a931b22293cb528a950d264c6a144c08d051211fc4c081790c0a0c0453c8aaf28ea26844618d3f0562299a180c301011a05e4144847f13023aa42948d110cca18142dd86991a8e3cb4ab3954528ea188c4d0899f134a230c6468951107640944e791050af63e6490c8b7508c24f6418c8317104a2c1c47e8fef22aa33f2796cac727023624a3a4301811a05e4144847f13023aa4158c35f02f23ccc34c8213249608d412a91ed06020d0c158878d228d3aa62948605150a39747bc95ea9a2311fc4c081790c0a205c6388d11194b0d842db86990f81260623f81790c0a1e4c316862f1302203465296b114f1329675492c7194a14a4a8c8e6b143627ac525921d0576221278dc91d128a40d476bcb4116113aa62948a2313e629fc7ea82bb110a29847358ee3149939ae6b78da51a5526060bc862f0c5a1e4c23f86051301) (ReplayFast.packedGroup 6 0x22d404580870d62449245ac529220a34046bc8309076e416c06480212152215447688b50c0a202c1ed921b045241c4374912f23a922d680e844709a23762359c7930e261acc562911b10222d6c790862f18b51ace5098a4313ba2a0c38985290e2a1c8438f83090d66230c6468d0126e621743408489020615fa359c79315062afc32c86b314ba3f345098a4313ba237449c896510ee29c417a88b50c0a202c1ed83ff082e316c31f8e231e3d22d675d921f0c8222d44c0c3b3113d1ace07f8c6b20664782206c02b0f36023402587670a521acc5d98981150a2b1c1db8693061232544c986cf116e35e46e7844303ea103433d49818a5218444c08e6720fa1964349928097671e6c046804b0ece1c4c0158529150659fc56693fd0d26437c32c86f11bae471433c86d10da6316c4c88c710a960c8c67e9565061238bc52e46b38e9e1c74aa2967f150a19641db94370d9e22dc6bc84431b9e07d43594767a1724c6c5d98ac70ece534a5d9d31b21721d9caa247eb96c61b64a2392348ecf1be432c931b0d3220ac33b844b08aa1d9c9ad953c834f4544143404b8f3602343f5931b034e012c4c98965176629843b58a830e9e35eca5986db0cb23f3478f915497671e6c04687eb2636069c025802b132632543c989dd14e2290c509869917662b1440896a51e2f0d943dd4bb38612259446e85291af60bd43af8f17176622d278bc51d06120ecc1da884d12b22f5c37648b58a36147417a8cf9061242a420883e510a222d444f48df9b62227a3f5c04b1342237c02587eb1342264c6a28dd5992a2b324d7c3b71fbd1fae0d3804b134200ac3cd808d0fd626846a28a7305ea285c4f08965127223746bd875f1baa297c0e48db1053626ba6eac96505ea1d7c28b8d7b0db6237467c8699023216dc5da844308aa4d6c3ee8b171baa0a3431f8db108323a7e1da889e9bab259417a875f0a3a3e94111921f1af2243c48a8b7715f620d48ef8ecf257e41ac8ad4bb5a52a19dc33f849705660a9c3ff865b0b4200e245ac9b1116a456a0d3c1a7137a27cc015804b132624e446e879b011a2ed43c9931b0ed65b9c5418a4d0392192c6d889af0dd245da6d8c3e505de105a5dac1a70096268446fcd45150922a61db86790cee110c0fa8d79176a373a3f5d0b9158e4fec99587ea834f00ac34d804b1342264c4b289390f3602340d388771b62243c48c8b7715f6317c45e91df1a8a0c2468096e71f8a1e1445488df076e2ba47078dce9153291c4f08529220a1e6c046836d0b7642e44548ac71582193c5848b8d168208ac572884b015222040a54db18f360234015804b127225944c989a1034e21dc6a2869b2dce16dc3c28db1159a42e478b4db18f864c825f8c8470ebd237e56693fd1ba521de3c996e6834f08dc29481a711be033c0e48bf1121e24645bb8c5f10f222f48ef910510ee346c09280f9008a20f45838653061a1a2c0e98db097e3337446fcd4514bd069e98d81a7123a24844928bb1167621e446f8e8713d637520d3d31b034e246443c8bf0834f4c6c0d3894b184a2fc664a88de834f4c6c0d38529220a477c6ea8e8703922fc456288df14863a7c9fb8871061203fc4748afb228537568ef8bf7220229749718d791d9e41fc7c441a78f261d3c88d881122023c847438ea918b5012e01581a722a6012c542874f19a6230c9b28a612a8e088c6ea53658a52323430886990af6116c4e780f52d7e0d8c02385b71db644b424a8d0f08aa01f42924f17a19a011c89684970a0632fc292404b8056069c8a98f170095477e2309588a2b720f4674804303f6090a025c529191a44143678bf719a6154483f9369275e012c28e906d26ca25ac539883b23593c5e01581a722a6456c6698ecf0a52323488286cf17ee154483f8d6326d24b9405f81bb1e2d456e43a915b0d9e2fdc64688c30a52297c50d861123bd454e0d3802b28161b3c6bc8443271e298417a8a6119a6225434c9547044619348a9823ca5cb2c1c4748f8927ee1474972538f99a61b3c6bc93691ac61e4cb738237137a27cc52681c90186334c43a8ecf01fe2c1c9c78122a8171e6c046931b0056502c52189dd118652bc53893650446040c95f54af8f2621d4b7388dea817069c01586cf20fe14a464691051af231b466992e326d24ebe7678f88a6d311842118688a2031e4c52c911b10223c84754921c8ed71e4c88041a799a600ac29481a70ed64da453f8a8514c21a4c85c8a831a8a49fc3268d4aa6d300ac3b581a7191a230c367852917ee502c9d78c8d11864da2a05c6cf17ee41fca05542d8d260ac2a05c3b70f9226344cc8ba5107244946a2936514e51dae3cd808d0f2644040d3802b0ed61b3c63686cf20fe5a9451d8a6d26cb334c10e88c304463404347921b18870f94510476b8f3602340d386cf00562fdc98d887511be1e4c66986cf1d0e35e483f8a591436292c22186932236204410e82b11e42295c90e864f2792063cad141a78d9e00ac0d38c4314fe2a1485c86111af2351422189a50ed620ec796cb291499310e0d3802b26ca310a5b7c30916de3cb29b2cc8d11861b3c2948bf726ca4ebe85c8a3b158e4fec8ef536994862b349fe91dea6cb1b3c990cd7908861dae34d96e70b6e3b8c0238785102e125c3b58676988700ac0d3936521721b3c6219320a6cb3234b5d5321991a))) (q (q (ReplayFast.packedGroup 6 0x152c4968e23067e38ba21ac44f086a56f28a9c223155250c438e89a11186334c6f5cdeb06a544063c988111d1d42a633392629f972cbcad6893e9e570c544124f21863619841418ded27a61ce4008815f073656e49264f15820a40d2644c529191124b60b0854b063601f47118e2f06821684785892c9c5f05842a580bd1e824352711c0d9021202f26f6c73b05024f4a651cfcd002250d485a458b86360f1c65196231e0201dc2c54ca3962e4b6437f8f1493534f5c033492d82c2152c18d93752ba217ac1c184b32ba9162e03a8406807b1e6c046802b0b7616544968793007a1d3c349927d223620447908ca31d1e44044d48ded0cb619747118929001e162a494c62f2d15162e32e865b0c9a14a44088693127e24a407f9115044618145ad8f850e260f6c1ac88c117624a346bc86db0b15388e32e82150cd60bfc82d85230ef537b618d879120d615245fc905b00ce12fc1068011295a056431785e697f31c1475649a990221a4c732942d0e6e11f4902403d925a1e6c046802b1352388c71786990079138638a8ca4807b197432d878b0f3602340158595007a2fe42708361215201946e4901b165e142c25f44e18cba196c3c5879b011a0c6c9db8343249e03641e195b108aa3cfc33f84e124792fe60b0879306364ffc1af8ded078656c4316862f0ff2003c1ce82d105b2095201ec65d0cb600e401e8bf906be0962717ce230cba1e2c3cd808d005624b44d48595042638bc5fcc65d0cb62fe2717c2150f261e6c046831b02c256c4a58862f068202f474c81149c471e6c046802b125a26a42ca8793063635143c8854b1c46083434c86790cf61394a3f80610e21388e2a5854917f3006c49f8971227a24a24d4c5950f260c6c32c8fcd1a8a08cc4e986991351274e32c831b041a583a4d4c31b18fa152c29386591a8a3ccc00d8971125225cc17a82231d323f2c30289a9047a07d433c8f2b0dfa41ec92694ad02b2520a4d4c289112524b63cd808d0056165418d89a913a61a4c7178bf91c461e2c32d865d125a058485491510e0e08546e483c3290e526c84e492d8cba196c4ae892d0c2244be4b991158a523642854c31b2b6205847a094b1067a02f2711c31b20d6388c00c820d16ca018ca5683c502b24944605827d080e01f425f942e9c4741ac711905aa0d7018410a8b64a0b74934033815929612fe6717802b1352274c349879b011a165492590a900ca388c3c5865b17f211542918213247a3cfcad8803e9c471c1433b905b1c4641aa854c31b249a493c1a282152da652c2711c7051c453f2e2a4854b1b2224b2717c02b13a61a4c3cd808d06c233f492587051f9638bc835c4d7089e138caf84fcb93a61e6c046802b19fa1c14349836124963f2c82d8e2f9c5e19da82dc4d7089e138c80d895c9f97274c3cd808d005633f4382869306c2492c2ca8e231c5f1e1474c4e238a5219dc26b844f09c6406c4b8927f193534e6291849097f3493c5d9c70508aa3a124e9c9a90f36023401585950636205c5d98cdf13a62a7454d8a651542184436e82f517f1337e5668ac7158229cca2a9545194b512c4a18d7a97670d7c6a2878519bd274e29489d3102e184493289a1191a334cb5d8bb30f0a337c1af8d6f2a6a512c5254bb3a9a634e44e9c817194926a63cd808d0056165418d865913521a4c6eb942d0de2471433c820d042a1154ade924d00ce10d42038f0b00ea152c06e90d4935300ac3cd808d063619646a2859513522ecc3c38dd92b7a0f6c67e8e23153a2a8c5328a510c22274c9b14e238a52388c3088d391b2220da711cac714be29cc07f822326c630741ac4cfd86c233f26ecc6590df612cca839555294a530425485eb02c2555a6a2c69b06be4cb269cc5290c2235146c8899f14ba1a641444cfd863649349278345042a038c0334bb38cb231f479985270a9625cc4b8895d19361a6493f49a98cb20c6c10682831a721bf43f5c6fb24a1165618d96b1078e4c6c35987eb0fa217cc2fa8b170b2a45b4927854b02c216843d98bfd04e6533433f47eb878e4b645f5870d0e1e05649288bfd1dfa09f420381b700fa367a359c6590df2165419cc67d00b219e2015c79b011a00ac54b8a7906721e4c98d8aad076e0c248fc8a53081a1f244c98cd30d661dae88d88111e423aa49c946b3954e2aa4a2596e714cd103632c8fcd081a0ffc9c9862d1e3e12e43a088030dfa1faa206cfcd137642d49c94339805629e4557840d155a32541db8993116e1acc7d3871d0cb22aa434983388d672ab464a91bd131910360158aaf152e29e44ff8a2f13921e6c046836d21721d9c1f48309081a2a9c32790071342267c4d388b71186410c4a889b310723f1490d9193045608a441288a1109209be1379022881b196437c840d1cae1f54358cb1704f65344a6185938bb20e62206c6f919ea523c8f6935a859f0c347c4404b8a520c246808da1065a21543288653222900ae3cd808d00961d9c389802b0a5210343f086b30d621dac1db8309059e164c302860f0c262d6c51d8a0b10b6257c39a89898c9e462a167c2c3059e0b344c4459386120edc2948593191a15ec340885c916b3e6432084f3248e1cd2358c7930f36023438987150d6229f432c8fcd116a18b47e548b59f9a202c40183ff1faa26a425c87ea8d631c7c3908713076e47d436788c3191a) (ReplayFast.packedGroup 6 0x1e5435096b48ecf00ac38581790c0a029c6e28767176650a4a2b81df20d24a5c5314bb38d4246da3b3d5492cd2466c649470b814e1a7c01585ab0f2a150c3df870b06361e441b0831b0b561e542a186590c72196c61c8f070c4e18ac0b0800f248e493419d8bb28e17029c01585ab0f2a1a7c3df876706ca35f4385869f0b561e542a1923f0c4e18ac93e927f1e86196c940c44b1fd149fe32e929aa4fb150c19181610216003c05e80d718a6491c7949585203639f47425247ac060e6a91fc59d0b32042c234957125363d0a6bec02b014e150c6be523d873e4f1291ac77b0ee20b5c17f520587d251b28f6c65b0cba25ca872c5f5184d3b1e7a181111d8d3f667ec87c8904f29744138abea1730c848724d6b921a147a3b3c0a70d4200ac3ca90b9236e35ac5518acd2d6a1d9c5424d6b8056029c35091b721721e542a185ab181e35f461c86051926269441d8d6b133d46f61db8b6aa2a708640fa82569873150c2cc859d22a611ac61c4d7d8b561e54a168c7d0896531a6b5cbe30c8a07245268c9514b903be18491f8814f029c0778d6b28fa515c56391bd2acd35ae0538d6b009200ac07781790c56189c3028795288626844d189a5134e230c723883b107247ac8e085ab0d321ee440b8d471afa0f8c81284dd08b6165226ec495092613742924d7d8e3a4c0415d8d7ca3d70d946dc4d6b814e03bc01587951ad63a64a2b51c1a7022a3a6b5c0ef02f21814a2189a119a6029c01587950d323a6483294a3102e35ac0ef94a12896298a6b5c6270cb21be44158eb92aaa079c10b85d11ad546f632c88ca9f670d8480840a781de00ac2d58795181e1ac47d986a502f218148fd88172886269c41c89a51076267c46689a10b7646f4053941314a229dc8758a86814f2ca40534f83911207f2053c87528ce230c72e8a4f149a27ac52b83e307423a9c7b38d291fde410c5c490c1014e08a47c151bd8cb220ac8aa81f519ea0e7c72e89a1134e22dc41c832b14ea355452651b786c640428cdd52f133d45de34d835f060140a667f8a769c9707246e9c3a128f135f64e089f714c6293c17a8d7b26c60724906875f05360fb444f4d6b856633d2077c02b0b5603ba652c287073130e604789ad8bd6392c2f2476786125a7a077c0ef102e35f40154595a8da242a206c7dd09d24d6a077c40d00561e542a1859501de196c32e8d6b1e8632944d6816114ee2a8ca0487670c0a1f944d089a7118620e48cd879502c21d9c313862b1b96294434d87b918720fa480d8d53097e0e7c38687dc9ad716ac0154bb5842219fa4d6c0ef0b2a10340158795176a26b4652c7950cb6150c32e8f4302c21d9c313862b001e1e3408580bd1b721a64832812d1872406c73e8d4920892ed60158795081a03bc32d85430cba3d0c0b087670c4e18ac00786050f1a165434d8eb50f720d8c61c901b23822ed261ccb170faa09cc2d04bb582c2406c3ee8e7d073e0f2c33f80f303ea02f407a8bb5150a297c6e78c391a352ed693289a1176a0c2453e8a4d104f0fa44134bb591864c9a3b3c5430b321674a1285090bd503be01585ab01de00ac3ca85950ece26b61b289ac8ecf00ac20680ef0b2a150c3ca879106420c8c81486050c4e1d9c2fa8beb0be614947a1869908962ed23b3c5430f2a1e4419183211e860c1c8bb86db17d605642f484370b3e03d46b58ac714e634bc3b38ca49287250ca254d6ba9a6374c1f48d6aa2ef45dc8f587dd095e4d6a814c7950a863d0c2cc9153085e10dc7f485e30be646dc81487b3054503be01585950b5603ba8bbc6770fba113c9ad51558bea2c5c5f582110cf103be34d85430f2a1e4419183211d6a1ee47a1836301de454c31581cd0222167c217867717d61f4c3e8923ea2a7150c2cc859d086e023c2f5440d80561e542a18e4d0819395e3ca8e56a2170adc1ec4e578b56291635287b8925b58b472b46b186c616bc3ca8eb4881b00ac3ca854318fa0c1c3588817081a29dc54e8aa115461c741db83e91b1a1f9cabe8b6b1f262942206c40d0d62205c01585430f2a31f4183892d1c7e5a7c5228a61221629fa522d4bb148a442e38e8223218f0fa46c64e3f8f2a4192496c6b1102e00ac3ca8f931c7d10363588817005619642a1879518fa0c8c190840d12e22b3456284bb2cfe24b430181590bd62fbc302910b2aaa51d47c986db1346431c538510b8f2a38fe2d591fa925b1964a52892d0bd11ac620686590df24d6c35887dc8b27164ca684e2f889e19da6c6cd8d0fcd388e8858cda9bb30c2471f4b6786123e4221ac6110fd22c6c6b1440d881a10d2496c15920f510d632c86fb09663764a239554881b1becaec403d8bd60564301402b8f36023401e8435081a00aa3b5cca320a24e4a206c7930ed500ae01e879b011a10d43c9802b0b2a10345538aad063616ec55486dd10623a644ca899714a6255441d81c91e7a191424c860509ee2d9c9f485270c721e442f5865b02c225d221ac03d152e24b45568aaf086a2a9c32789ff145e27243cd808d00560c6c1f490071342267c36788c319a62f8c4d987c50f924a6437186e5073e21246748ded14ce088c10d8c1f104a403420e85509bdb084c9ff492d8f3602342ca802a886b00f4557879b011a00ac359831b0cb2351453383e922a61a4c6eb942d0de23c846f6906b0cf24e4c0af843512ea)) (q (ReplayFast.packedGroup 6 0x3954590cc3910362c82b2ac62f0c5a42d40079655097d2c8622b91e70a7a42442d9905f07fa536416e88051642061c8ab4e558a7a115c8f390910b66417c2f4862d27861fc4b549657097e005c72a56bb94fa596c54656b394fe596c54756578e1a595ab54c45723ce02fc29e90910b6618a4b5996a90f425ad64c28c252cbd5ace5548b7314b15aa69e187f908ae536412f853d23ce42442d9905f0bd21fc424c96a906461e4432687a112fa254438a86bead6335d435f56a98a7a42442d9845723ce417c2f4849927861fe4a6c825f24221f7436d96a8824304843d056a98f4a25f44a887150d7504864c28c2512fa30ac34e825504b607d4020832f14f2293407f8120a9b33154a6c569f8c8219140e2c1c5037e227ab47ca910c521994555568b88ea095ab42d24d2b7155be2e993392ade559aa6cc53d0ace479c2d9905f29b159d64be898317c62cec3e295a8acd310dc79f5667899a1902b32ca932c022a0ab2bce9b0fb959560318453236314f42b391b123cd594e6998a58ac8f4314ad2563ba9364ddab16d26f0bc6179425981531e0a53aab12c2151fb9588e32c929492631d0425c8b63126130b629e8c2caab317bc3809558abef1944afb56218f4225f45f19640a1eb1b541528774a13b43d401491d4866f1fc43fa87f90bde18bc29e8fcd213a42e485a83370f224f746ed86ff0daa17a41c587dcac230e9cb01c6dd1c1957fe1f38ae4abe30854383867eabd7371cb2c55e782c21ec4b5985eb0a021dd415282af0b41576632e820b0cf15756b2a879cab9f18b40ac81870bd2491c85a84beab730c84008827d286a0e52996c35d2659568e87d8af2ab431e744be898717c620e4b06953b152643ac541558d82ba26b2ac4c0e12a69559e1fe967500ed559619083369b4f2b2454093f913f90ebe1d784bf135a018c6d35561a72648743329300aab7071c2095535863602bc1e182a707355336a9a8ac4a85314f400b832302c25a2c08a8b2f0ac602f298fc18524b9457e8af84dca16b18b4317801298734c7ca668811101a1e4c29e94290c52169c61190b52ab648fc61c555b8f2614f47e690b9126235faa9ec3b725192b6e1db8ae906122b6aa14d31f299a204429e85b10d32115c953953d0c5a4f140b085eb1a9250a2828c5b525c124c629e862d0e8212e4b0885eb0cbe5882494c9311f9a14f44948fd50cbe18b43a0961097db003c0098038830b072c0c081850ad124c603e905092533f3449489311faa05845f65553801e004c00d531f8f264c7c05c955b0b6a1efcaa98c23024e115c2c2555ba63e02e43c9853d2aa6169c61c95578cb24a9aaa9c5b1263e02e4a6688110f2614f487484572a7a4a9c2f6856b00fa508432c93c528565acc405554987ba4c0257cc65902a6057483d96f1064901c6a10840100e22be298fd4cd102218a431686992a792b4e2da853d24b2039c1b0931f0b6a0d8456980590f7d551e4c788c0aa7b14f42d890e908ae4a9c2f68d950a4a1232a9bc5b1181d54d652c8aa9151e54ceb7292d0aa5f5b6c8c854df9cba264c4cc88b71072537c6c14ed9952629745418ed91559279e4f385cf00ed54261849508aa334644b2955138b6a46a2a86c35f2bc954261aa8c1d274520062008801035e17acb3289acaa0f0edc8fb54df876e0caaa6cd211073129162d88a44a99b1e4ca63c699171d2fb63168bec9b3f3d9c5474ca582be0ffc317807b00fa24a40d38549063617946cf8dc9194947468e88a9ca987137c29254c1918633fa794cb171e5152f620381a6a97701ec03a8323034d379e6f387e4a95f4ba454154a5955250642bd41a7834e0e72a50caaf150a4ae452f50939546424c557549b84f61bdc36947b182c21ec45974d9f9e52367c793c0631e4d521e13b839a8f635a143d854859f4629caa41d24721a9244e35a89130fcd073e0e781b8a8ff004c0088766a8f32cbc2f19485007e00e46a484908b2717cc9ad8b170bea2bbc13d8592969f2d3c3c793dd0dfe12cc3ee95530bcd2d3e3c894c9169e1c043ee546da8a205645f586770fba11549ad54518bce367c26b9450a86f17ac0b0838f278a1e4258fc3ff07fa0f6c7ea8f9f18b64e4c58f921ca85f143493f85eb02c24f14a7c54298a121232a09ce59157534b65668ac514e22afcaae8d2d289550465668a8314e259fc184940b8446363258fc3b7163d4ffe92385a1064201da9f4c0130022003c00d9403127d3de61848f78a7a7196c32e8076a78b196c32e8078a75f3a2c9c7cae7089601e262ac32318a94e061f483090e17088c38542e584be0b9276aced50fd14dce99095a10bc94da63c392430bc94d962c38a84a6af1bc432c91c4a6432cbc13e82732b5a01da98dc65904f641ec36b529ba52a19dc26d8066a52f2b04a088a84a52b19ec15a8676a51b0c248fb500595aa057cae8939500e92b5603d807d20090e1610a834882f300ac2a18795014e18a40bc85ab070a1674235846915aa203440890b51afe0ff4ae8927f0ecd49f6b698348a16b01f459a83ff216a4efa8cdc54318fa26ec1c78beea0d327445038a37161935f627387108ecf00fc01d85a28e171c746c640a78e1605e430280a700561d9c9ab8d7d0d3e3ecc8cd90691dc33b8454a519b959a41a664989a51076267c5f18f07965258326e2d68f152535f605387670056) (q (ReplayFast.packedGroup 6 0xd3c2e893390be21964a40907b1fba1d0c2ea434f866e017429e834f2912479ca7684b32c4a019a2bbc69d1b7d0d3e31483370a7a479c05f85670b6630e41a74337866e18bc31686290c0a017461c8fcd19463a0485a800f2726240c46b85770be24ce42e8931a8aef01747e6879d130a30944bd8c5f15f614f42b391e70b6602fc90e8d6f1eaa468c29a84270aee118c0df8ae4866f18a402e8c390a7a17bc9cf91e90b660cdca7684b30cca522457795be8ccb02fc1a7c34f15222aac3328a5a869f1e744c28c252d56596c5268d3314f10cde19b892c80bb115c5f4834f00ba522429e80b916b21e1494d92952672178a5acc0b9291214f431c8b59267217b410a92950cfe196c02a95ea96b314f42f28b592ca1356e55f8f3d15892fa622b834f00ba30e429e85df0be24ce42f685ef01724a54326865d0cb6596404a8be913b228fc55e8ac315022b2454893a90e2a1b741d68993132a265c5b08cd312aa20ec135826d0d6a12642f5813d015a51cc2b585a51556421c6ad4be980ba177c2f69339069e02e494a865d0be214f432d96590f1a17bc61c8be90bd630b44d68d49091a01f490585b30ac6564a5f4c095252a1e1432680ad0ad616cc2d28be9042219fc36d8d1d0e2639743d0897d130625ec5f18c2b11ca2cec57d8dbb172a290c5418a9314ba2ab4b3a868b257214cc2319690985b142421b89ac96b34efc0d7880a9643018c257807502c5177e29e961d18590d3e02e8c390a7a177c22b959d29122c8457385e316b2126455e8ac326660d3c5644ae788ae0c6c99c85ed042a0f0c23b89ab15ce02bcadc80130ac64d0a5acc05d0bbe115cace831b0a7a178c2f291e702be2d6403283c313562b9cb314b5982be1d1425584db16b23956106923896b356b47e58077003651e432787150d3a38dcae04b218bde2fac96c49ab87fa57ea35cd3211355177e02e8c390a7a115c2ef93390bde1ae455e8ac315921b74418864f0e2a264c4ca8cd312aa512c35a8a6f09321a742f5929502c24cca35cc05d08ae177c99c853d164215ac35c8ae702c2036c2f58d490a121234247869d00911ae622b853d164215ac05f805d0bbe1ae42f687b116b21b6c92a83091a6e197432d93429a6f19f40fa8bba9a47004c9a14b2180ba115c2ef85ef267230e46918ae716b22c8436d87850f12311c33e869d13220acc7bb83949a4716942d9801528512b9e03f8457278a2b9c94a820b04ee0c849f94b5980ba115c2ef8ccb0d712c8668e8c9927191ae62f7933908ae2afc562864f0e2a1ae471b8a708d73084434e92950cfe197432d8055055616844b845df8a7a17945978159236111de1ff815f22a1071640d880880bb30e4302862908ae11dc55e8ac300ba2a440e2958b14b6177c99c85ef042a2b2436e86b92666371c1cf81c921421f2a35ccaab252a1a7418880ff14de512c11191da8bbf115ca448c39157a2b0c29e91e70b9e53a4a769333159212641a7d29b0dba1a7479e8a6f12a6334ca2541c5987211dc02e8a911d020aec5618a0f13b2181429e8a8106160d3c99c85ef051a2b241d685df14b636b40e28d368bbf115c2d9856b017e47da23dc6dd132a255479e434f8a7a115c8f38c39212216cc52d80bf2d1d017661c862908ee2aac5618e81157a115c1fe805d2b162d6418d8a5b23ce53a405f8ac90dba193c38a8d3310e62f8c4a886b704be348c1ca405d987211dc74083fd08ae14f402e959b06460d3c23d93a680bb30e423b8e8107fa2b0c55e84570a7a42448f394d90b6602fc82f825f14b617a424c85df0646491c1cf8715187218a455586050392468c439887512a2237449c805d0d75177e29e90910b66115c8f3905f0bd2126461c8a5b1d020ff4a6c825f017e18a45558ac3157a4844327871516421f7436d81c90d724ed48d1447788ae18142ef85ef08ee562c5ac8c2f8f3a25f45f18d9d2c192d662e985ed26720c6ca9a95890786491c2b18b5888ef177c99c828d0bde18bc316860508ee3954617800f05761e744be898517c620ec6dd8ac513ba284cb4f8a5c985f18bc3168629185e42d40088c5b003624fcb3e9602985f115c9e98c2f2529395623b85df0bde17b422b86290a7a16cc2b580db16b24f4c9538c2f8d3a2fa63ce897d17c636ecb434b598c5e18b485a8011268511de2ef85ef2672115c317862d0a7a2fa43d0897d17c62d641fe827318aa4e9c1a7c5d12672115c1fe93d32ade4a5423b834e97d3177c2f7862f0c5a1e844be8be308f62d6662d93e91fa911ee22b853d0b6615ac06d85d10c5e18a461c83fd27a655bc953834f0d3a11ec5f4931e8bbf115c314853d2122479c2d980bf1caa52242e794e90bbe53b45ac865d0cb625c4493801b2c2224fa5acc49908ae4a6c34e94cd185e1e94a20864f0dba5a4a2efc53d1caa0c6c31494e9212216cc22b85cf2912479c05f862f0c5a2dcc1fe93d31dde177c1cb839d06822d6433e4b73a7262dcc90e4eef86361e8477796b4985f30bcb354eef8f4225f44c28be3184a59ac777965315513bbe1fe8eef073e56e41ca807704be0d3c22d93caa9d318a429e90910b66115c2e7948923ce02fc317862d29d22fac9e99561a5b2558272ac45723ce14f484885b320be17a424c8e552caa5974b5996bb0dba1e743279692acab14f422b91e7212216cc82f85e92caa) (ReplayFast.packedGroup 6 0x391c4be895118563fbc38a820f0eb6452c79e82f30a3a2112107c6db0dbe1b843ee8ce9073e0074698420b8eb61adc104c2e705c9071681a8121ad2a2c22084cb170ba62d32039c78f0bba2d5ca1d405d838a4ce402e81210e6e17c478290392bba083c10595c51cee14f40398109041201d4a75831f01c202f40d9880b0f0a0f5c36980911b8d0826084805d02421cdc61c8695038a4ce42f88f05066e083c73b95272b490426039805d02421cdc34a81c5267217c478283372072577410795c51cee43145f4820917da00fc2b28563092501ce0e2933900ba048439b85f11e0a40e4aee820f041630e434a95c51cee14f417c843f00ea53ac03981090f2e1694087859c80e701cc40583db0352381423b8dbe80e72a443c4807307ba36fa084c10910160f6c0d48e0508ee378476c44778b66036c49441098f0a1e24369823501220a943cf897d17c601cc1b482552c9101ce0848072887f048461c805d0d2a082c10781c505f239dc39b93390be23c1419b90392c42569219bc521097243d217cd33900ba1cdc2f88f05207239dc61c89312c76431413d87850f1a01bc5f686d5101617647bb839b05fa561412b41c58a7a0484105805d0e6e58b41078aed002230e4ad28e770f4225f45f196410a7a0714b0481210416017439b962d041e3c8c576801124de35fc01f8b9b0bca57149bb815916b202fc10441c58a7a0484576820f0416017439b962d1faa39dc62d8c392b4a179409e87a112fa23340e293012a92508a0e2c53d02422bb461c820f0416017439b962d2b4a39dc62d8fd5076e3c8c9378011061235fc3d0897d18560cb405f832b03ea00e403786950bca58ec0ac8785066e202c0e28f76841f017409095c505f217c432c820e85f3115c0908fcd00f614f4b26820b8c5e18b43028c390a7a082c17c8e811afe00445f68d9d243a039c2d9818502650be6090805d08ee0484105805d0d2a571439b82f9087e115ca4442f98a7a082cb04862902420174ae287370fe23cc4332844900ee0c7c070856905f2055c6d642f99e0a019c17c8f568ccb14f47988fcd0c5215b44f3966929d911de99c85d128dd10fe782806705f21dca107cf052a55082e22b805d02421cdca40961f041618a461c853d0cca15b2105c62f0c5a181461c805d0d2a048473b8a3d1f9a328c5f490b517da00fc3d084910926261428b85b3107633cc90e412188ae0482104cc3906364934057953508ee0d14107820902c2072c1b58039007647f2090c121267217c4105805d0d2a314c5b9412188ae14f41059609024217942f1805d0d2a173ca4491e71f8202fc21f873f0e7a2d6494d865d0cb62c84af1443f841614f4a4481210bc6017434a843f2cf2202c3c2929a887f082c7e094890b9e14f409085e50bc6017434a815f25364f1432e865b27a636545f68d392bc5082e22b820b087e048402e86950a7a2b9c2f893390bda314caec92950cfe196c15696591dde1cf429087749ddf5634a6b4dbf95022a445648a5b293a00a48754da7985a17aa105c1211872017434a853d2d12177c33f8c47267217b415382110566082c3c6865b2bce0e541ed9582887f30e402e8e7702421a5429e807f00f62b9c2f893391b4e10fc00b9425135a50ac19b8c530cfe07d4108904f29be54ea19bc1cb0b660cda21fcda715ce17b42f8807b00fe048402e86950a7a37d425f843f2535369e02e8ae72672048439f869507fa202c3c2929495cf04842ef434f808e095a090c4570242017434a834f063e173c07093391b762dca1a7cc390242017434a862d0c5e003c39f8017002a181473b8ae70be24ce4ab38c5305f21dd428b834f1b4d2b9e02e86950e7e005c00a853d15ce479c06f94ed18a612fc33f80650a464df410b4dad9e8202f26d3ca81152236b45644ae7802e017473b816120360c8c1fe83971e4e12fa090c457024218bc316805d29122b9c85a8011007e2fb434a84910a4657c40334b73842a19fa573c121291201749e98c531c81048622b8120925304d48fe804706cd0486317862d0c0a017461c81211d0242d4008803f17da1a542488517069f1e847d48984824318b402e853d0d2a4f4c9538c470cf62fe494a85b30db6314c99c91e720be48442f484bf0032085c99c853d23ce02fc61c805d1cee18a40908e5d1b4e59743d08e0d130a0e9c61296aa8243017417d905f017e30e473b86290a7a0ff4ae7839906d20c1c16c81211b4d0cdea8083670269017622b805c838b0da412c416380ce55640b1405d80ba0cdc1a793390bde071457380e116e624a26ddc05526612dce29e8fcd12624352573c1c500ba0cdc1a7933915ce24a20e2c337069e2dcc02e85ef267207144948be99262431400741c580ba0cdc1a793390a7a2fa49d385a5038a24a605c9622838b30e402e8337069e2dcc99c828d0bde24c465190c5243a24a4ad28c5b00264e4c3d0830911ae00bc00d80ff12fa25ec4c28be315f620ec77d8b2d22620f6c84381c5113e1c4c8e14be9866e0d3c5b9805d0bde17b429e85b317d202e4aab4d2380fa12e46fa4be980ba24c465190c51a452dce02e8743290117561b48254869f0cdc02e853d15da49bc2f185e509660d3cb0494890b9e3f048f38067017e17545ac965100ea08247ee4b599872057c5b995a48bab01ec7e68162869f177c19bc05d066e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34fc7b383551fde08a449889e3919629e2498c31107ba0e846e7832d1896464c04b904d1e5e1c7c3444929a81a2704544857b0afa040c0828a210ca60c4c6b0484580e63f34314805d011a0aec30287f1952e2a74543848b93f628ac4e283dd06221e944bd8afb18be3d9c1aa82290206041451090fb0af61c7c29992fc85831d0c4078e00838b2af45648a9f15562b0c4188be3024104265d88bf70a52193c0e2407380ba05e4039862900ba1a54084808d058219a402e8a97151211fc53c8e5d07421e841ee911712fa25ec57f8a5318562bec245804719da486c17d9152858318a402e8109011a18142dd87f1058221143ce832712fa25ec4c285d910763e644948a8d157e34f4659492988c62ec45fb803717c60aec3278d411af21f24b3389119fde3aec42883b919d121164e28a2b13f62a6c7598a8715421e841d3897d12f630645f188cd18be3a948c886e50dc633a41be88e50af60c6418b86c886fb21ec3c085351a6209b41be42c180ba1fc43148109011a01cc3a78605058214a43d0897d12f62f8c4228a8d147229f2422c64f2a7659923f8c05d0c0a01cc39f86290d2a042404683d7901e1e844c2883b1fe23f9a084c62900e61a5402e82bb0c0a04244228abd153e2b2432787f107ae2a023f8caab147e276464a8993132e3234145883b0fe2228a422c07302121a543148845155a33941eb8a78908b01cc34a884507af0f5c317862d27a62fe4835968520b521163d0805d0c0a01cc3a78109058214a415d897d12f626145d88c5f1076228c81a91051f3235e432086452cce13bc28f819315e11fc6187830d15e90b064e28a2b13f62a6c7598a7715420edc3d08e0d12fa25ec4c38c190dca1b8c6158c5f10723a94416884d19d2219445882c11b4215ec187830d0d93118458342c18f0214d4698832b065a07dc06a81c9058119a65e096428ccb193c659410987fa04249a545dd99ae2a1a2ecc97d12f62f8c62f88a32c850f5e39f83fd02c2315460582d1249a148c3ba805509b6406a039c05d02f201ca059ce6b149501ce314805d07ae02341fe8073153e2aac5618abd016618bc302812117c611dc3f8930b10622b2223bc31b0f2211dc99943d78c5202cc02e860507ae2a5c5538aa9268e1e744c18b3b1bc61e744c2883b13062cec4be8bb113fe27241178ecf042610fc34e85510886599c20e867b1f1202549e9456390622ab221fc52d20f223cc941846487af02cc193805d057618141eb8a9b0f3a281c51b852912f6261462f883b0afa228c7f78463087d0f5e31480b3064e017415d860507ae2a7451d8a0b28321e74327898312f6261459d8c5f10762e342be88a31fde10fe230879d130a20ec4bd8c5f1ade04140818ae110c223ac0698cb52cce111a1ebc64f07ae18143ce897b18be261441d8f99087d122623087150a521e744bd8c5f220a25f45d88bf71306391c4728319062e2c1c510885f11d203f406993f7196911de0b08c5517fa4bca21fc8a30a5215f44be8bb117ee260c59d81c487af017430287152b46118c230879d145627144c1897b16762bec62f8b0905ca28ac4e283378a6a1e04aff93d885f3543c54741c5971a0712107cb8d1dad07162308ed68167017431480b3157a2a0404683fd15861c54327805d153e18143148aab243e14a451f8a0f13b20aec712846102422ec45f1895128062b2498587f5038a15f449089251c8e2cec4a48b0904320cdc105c46108c614a48a182291a0223a451093f7208d07165d887150a52193c712846108c628fc50789d905762d040828b0915c2334c4758965025f4fdc6bc41218e2a14a43278e2508c2118c51f89d91e3502ce0598abb14fe1e844be83090c52193c02e941911c902ce02e86050c5202cc090812f139228bc4ff8aa7151229e43ce864f07423d4c4be897b130a429c297852d185620ec5568fef27a2190434e851d211e122a097c0b300ba18a409085290c0a1e744be898312f626145d88b3b18be20ec5fb88a3220a3e6457d812f2d322a32097c60518be0712090ca9714ee1b2454340b380ba18a4302879d130625ec4c28b3b18be20ec7cc80b314ee29f44de8d7514f2477c87d941d08c619a2059c05d0c0a18a43ce898510763e644bd8c5f15f625f415d80b3153627445038aa7114640d4090877f0d0a0d4c6808103091104863148aa700ba2a6c18489e281671814314879d130a20ec7cc8c2513062cec723897d12a230ac5f18bb107fa01cc1078121139227fc9a3864f1612378c7f79403155a042498587f50fe249fc10583d71a36294c0599283087d02ce22d879d13062cec4be8bb107fa106c17c80770166244405a93e7073e08bc8968bcb0d3a011c09781f505a510fe23288f311d64fdc2a843d78f3a25f461589511306391c3278985107618147f78109041601cc93f8bb101ea0be494183d685f3106c20e82f887af0aec23288f311ee08a442d81011a15082e10c820b0db61b7c37087dd19d20e7c00e900c8243083c3ce897d176225ec62f8605206a228c5fb898510763e644c18b3b02410cde187830d04162c1c36f8fae85f301dc2ab816106462b7a107c05d0c0a1e744c2883b1f3225ec62f8983167625f45f183fd0c5216ec4e289fb152e500c38a8b091bc6118c55091df0212083c172cb410af9083e3ce898316761c548ef89851076) (ReplayFast.packedGroup 6 0x25ec7238c5f0d721c243078ae11a820ba630786510ca6342c081937b0d02176a0a5c05d009600f42b890970576052c174879d12fa2f8c93488971519052e55f8ac502962a4a084cabf0c9e5a6a01ec05d009601fc0398fcd07fa042439f869510161e143c389e3147219dc73e84e3007928e6629870502b24da24f1c07f26e6178c0ac8e7d253524c63d08985107625f45f18bb1108a35843078613062a0c4c5708d0b0f924a6422283b9120d04260258fcd12621e744be8be300e60ff415d881b100e20243c4871305ba0e541cf81092929270e2ed82e482131e744c18b3b12fa2f8c8ef897b18be14a43278b8d0d1204243e48ac4821314a43ce897b18be44144be89831676391c7d285db021215f2498c04b00e60ff4ae88fcd00ba0aec5508eb327a60c1439f869510161e241eb448996ca084403343d78f4225ec62f8afb13062cec4be8be3145627141eb8a770912239418983150d72288445dcd87110b0d3434646b98c26475a244ca2b138a14cca70957d066e4cb4231915d14a10f5e1db8ae91c1e2f2a182ca9b199a2a72025c0730096048639f869513c5012e2b8805d00e6012c05c808d041e0484174ca8f0f3a2aec327805d2a1e25f2107c07b00fe1d0c32c86f91e1a53cca7e93972a5a50ec442412180ba15c41eb804b011a01cc05c82bb0f3a25f44bd8c2b15f604840a5820f03ea54741099024841f0f5c0398dfd1175052e294879d12f6317c88289851076260c59d8e470c9e1c547a98de3171a477c7d285db0afa3fbc244412180ba15c41eb8529011a1e744bd8c5f220a25f45d88bf713062cec72382bb144e2a343278715171a477c2ed820f0af902a65fb893115c1012e1eb807300962b0c0f182dd07fa31549e980a91f9a2af415d807f0242184c4f38a6f02962514a25414b950229bc50789d90a522ec4615956905ea1c54184944b1362334c44f96a682430ff462a93d301522a047e68abd141e276415d807f0242487c61589e714de052c184944b1362252c44f8fa88297270c68040a986360f1c35c404b87fa01cc0f182dd18aa4f4c762871307ae3f341b68529057601fc2dd879d12fa260c4bd898717622cec62f8bf7220a0c148ef804b14762aec53f86130c1e193ca0e82e910961a24440857913ce052c0548a1d14d9012e294879d12f6317c882897d17622fdc4c18b3b1c8e30ac1fe8ec51f9a0aec7d28a3914fa184c30782e914fa012c76783b3209928e63ce89831c8e3e9459d91df0a5225ec62f91050576193c5c685db8c26216c47793f725210c161eb85290f3a25ec62f897d17622fdc4c2883b15f6260c59d83fd00e6078c16e8ec50e263f3415d857d0af63e6418282e528390c1653e8d011d9e542a0f1d30b07fa3f3403f880b0f0a1e1c3c487b10d721f541e587d307924c84ab193150cfa01dc0f185db040e0c12025cafb009629f21ebc073147202e41eb873f13c7203c4f191d905aa1dcc8728b6c87af017451c807301720f5c3078a9f15ce01745438d47105629dc0fa8f5095cf017454e8a9f150e27ec51589c515361c5456fc7a5130625ec59d8afb23be4bf251ec80910161e143c390da9473017454f80731f9a3acc51c46b98d7226ac58b4a3980ba3f3454d83fd13c62a7438a807f0f3a260c59d868b14720b7462a93d313ce55f251cc3fd1f9a01fc02e880b2afa1e144f3c69d22aa51b21ebc9e700ba2a7c2b882bb0fe201cc05c873f07ad279e02e8a9f00e60ff44f18a9d1f9a2a6c38a95a307fa278c54e8a2b138a2a7c3ce898312f62cec57d8c5f16120b962308463066e0b924f1c73f101e2022498d17f0c590dde1d18411051e0dda317c84b10ca1e844be8c2b176201444b6907101a6074c676462dab86211c58583a3082118a62a484371be901ce02e81790c5e18b403990b50c524e4c3028e81122301746e58011001e00fc48188d7005e14a401c87a112da25f44c1897b130a2ec459d8c5f107635e4451909f0c823aec221901d2cce118c28b84910d2a006c7c48447044e3fb2422c5291b3a33943d0896d12fa25ec4c28c1917622f8c62f883b1d4a35e43e4909f0c82034c26683b91f351c2652189dd15260c443ce82c18a5225f44bd88e518be194c4518709206901ce02e86050c5201cc7e6808d058221142dd86a7122219a43a782bb1262176401b846308c21e744be897b130a2ec457d883b17ee3e6497e45d98bb21e72498c9f7144e1e844be89850bb22ec441d84631af23aec320885b2cce35aa488ca9715422a1c1d383dd0f420c44aca897d12f6261c5f188cd15f6317c41c90d106f20dec7b381d921162dea422c2bb0fe21e744be897b130a17645d88be315f620ec01b964308c611845fb8f9925fa2fdc5478a931fde35e475d86412cce227c48890f2858301cc422933b058121160398659108924a637c95a710552116422893100ba181431482bb00e63f34046879d12f6317c4c2883b1f3224a457d89e313aa279c55449e380ba181431482bb00e63f34046879d12f6317c4c2883b1f3224a457d8a3907ba3d9ca92868513c61a749e84a3980ba181431482bb00e63f34046879d12f6317c4c2883b1f3224a457d897d17622fdc4f3c0372d3124c602e86050c520aec0398fcd011a1e744bd8c5f130a20ec7cc8929130e20e457d8983167625f461594a5114627244ff83dd0622)) (q (ReplayFast.packedGroup 6 0x52c76791df00d608ac1f28dea80d714a44bd8c5f0d72260c723897d146e281c4e88ae110aa342c516806b1365052e02e8a9b0a521e844bd8c5f0d7225f45d88a37140e27443a780730e261c845708861029635d42f383db0c521a1c341857f069a23920a5c7a11306391c1848d6100d70ba4160404b8e9e0174025806b152e052c544406b80d60484245c79d1306391c38a8fa50a52193c4bd8c5f16762e348ef8b0912fa2ec45fb822b1682176c81a406b938a28ac4fd8a870e2a2b7c035860f0915012e3a7805d007a01cc02589c9145e2a5c9a3879d0c9e260c4c28e37167630945338b090456270c27586a914f20c6c1e3821314320d0c05f835d14a6072408f80fb267a25b2354c74f268e017454b879d1306391c1058b3b1d9e25f461589ff145e27241848fc50d5241324e1c74905aa4e4a354c79d130a20ec4bd8afb03820f9c67f81a10c89082e17986e10eb5012e105805d0f4a260c4c28b3b184a012c090805d194e1e944c18b3b12f6317c4c28c25009614a457d8e470c9e2e344e146298f4a25f45d88987107245fc294897b15f60d4c1ac831501fe034c4b645e797fa202c0ac878517d64b6486689e880970f1c18d8b092afa084c02543698d52202c2868369162e35e45918443285d0da659785e7278a18a2105c0730f42260c59d897b15f60da462f825b12fa2ec45fb8e47007a082c27589c38e2a3e946f191df161208ac4e149e3a2fe3e945fb85290d720c2490d88a923261b7c585884700a62b843af841711de089431f8d21203a4fda4ebd1df15ca2c22498cfa517ee14a435c83e515c222a436f8faa91533e945fb875b0eb2465442346a98f0e1e1434e9155165e1794314d3af02b22faa2ecc6a91ac1082e5fb85290e9e1d2416a8011001e004c7ea890306121c543278de323be2c245c6822b041515ce1848d6086d34c2c02e89c5145629dc38a8de323be512c58483091a02118ca8a8a6515ca0f6c34e809523da279c9c793af06422fac3e98159072d082e5a0820a85ab057c1ff880b0f0e4da42f985e484eb07d411e425b806e00cc4eb89fe83c721445838103235504ae30788a281530c441ee85291df2323c054412987ba2a32090c03700664dec4ff407187fe50d4aa9404b94320d0c05f835d1a66294201ec05d02f2012c0908ac900e600f473f81e307fa2a4444b8999107226345cc899311860e9c1718d1d15560f6c188837b25a204f452d90010a8617ac1fe8a9100f630b45cd8599017234fc094812b00e229ba0f1c80710161cfc40d4121807a012c55581210e8659cc32c86f92735048602581e315220f74188807302422b0c01e8aab0a86017454f8e7f00f601fc55e80b90c9e1c5410783af135a2e6c2ce845b08e216b452d89f515024ee4999815717d619fc1098c3714dd083e00b952883c7012c039803d1cfe3f34555854300fe1ec403d927f2a5225a2025c1e304b61d0c01e804b041e19a4800967284b701cc0f18743041e012c01e8d1d0f2e19a20f1c79d03c6012c03980b90e7e017401e820f0cd259cc16a85bb07b610fc15d827512fa2f8c16f897b15f6225c05c87970a86413c188835501ea2e6c2ce84790b5a096c12b821306d109d64c2883b12f62bec4be895117c627044fb8a2715262a3494c87c50c9e26cc36d86e30dca1dd4416884d19d2145c43788a50c9619040e081c910a2041c39484f704ea0d6221fc9c514562a845438a9b074e1e84188897d12f6565470688cd15f61b8c37290c306f50dde5498a8d199a2a3a107c04b00e604840f180b9041d078e039807f0096078c3cb8543057601ec02e843f153a282c4ea8a8f15760f7432783110f3a2bfc4be897b130e23344728afb1072367c1aa822901ea40345cd859d115a15cc4d6813d0b5a0ddc52c82f720cd10fe02581e300e602e43cb854300ba10fc54d8a8d06221e741ee8aff12f6261c5358afb10720d4c1aa821901ea2e6c2ce85ad08f2295c33389f5082e29f4173821304ad10fe3ce843f03c515ce00b8628887f01cc4c18b3b0f2e150c03d807f1bc6116c5cd9425262d078e025803d15122a9c554805d152e052e3ce89831676378c4c2883b12fa193c9a383111d9e23944e489ff20f223cc2b9843e809700f403d807f00e63f341fe804b02961cfc34a880b2ce61e143c38aad0f4225f46728be314f21f243e2906b073e1b6c33b89e32b72138c82d414b80960ff47e6803d00e62c3c5538aa90f3a2f942b1404b80e63f3403d807f0096150c3cb87b124fe54a403b404b80e600f409087a113062cec1fe8fcd00fe2a9c9a3822f00960b7462a93d313cd012e09081e2807b0aec039805d0b7615c4025803d011a2a7c5648fcd07fa052c39f869510161e143c38a390cf2278c45486771b922a0427181c5841a416a0a5cac9157a28fc5078571158607149fa88310dba183c309899510b6255448091dd1e7900f602e804b00e616ec01e80b9212e052c2ec8e450e9e0aec4e089f7144e1e844be8bb11af2110c49882b1151924c632789308bb314a42b882bb148627745098a9306220f743d0897d12f6261c5d888cd15f6317c41c8d2b1d220d5435c917f0452040c51085d90c1e2144425862f110233a4340d0c106ed052e02e8073009600f484b80b90296196434087098f3a0a244be46818a5215c415d8ac514862774509879d1306) (ReplayFast.packedGroup 6 0x1cc02581e3057a4c2c32c87f705f3164c5a742bd80e6012c0f1880b0cb21be498986d32ba633d20f1c7870f1224b4a6487f31e01071625c8b63288e5124a6487d104f61b52084c84919d220940f181032261012e02e8109153e01cc01e804b15560af448e812b157a193c0468945126e2b2451f8a0f13b216ec17c8a81060a264c4ca86cf12aa35e4221837d15861a541bb906b0cee19ec38281c486ef01743c5837726650df636e8f8c860b4a645ce837c85f33254184828b13250af65648abd00ba2a7c5d88be31ac635e464a87c90f8a225c41880bf08862a041cf86db15222b0c18d834907ae083410a95a5288e56c49998d348213017402585bb02120c1434a82f90cd20fdca6a8669087e0af41fb43f5842619fa15ec7a1057a25f41fa89f6887f2a1c1ee843e87ef2a8454983f7157d0be602e804b02120c1434a803d0fc216ec17c89c9145e27fc54b8aad154e1e84327897d12f626144c38ce517c626cc57d883b107229e43e492990f8a0c6c1cf83b90db61b8c424805319d221b449983d7272613ac39e847f10a218941f2822b1b3a158e083835888ff070467c90210c950f5e0af83ff072d0dde32e966e85f301740258109060a1a541bb852900ba0c143f085bb0f4225f44bd89851762317c41d825b07ae35e435c95b7057a04ac294896d017e1e844be8bb117ee261c41c897b15f6260c59d8e0714fa0be41f2822b22fe0d641a980ff02061dfc18980d30d1a1b2442f42f995c2215442d88eb12be1cd48ef8ecf145a20940818357088e088c2628a6b042602ba15ec7a1130a20ecadb852912da25ec62f86b912fa2ec46bc8bf7130e20e45f187c9253233943e283b90dc6211442480531616183c431890115c247741f282f9057a193414443d7957e11fc1eb448b8f4225f45d88987107245fc4bd8c5f0a521ae40958ae110c2122a23fc7a112f6317c2948a4304b625f45d8807308fe0f6c6b187a112fa2ec44c3883922fe25ec62f812b0a521ae44c18b3b173a2b84430864f09171e844be8bb117ee25ec62f85291ac226cc18983091442229a23fc73d2ba2202c9e28a390cee110c62e43d7807a01cc02e8c5b194a057c1ff83210cba0e741cb945103ca062c5b243778d2a0174759837709d62a6c55087a113062cec5ce8985107625f45f189fb14562714aca837d8f921f1475d83b91cf10dde02e8a9b15421e844c18b3b173a00f40398f9f1b96574465291ed06420f5a182ca9d1476282c4ea8aa915762b14327879d108a35844be898312f6183c309831506262ec45f18b3b15f61f2494c87c5077241c4371884904560f94395837c857b261c41c897d12a226cc35f80d3057a419a17cc5d905860c54af7841682130174025874f05f20ddc722810885f3012c3ce897d17c60be42b18aa685f30174025879d130e20e44c2883b12f6317c57d89831676391c4be8be317621d3c40d82f902422fdc2458a37157e51140958ebb08860c141ed917f23aa0da4390885520d21114b1e4369a3be41b4b1f4305957e017401e80732ba2201c40487850f0e1d2428694f90bc637246be867d041a55ea17cc305154108165cf8748825f0a9c143404b80ba012c046812f2ce22b0a0a5cea9221d04be039803d00960174046874f00d613ac5558a9f0a522af451f8a0f13b204bc460891d128a258c35c944b14de052c54083c706361c546f18b9d1d9e477c17c8a2102d2025418a93eb27b20814b09414b957a017454f85290d7201cc01e874f00d613ac51f8a0f13b20c240a58919117a3f1417cc71504162e7444f8ae10eb21b7c585414b89d614a4ab483090d721c544988368825f13ac03e805d011a2aac5d8814b05f2323449c8ebb025d0be602e8a9f0a521ae4097c71500ba2a7c51f8a0f05f223147238b3b173a477c42a88ed025d11de109835d06850be6540874f06da017454f8a3f141e27643e1807305f20f6c23b816917d6358c96c80bf162e085450c44778e2a0da418a831313ae2534669883912ca082c45490710dbe0bbc46a841086d31c549ec8353000600148ef822b20e2334c4b2820a85f34c2c02e8a9f17fa179c0ac87ef17d611dc2eb92d882972ec438a8aab00ba2a7c51f89d9029624844928b3b1292378c5ce8ecf1a0242aa0a5caab00ba2a7c2948bb12ad213ac38a808d147e283c4ec80730d72052c53788c906d20f6c17c88c51c8e2cec10588a9173a227c36f8bf085f30c246158bb10e2a4f648ef894d19a620e44b289e28297088ca258b3d0a5255a438a8b092436334c4b2893080d71d2416a95a4809700f4039804b00d6052c55d406b809600f4039806b1552052e34a96710c5101ae025814b00d6193c02e87a112fa0be423f8e5d1ac118a6a4c847f101e359c3c2878b173e200440143f78c9e262a0a5c04b029601aa1bec6910e4a0d4a0a5c7a113062cec5ce96710a521e844bd8c5f0d7225f45d88bf713062cec3278a3b28b20c541898a21110a15fa035c05d0b7627144fd8eb3153a11fc53b87a1061225f44bd89871856233457d88392ce22a1c1ee8f671a7e58041d083f7232657b411582f706fa22b2025c05d00962a6c4e88a07146e2a9c29487a112fa25ec4c38bb115f6317c41c86b9025601ac546831107ba2b7c6958f6725fa3be48bf80a9000618ba095c463025501ae02e8a9b0f4225ec57d89831676))) (q (q (ReplayFast.packedGroup 6 0x1ae4557442d832a064c1aa43af8dee28043b94305842a19e216ac01328990afe179829f0eb50176944805c840b25bcafc41cf84222d9202ec7a112f6317c57d8983167625f45f1805c838b1b8c37288488153004c0078011127d017687c8be3253214a4424805d145a1dfc23088ba811b1c548a54073820a0d62038c20d067101762948d610ca2194c08480692c5100f602e8179007901ae5508a87153a4b74532404ba95a45b201ec04b00e601c4054806b007a1e5c2a1805d00fa26ec3a084b917de2bb469181571b92180c15f92f4807b00f404695a500e22b240358a9100961e5c2a18073112e2664174883925a2296a0aecfbf01a502a6035804b00e60574054414b88f620c2054c04b007a0234ad28071159201ac54880a9173604349608a5a815302340358a910622012c03980711592150c44b83a707ba26345cc837b027a369a038c06b00e601c416a807100d60234025803d00e62a4405c95a500ba2a7c3cb854307ba351c54082e913ea296a038c06b009601cc0ae808d00961e5c01e80732b4a0c14038406b811a012c3cb803d00e601ac05483af2c8d02a6035804b0f2e150c03980a900fa11ac1079317002a073a054c08d0096150c01e807300ba0814ad2406b811a017454f804b0f2e150c01e8073038a49fc03580a9173603d40a584ab096a14349ad95e3015659cc2d0816102160f6c1438a5b2a6a2a0467f8d171a35052e2a18797015201f42f58161262d01ae025879700e600f4046814b038a01aa0a5c80f02950fde0af89ac86d31c1c3ba410f967656a2046c073009602340ae810f011a012c3cb807306d20ebe3a08dd71a390da602580730f2e043c04683692ce6201c39e881a86d31e5c2a18073286e49fc25a81cf807a01cc02e8079165e372414395b11e521682087c08d00961e5c039815d2336043a0aed30f19cd043e046804b0f2e01cc5a3807d0a8600f402e930b24fe02a45cd859901ea083c2d693170156023c6608b2f0bd63ae40d38b170be61f5424c864d07b654d42d087a104be25f44bd898512a22bec612955f19fe5ac2054c7970a86144428494372ce50236046865900e600f402585430f2e0be405490c501020f6ca2981b317364ee417495a081530234039803d0096150c3cb82f9015202e408781b323fe2e6c2ce8b1708e2588a087c073007a012c04680a90172150c3cb82f92ce6201c0ae86591056232c33b8eb905d2112c22a81e72d421d9c57c85f5021e073a15ec3dd05790ba6086918c82bb1b0c830408d809601cc01e85430f2e0be41829673100e1d243b482e9017202340ae930d179a53dc07a810d0f4212444be898500822f8c6128cef2c190576039804b007a150c3cb82f9060a023440396730e920ba43b180b908d20ebc4d6859d02ba11c401f867f0f4218e4103964a860b150c0d981af1b4e2e6a17cc00f28fd02a63cb854329921c0413d83c90b422c140548ec90ecd0ba602587970a8600f4039805d0f6202a4046947f040b057c6528019135902a63cb83ff286a004c3b3408d80961e5c01e807300e30814b39404b80ba01c4046804b0cb20174054807100e616ec334909701721c2454985290f4225f44bd89871762233457d8c5f10722fdc12d812b0d720c441ee8e912b8645fc1aa822b04522b84081887d0d0241c2054c073009601c405482d58e8212e4a108a3c857b29dc8758a50815302a40388a89009601cc32c87a112fa30ac05c88cb105629e408bc1f519d902a602580732cee01c402e803d057a1c4c05c86590df220ac33b80910886112c3d086d7015225f44c1818f17622cec6bc8ecf022d0af6038804b007a01cc05c86590ff5078e31f875e822f12644e28a2b150e0f7418887a512fa25ec57d8f6706aa08ac08187f11442183c2ba95150ca210b42218fba815355249808dcb001e004418885290036235c01789030f3a25f44bd898717622bec62f883922fe34ac748835502561ae4115810315be18bc0544071809600f4039805d00e20714b23874109722d8ca2394490bd637240ac816100ce045c4b441c583c60714ad28ad507fe0be416a4071809600f4039805d057a01c43b5874109722d8ca2394490bd637240ac816100ce25d408bc65f27ad01c60258073060a045c3c287870ffa01c425c94cf0db101c618283ff07b6017415e803d00963e7c62d800f00260044294891111ae00bc48183f70f42184c307807112fa260c4bd898712da2ec47238b3b15f620e4948917f23aa0da43908ae105d2122a08bc2bd009601cc21f8741097234745b19447022e17ac3c681611f0d10fe18283ff07b6017415e8073007a012c7cf8c5b001e004c00888d7005e240c3d0891112fa260c4bd89870c1e2ec47238b3b15f620e46bc917f07ee3474038871323aa0da21fbc05d1f3e1e844be8bb11af20f5e221837d8d2a0ac2182c04b060a1e143c3878906fa1d0478f8aed00aa4f5cadd437d860a0af403995d10096401402e803d1b96316c009801111ae00bc481891106ee1c4c39b801b0f3a260c59d8ecf23be25f45d88d631c8e4a44949837d038e031c972437d8f3a260c59d91df1c8e25ec57d897d0c1e0da41f285da86ef401462d87890f0e1e14755827b26ea460c9eb8602860b0af4039804b0103202c0408806838b078c3a081c510050be60af939505f201d43658c54857b) (ReplayFast.packedGroup 6 0x3f523b5c53b1e85198e36489de881b230c46e8416837f0f6c90d40f98e063542075c457007e01d403c8077007203ac34a893f0e06124c248878b0b6216942d985232b4a4e4c90e80f9037e15b207cc5ef22e903ae03c807700ea115c4f3939301d617bc2fb8f952686181c2d885b32c6e5692075c0f90f16115c4f3803f00f200e4848856d0b6603ac29284910cc606fe3ee95bf242103ae05f807500f201dc031870d2ac203aa07cc07900ea01dc22b81bf01f2018c032870d108a19f434e86992b82085cad292d927be249a07cc1bf00f201d403b845713ce4e4c00d803f120600e446b8525268612442d885b30d3a569490e87fb2b823e5425e87a5130625ec59d8c5f22f62bf430c846101f203f450e8b0901521be433e840d20e906fe03c807500ee115c4f393930036240c46b802f0bde3a842fb8f95051a4a5438793430c0e1a6433e85b32b4a07d410a921d1faa30443d2893912fa260c4bd8645241a19046158b3b18be06fc28e876b22f6227c6748461044e2c1a4f3cfc10b4a17dc9a148b5930a20ec320864512fa234445a8ae10a3a21f44738f81094e171244ec06104f64c62413c7850dfa488a1bbc78706ee4ce49ba45d999f236c44c084188b43320c3de426f84de05e459e426f8bb22d643ca826f06be28f4a1e426f96b214ec3ca8a5d03922b341f48a4313ba2a0c4f391fb06120db440b874f0d263b041b282370b42230ca578cff045208ac07a8c230c0a329455f90df104e324c3278bd307660ed44d389511072105c17b88ad115e22741378b0a994b1a4c29d95568b431e5452e83e911ba26846a992a3200e0e7c55b8abf194a1682641cc830f7d3296202862b2009168629d8ca508d642e462d82810b423b1a652c5990b3e18ac313808f1afe330492345d996b2169c3ca8acd07d217641b294110d3e1efa2eccb590b4e1e5429d95750cb231f47ed85d9194711445044c558ad6138c74149e795060c244f34a418d4a1dbe2da804725c23b8c1b18787263e01f403d92570ede290494f825c96b32d645564c3fa44a0c445494c39a2c6311464a4c378c1632da618c0cd0aa930b63ca8dcc983b4c747ae4bf1842619d4024849697db1e243c380e9244d2fa62718349295a15942fe4af195122bc446189a118812f961888be51b5e299a5f2c3111b5e02ca5e6caaf14be39ac54a4bb79b7249048224bb5817e039c2aa8aa2975f128439486b4973714fc228856d00aa19f2465ca33007a291a375cbe3176214ac3e487c50aa20a840ba84d119d220b4029886511de256c5cd80d30652232c37588e49737000c22348cb97621544268907f11962c1a5c6c0030132552c88e84f7094d176629d8a050c721e44ab58f4308a2122c2ec4b7b89c618025b9c0610c012d665ac8a5c96db2abc49e8ad496b32b349fe8b59192521c65aa887096b326844618c8d1dce49ca5abca5115462a1c9a98a9896ab2e949514b4f85da105a5a6c9a1133e26944d386cf17c620ec41c8c6d25321f14322864b2b6e105c267829b0c16185430b8ce914064ab45344b3d94ba2b3455b81c90c1638649514b238c2231045c588a29643417401e87b0961f0e6c1ca81af241d2be61ed839515e92b7e54b8aa317b62a6478c8b8b0fcd1ec656f87b1152d2bd61f4915895e33d9ca55835895db28545524ae797b60d6256fc7b11d612b565948a5294930724528414f863e053ca35491b9236049251ec6a1175d275e18489d694732b34b3f87e494034544681839693d3324c1f494c11341279e5668a5d15062a4c4f190ec93cb2a1470d8acc93c723645d288dd1186324c8049326935b115c4d649c3a9a632a44d088c3138526b635289ad246e3a843e88bb493af0e846188cf092634d6c4988396938739749934933958e2a1454a91591a52307449949bb8642521a4d6c795148925d6551852b02f22ae24b4c8171f71257610a8066927f1c0c7204933874243aca4296e714bd24c61919564866707d4199492d916e30fc55149118926125c2818525197e137c3c590e88dd7195437548cb861a1bac464c65711c922ee95c8d171a65229e02a936a910b116c5244861836a18da422c06717d63ab2404c78d0f1e110231ecaad195e2ada31bc637007a18f2400c4e70bf91ff65618b0915791fee01e80268fe315543d8c52b0a522a923b4c6070ed11dae18790bc8ed325f44bd89851762317c41d8d7922f619042218fe28ec7026c0ba8b008e5f03a42d88457193a282410687258a7e15044ae470995723da4380c5311b21179e29885e68d931a642d89324827703a41b085b5266e04ea16bc6a90cee0b5c23e87708d5353c433b468184462d546a546698a562ae22c3c17906be2a142c3836315722a8c29587b90c5f2a141848a5f1546285c4f081c923f2458c56694b5176e24645d888130c1a22f441c8937158e3f146d88d071ad918a6352835f0e5d00ae0158819261500ae2b8802b0c2717bc307c53d21d1176e54a8a850ae20e841ee85da856b0c6c1a2924f01d20ad403345e78ae23da46c845dba942297c46188dd1aa517663c790888b270edc1f48c9523ea481c4cc4575807a2a2a25ac8c323e912ae29890ce816b1fd43fb81b88077390c2cf86310c6602d401d8d7f0e862792245c65920f619f410a820d26061364033447f8bde182c545447b808e1a74180443fa0ba)) (q (ReplayFast.packedGroup 6 0x170c21186532326132427b95e0832f0044009800f004e4e7401e8f950a56006cad282f91206235c4b687a112fa25ec5d88afb0aa2065c4938d3b06223d9c0d0809711ca108c3048ae4832f006cad287a1130e20e44bd8afb12fa30ac013939d007a3e54295896d017e0044009800f06ee25c417c836d0ece104c2088171032e111414b8dcf1faa48c41e386ae888b009c9ce803d1f2a14ac5d8855111a20be40098011001e240c46b802f10461114674884910f6214489d8ee9083e28b2411c027273a00f43048f948ecf0db400d95a50f42261c41c8027273a00f47ca852b12da02fc3b38027273a00f47ca852b003656944b681750f4225f44bd8afb06ee0be40098011001e240c46b802f09ee18242224767873e0be400983b305323f5491884170d5f513c0e4921c888b14ac5d8855111a2111426485cb227602640ce887f10fa20945708a2d044a0d4a27bc96d02ea1e844be8bb10aa225ec57d890311ae00bc46a8ce90612486c81888e503ba108c5834377804e4e7401e8f950a56006cad280130022003c48188d7005e1e744be8bb117c6234402d85512532225c3e287c905421344674884910f60f5489d841f09ee28b425386af11c90be6013939d007a3e5400d95a500260044007890311ae00bc1ed876718b61e744be8bb117c6234417c89730a561f2494c8ce52bb61f142a8839f07723f542688c0b19d20f941f3813d10a2447427b954a85f3006cad28027273a0ddc9c987970022004c007803f1afe0be23b3c027273a0ddc9c98797003656940088013001e00fc6bf876712e60be605d8bdd2c720be23b3c01b2b4a009c9ce954906ee4e4c1ed803d0ece1e844c38839130a20ec4be8c2b0026004400783090f2e235c0178fc51046102c20486450c9618142ec8b9f05a9208e013939d007a3e54295801b2b4a55241ed87670f4225f45d88551088630ac0088309065607d441188e3239a19f2471cbeb0e1e1be41e58edc90471e3434e867a86ef0f6c013939d007a004c008800f06ee25c441195490ecf3f54007876717fa1be40b2817f25b1208e1f283e7004e4e740098011001e0c2400d95a5007a3e54298890311ae00bc3d0897d12f6239457d8c5f0ca2194c30c8ae11a16040caf4476b80362d0cad24377aa920f6c1f283e706ed1d9e0098011001e3f5491881a702ca01841e28edc86ef006cad28027273a1e744bd8c5f12fa23445f1803d1f2a14c40088013001e240c46b802f0c32214464a8fd503960e7c1dc83bb181633a409e82858b96132c3e241cb80362f9cad24027803656943ce897b174a324c3b3837712f62e94389801b0fc2004c008800f007201bc30286110c161f8c9c989230396150c013840705f233ec3c2871d01520b5437986d10da612cc9ee828501220a9412b437792f62e94389801b2b4a1f840098011001e316c40a88230c0a184430593931246150c013840705f233ec3c2871d17ce02a416a83a7075e0ddc493476787d2006c5d495a483971e243c780130022003c62087e9272618143b341a584461f9c6c689a10efe49aa0b1c35706b20c541898c4282733c6430d8f7a8037058c0088013001e00fc01c869900361372078c6070e01006e00d803d0026004400780f127263e5430385b70b6244bc90e401b8022003c009816300364e7438e939d027203c49c981630022004c007803f007214a44b985b10d32137209cc0f1272618443f289a1191a03c49c981630022004c007803f00721a6426e85b71ade4872078c5ab01e20044009800f007e35fc2cd89e70f2a3d0c2a18f950ed625cc302878f00721ef44068c5b034a19140dd81c9027248720d2c939126e1b3c5f1805b0f92325405f839f068a3f52078c0110026003c01f8163007203c43d984dc81e30044009800f007e35fc2cd87951e861dac4b986050a4e03c48d4835f243a32dc7ea40f18022004c007803f1afe166c0b1801b0f2a3d0c2a1876b0c0a1e3c01c95c105ea2f4c4b88c111faa0d9407881330376238c0d240f181e206240c387da834b06ec0e581a519e2105c0c1916b124d3046008800f0026058c00d82f5007e35fc2cd87951e86150c3028c2d243a0724322894110724d8c20c83db2a920e7c5fe91cb0fb52f4e008800f0026058c00d82f50f2a3d0c01f8d7f0b36279c2a18f950ed625cc302890311ae00bc5e98fd5185a48740e48645127224dc4a086cf17c6234441c805b0f8a43e494c8897223a33e4061829b27592f4e17a83092d8e32541db83db07ce0f944c9899523ee201445b8e4701a21c4cb0d49e78022003c00987951e86150c01f8d7f0c76166a0b1c0130022003c0b1876b17a5058e0088013001e00fc01c869f272618dc61d85b126da124c9ce840708a63044491853d030a279c0b1945c93cf004c008800f007235fc2b291fd1ce648720b1c53d001e33242b4817b017e50ac0b195bd13ce316a608c0130022003c61d869f007200fc2d8936d273a125428b8c11272530ee9c980110026003c4b98529187616dc90e89cf273a00f45a58f9498770044009800f007e00e434f84950a2e05e47328f95273a304661d92a297a71a7c0088013001e00fc6bf85ab02f2166c732863a939f03fc94e89ce8ed71e543b54b4b8c0e364259ec52b16964a8a50ec3090f065ab445e84430cfe07d49af87d88ed7169c3b549e7aa7a) (q (ReplayFast.packedGroup 6 0x37e06f807492cf49bc5978074924f29cc69f8a949247114433d49078466583a2a4c5491789240e141960491c719646eb86f126ae526c36886d3001e4f54638854b165e53240c490d491af44443e248b58ca23fda0dfc1f3072a08640df48238a8214fc03a878b0f53115c2bb409381262b223d3c6790cee085422c80668ed71f1456640798a96152403a40778e2e2b0a03ac07500f201dc007415382a617a23b3cb21155e424c5928fe08e8f1974ab887468e032ab45298a7914ce325401489ae8bab2acc5548a7f14b22b1430381c91b1d0d3e1a785d48d5f0c44544466b8946170a2e7c52b1c71162e60b8b8b1e31155e6859079083a155a23dc35d08f5157e3198631001d13ee99c963089ef1e3c22893a6888b00cc01a92be88771a7462344238cb21be41f8c7d70cee138c65543ef94b23b8c53643779436287c7718a3e85f3462454e42b5a8422014289880684ef07340c6425989ca159a025c259009600540138813101a00e418d83c71bda09dc02482f906ee491c60582b50df219641f88c7d0f4e1ea41f743f181620d143d987b507df101c33b807d22bd0dde12c8277004e00e41e3831b1bda01240258155015a2fac1a292d90f661ed42fe84df09c6125a17cc039078e0c6c6f6804904ee09640258015004e1e542a3879118fa0ad40aa80ad17d60d1450c92d90f661ed433685fd09be125a15ac31b078e0e6ca58806105690b566308554856b019415585fd25b109de025802706360f1c2a080e11b8e0d1410a87b51d4215a212cc04b002e0054013880d02f214f416a8b2f2036173c2c58f3a8397295c3808ab08097009c18d83c700960d143da81ca8097012c96c86f9078e0c6c6f682590db6009c409880d00725b4c1cd8c0b04be0f6c13b8ac7158229ccaa28e5912ce28d213bd4d30fce267c4d189511c8e39647319412839700e41e3831b1bda012402592d9004e0d1450c87b30f56083433a866b03961e4421c849284b3012c96c8027078e2fac38680e9056a28643da86750add03b62b3856909ca1d12025c0271026203401c831b078e1f4416a933f00963a842fc950d0bee0a9c13b804906860d245f481cb0f6a1eac2af82590f2201f421d91ae8097012c0f282a7039603b40c483450cb61ecc3d5925b0ced03b60e580ed00ce0d1427187b324290b562f7817880730c6c1e3836124660d0c1a2817901c6036401c82a700ce0b543ec84e70fb50b5618d83c706c20d14071923302f2036401c834303ca0a9c406825900f60a1c57781cb0cbe019c03e8813096236f212cc31b02ca491c2038c0a839701e403b8075003500e618d83c7007100fe02392cc80733084762402f9ec21372013c31b078e1f643ed8b9117d61c3c0bf94ad041a52c2009c6e30f890046b338550801f006cad280272b8200e49ce87a512f62bec5d28983167625f45d880110026003c01f890311ae00bc6bf822307d2086c1ac91bf0efe1e0418a8c93033e1f9c34686050af20684399939315c2166c685841d0b4a15444b9419f98a21cc427d868e81531e043be8d4b0fc62bfa01cc03d1f2a009cae0801b2b4a004c008800f007225cc295879d12fa260c5d88835033e25c40e582230aaa02fc05483c7143207d411e82f51c420b52054c0110026003c01c8973007a3e5429580270036569462e8443033e25c43ce897d1faa0c244b780a90df2196410e867d097a019410b421d8df2196482541cb8026003c00889270036569401393df2b81067e00d95a50022004c007879d12fa2f8caed80110026003c01c8973007a3e5400d95a50f3a25f45f187c91762016c0ba87c50542235c481852b18ba1344674887b109223b4468836d01d744ec20f8446807300e40758c5a832f1c8445a40eb81d6009c00d801303960e7c0cb83b703ea3f549189348832f0eec01395c10446006cad2879d130620d4973898510762cec4be8be300260044007890311ae00bc11e82f505da10242078aff0efe352c34687c509fa4acc48340eb8026003c0088927003656943ce803d1f2a009cae0803f1206235c0178d7f06ee25ec57d82231ece0fbc1f8831118be1864a3089f880df25ec57d822313062cec345877f06ae0d4c0cf86510d1e087441a80ff0206288458390ff217500e6009800f002203aa013c01b2b4a1e840cb897b15f600e417c921b045208ac67f8c5f004e4e740098011001e00f47ca890311ae34040818a2122f500e600d95a50f3a1a744c388391faa084c0088013001e0be401c806f04b2095c1ae82e720ce48720cbc0110026003c0cb8973004e4e7401f8d7f06ef4e4c3cb8b7e832f004c007801106ee249c1888027273a00f47ca801b2b4a065c29582f91206235c01787a112fa25ec5d88be311a2239457d85512c82171c2e1864d08463d9c24c84c903ba193c7ce80a9051a1be49814377803656940cb8027273a00f47ca852b046e004c008800f11ae00bc1b6837706120c54189896d0f4225f44c28bb111a230942a885c70b8605b420f8a2d10522c1c43f8865107a051c0698045037a0664091437786ee006cad28027273a00f47ca852b12da1e8405f897d17c6004c9188fd504262864b19834886ef006cad2837719ca316a1bbc7c3004e4e741b6801b2b4a065c01e8f950a560be40098011001e240c46b802f0ed63f143d0897d130e317446888e51072) (ReplayFast.packedGroup 6 0xbfa6d1c31d063e01d26cfc3db2715363e17a868097d32fa43ee4d7f808204926b6c03d0bf9037618f80dd0691122e01386f924522e44004818b091535ae06e80749acf1c3c1824d519c5649fa6a0c80d1a6b3e1440293bf0a27144c31b4d318f0a1e246a24d2f94a207248e8881711c200f441d8caf153134ae3ca899b2ad5348e5ff80dd02aa5bd46054bff86c22ffa690c6590de23f1a68ec69b06023ad4242867a9a2f181c7354d0f8cb21be45c887d70316019c1598fc299cf339c32c817926b612f467a850d0ece3baa673c6590dae41d44c8935b0ece33d237fc6ff0fae2d44271821c99bb1a6442241efa7fe491c0f78323864601d266bc66d0ad933362d895569983196433b867920ea2644392d1f30a1a1b4a27bc32726ca1a9c27b8c850a7a1c9465d8cc11a5e2b32660c32726ca321429e8725196632ee14186590cee2f348f9859099670edc36d86f120f62b1c5748999107252141ed8ec9194f05f49ca44f7864e4d9432c854f20a2297c65390b918fa0c8c03a845109ee19dc65d907b0bce17c425d9168994f19643c7853b0e4a2abc141820701fe20ac33c81f3159a1b6c10c83b72a8e4afa642c659217231f47f4832308a201d23dec7bf190a1ef22f3c5e715711cee39c873b001d162e52c8aa901fe162a652ca7b150a29e4641c61b20b131c63ca85ab133616721a7c6a3069d318618d839a98b70c446d14c43a2ca267a61dc5310a562ab47dc8aa0979b1e2c597c6d30a1a1b5a50ec78b0a8a150c50ac6d30db2136c25e49af9ef2324a4cdc5470a8a01d2499c57b0afe181c50a433d8f16493419e85691177138c2b545db81ca062c2b4437185ea072455c8f690c8a24dc4a088d1107244744ce837126c500ae3528b2f150a26bc55189ad0b62266c40988bb0f7e1e1c0158047263e01f450e915f0acd00ae4d78aa30b621a945978a851336204c4d68aaf14be1c2401585da91772cbc54289af15461a942d8899b102626b4557836326ca297c07f89330e124e7c1988453089202fc82f88bb07b624c2384c709155d26be3528b2f150a153c4d783630b0e297c2d58aaf01fe2f348f049af8a9e05e42a78eb716422cbc7b489ae965f2cbc5518c218d9254da597c35f1d6e153c5978bcd814e3da2597c35f1d6e2abc294804b179a011c8bb49af8a9e05e475b8aaf150a2cbc7718813061204dc07a857d123a2494646896f129224e456083550c8a102c4d741378b6e011c35281371db6005c687807d08de1372597c54f165d30463da8586980b20343058aa2973f203472b474792121d9c3a3804b150a20349aa47478d3646dc484879502f23adc1af8a7b15062a1429585ab0e8e2e2c5cf80750a8a11a476386330b312e7e295964e97170c8c950474794fe26f44f9864d0cb21d1ca598a7d012a264c589814b10ba132420f83131f1124260bc89090c1627b453d4909921227b61af8eb692131e544f38935174a27b23b3c1790bf6012c3b3880d106e1e544848a7b150a24f6305893d13cf5b9c7964909921205e42fd8767101a204c02589e70c5e2e2c5cf8bfd9ce229525cfc1790bf6012c3b38813106e24244f3880d0c5e2e2c5cf8bd38a56336c4f589b50ae2324c18489e91342267c6d5885d11a207742e185c70856066404f8fcf020d2e7eb0b890e8c5f2ae4295862e9717182c5598a5513f3033c30581c9140628cc4e686170c2a1c741f48309207e0ed41d989f90aaa24645d88839126e36c46b649f9a67a36324f3c6b1106d242641b86b102f22a642fd8767101a2a8c3058813153a301452881c90c16271451589fb19e6147428d83e9254627a44d380fb1072354c4f38416906f05e42fd8767101a204c0258f690f622e7ca5a8bd3106e2a5c6c88a50906f3da45c5890906da20dc4d089a50d9e323441d8cdd17ee41fc6bc825b14b24074b3389f9059e2e2241bd1e3196e20da5e9ca77149a273c53c4b9f82f217ec3b387d5101a204cb738789173d2f161cd8395035e101a5cfc3630d4a011c2db8a1d00fa01fc203925d26fe0e5a50ed4c324ad27e690f89a1133e26943678c8d11a220ec6bc907f203a44742e1921911f526be6158dcf03ea1a6c41548fb9d7619040a3877189da23ea3b3c9f9135e1d9c72b86a1046e3b8c0bc85fb00961ec43b88a79121332dc529477182f217ec02587b10e9e28745268a7b139e03fc25581c9150a24744928c8d11a221e449c81230c861dc40228a7d108224242e184c70942147a50ec1790bf61ec496187030c9a28723b8c6f30e6e1f643b8852326b51d9e7718e5713f226bc0bc85fb00961ec45cf8a4d14a629544da89eb17a61d9c3528bc497a70c247c892a2978b05e42fd804b149a0c244f58a1b136a294c5e283db17a6108c52b4bd38c9e33825e2c1790bf61e4c7c288050a2618dc21193be973f364465b8a78971729ec65b8a54965f2ae429594b4964b0ffc1fe800e93f305e44d789f8945b1d0c2af49f99dc6395c5288a970f6236424f3c3b5108d26be0bc89af1532181c72b8a96935f18140bc85fb009626bc3c98803100e0b8c1ed83ff001e2d1c3a08e570f623dcc4f38ee314aa181c52949e78232033c66d890f12322ec45dc81c915f621e441c893713ce047c22294670342105c6a9864b1b620a6474f49e795760c2477949af82f2395c7b449738c1637924b8c5f102f1))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c4df800e8fd719643f595d6937f196401e89bf0df64fbcade4e3f92ce511c25c85eb02fe058403384a900e90e162b2838526710c8e190832286671f7433f839f0665320e3059264860315c4303830127f5126e225807487df03942f88568860300f4559403987de1a9402383630b6e00e455992e10602198c6dc879314fe2a745548ac726560c24738403987de3b8c01c87c3007a205a1f7ce3f07ca0f9c01c8c83007a2acc3c98a6d07de0db451d8a0b13aa3a6453f83b706124a3464a8c4f017e264c4c681f503f607dc64e88b711562a742958fc50192217432895e1104a21fc42a849b227538fe01c8a6d044638fc25a8a7e9c7f320c688c7931d31320e536822307de00e4563932b0d3212d453f83611d3233f47d986630f0a115455481790cee2acc36d8c82896b12d490d4b018b8e170c0b6841f16010fbe8e088c117c6494c01c40b99b1232c201ccac507de2aa43588a6d1a2229fc6168fb3007220345478ac7062239dc302860b01722aca688cac507de2aa435883271a222034a518309158a34444068ac71c7e2acc30583ef15521ac45368e77958e4caca3a8d89165538fe2db8179273e39ac229935a9a230fbc71f8aa887df2b1408c857117fe29fc73b94191a223b8c1f782231cfe40b45634e7f94fe0c248df88c112de1bfc55d4d1197fe29fc73b8571283228ec50589d5101a2b1c9fd8623265651d41848d109cfb39e41e48b151d421f5a73cc7db0bf23c0a73bc5710b6e1b24970902d14da4cac56393fb044655343f44e719416275430d8f91182d39ae2da84290bde0cc407296149cc7243c36788ab1326170c2e387c9098e051c1dc9082989f313c1954e43a3ea0edc7894969935a25a2712c53d2672159c2b493c708a61d1209dc13b0b6a039c8d047bd8b621ef26eac35f0a7a2b4c2da80e724b21e24a279599068d37363ca85a71479343640b87c0992f0fa454249f594ae2a6c4fa8a7c988b16748bc8132885310a40bc4c37a2065392214c4290b624e7a5fec18705660d041e8442997fa522c2144c058a7a589a5fec5b10bde14f42b393c702b211645f5935c97a70ffc0074b9f8c92380c6b74b6b8736491c1434b57a6aa3a84387922e906f023c41b9354943b230c42e864f204a2a324fcc1f50d01270e9c08a6885bf0b7c11949778e3a431a0d2ca61150a41f41f481a491334fbc5878a1c8f6f0c242c9462f94be37546228cda8bff266c3c7878b27c61f9c1418713143a4fbc75545478c621cf4718448194ba336c55042d9adbe297213ec3b70f6d091e4cd9335143909163a08743001d08d67318a9a83db2ee444c408f8d3646dc04781eb8a8a006400b87950b5611a42cc859f036a3b1a047c27d0d3613043f08e571d6e0914047840305be5a34190865d03d6325c5e2408f84fa3adc1228e570d36023c32e81eb03da12046868678811f09f475b82470f2a1a6c8db83f10b5600bc23589ad02f2266c11a807512ee01ec16c93cf0c76023c638427d84fa12042a38074890327b42ff8e5d135a0fc40bc869b236e081c4158481098218bca698ca90a4e4e922a3c27d0a8e25de4f685ff135a0fc40bc87950d3646dc75b85ab0c5e196437c882b0cee093c83a845524f200ba317c3f1135a395c4068af5098205e42d58795138612049f180f51b9a26822ffc69b236e26b40bc8a77173e2d5a13ec9ad07e205e434d91b70ece012c13e865926aa20342ff8a9d14ee271451589fb14a22a6c54c8aa306120fa49518b6b180a36ac4cf839f07660ed44f4822b12a21f7407d8dfd0db63cf22ffc9ad07e205e40258481101a1d1c31785ff1566295455c89f917fa2ae22ffc9ad02f217fc3058bd28c5f20344d68179121e2e943178a551d9a297a317c90f174a203402589ad02f218bc67d8ab88c5f14ac61b85ff935a203431744c19cae2034015448194ae2ac453e852b196e182c5cf8ac084fb012c4d683f102f21e5434d91b7171601d4190820703e6517c415867b0cf2097c4bb827d1cae3adc2d5884508aa1b6c3e98257101a30442608475090217fca698e25001e145430292651342267c36789511c863964731ca571562458c53e4e439cb22a6a712c1511e160e5c0d9859a9c1f18242e14e0195162a1c527916314e937f62508f4e9beb21d40914deb8c162a626f0ca690a5629926ebca510a5629526e6ccd31e8e167a6e5caf51512294c53c96af19252d5e54383a116ad371e53d852b14ed32ae1f18a8a817b02f403a4b5b900a06dc4014813801e18dc39f8b5a8d5306dc40246698cd22a8a1f8c8130d261c0c35483f10f0a1eec3eb87d903160abc03384e309be3a14125923487e31c0c349881307e11aa6381869310261dec35487030d26204c3bd87850f721f5c3ec96b90316019c23e82b31d091aa665f8caa855b1aa415686789b7f289c4fb806c97f31a545fc4a2597c623443e485c7073e04f41cc41db8ca623940ed868c87c30f7c1f083a3272124a637c8659001624a45f4483f86ba5412316c03d144908ee1ee82f5126a224446c8d771d76146c28e862d107e2b84021821f047536f638a868090031f6c40087d89a1f29e47b98611007a2a1237fc6ff1a1d00be01784dd0b32166c03e932297ff1a6474c87850f12359c66e83cf17fd36be71586389b5b0f3c5f54da78fae3f443ec42d78cba085a156c2d7055a) (ReplayFast.packedGroup 6 0x15440f6823c891b1e445c5899b28b6241a18fc793014e1bf483d86f10cea085c6a8831f0e8211ac5b18d4909190c7e00a801928b6006ca1a831e88fb2a8413e8a7688e3037432c832125020c8a0a7c7930abe333c00d411d822616ac2db86990df2029c3c980dd20f61bc436d865906ca053c2ea87bb023a35447f4844308fa11c42258075064605542888397073e34bc6bc8bb10d9e24dc4c987c5093618f2288c6db07b61fdc3fc8b1f0a2a1b1c1cd839f1a5e35e448786cf15f6264c3e7940e823b397408e449b83922972237c993112a365a18fc1512729044e3c980dd014e41ec37d86f10cb21a6433185b108ae33341b28fe90cf614ec29f80e503ca15bc02a817f120619c4246927908de144436c40b7816e044a0a7c701155103760a787930cb203741af82131a39037606e831d063e01d43c7907b093603a4228850f8b6215aa24dc14f0f263a6437c80a701ba0c6c18386f10db610e408ec06b0676126c08e8a9314ba37141ee94be823b0bd43e28c1d13262a2c5278895118614ac1118d9706ae04742aa449b94c629c4220c3dd2712292a21ccac5151e4b0452c41ab955a361454440dd829e1e4c053907b0df61be437886db0cb235143c885270882012406e924d03561a64282899b09ba126c2fd88031a4601d42198439225612443da8517068a02fc2ee854b0a1d17765568a9719aa1f122a5c3010c0e29a454c8dff2082358a287c6411272143c36785551539143e49c893b0d9e391c2aa8dff14c9141632c820d13a63d6ca1c823289371bec9268f0b0d3219643c880a720f61be44cd84dd0c6e17ec28785051a46126c24841ab8e861d04362801b07fe0e5206ec6990cb235142208049029e1e4c3c88527014e41ec37d86f90de21b6c33881ab07b650842a585ab0b6236bc2ee80dd0cea4b24248454b80921b6c92b84972266110c19d8551067f2a84543938914a10cee48786cf15f6264c3e28dc483571bc437d814f0f26152c33886591a8a11040248791014e41ec37c86db0f5e06ac3da8f610fd506ae3c987b9298e20142d585dd0bf6144c6d781b10356037419d833f0319037633d844308964f0403a86cf01ba264c1cf87c729211fae3da87f524ae18cc12347af8cb235142208049029e1e4c3c88807270a202c3da87430d8a495c5f8823303e707cc4cd454b8cb235142208049029e1e4c3c886fb0de249249258675133619c4248843908de3cfc2a546718a4a14142a5d421270913765028e8d00e91106688814e83071c743f3899f13462f8c7238d7b0f8a29c20a7c6590a961bec92687231a5633f4053907b0df21bc436d814f08820f6c5ac8f6903062db42f38a5e88832d647b4863506361b6c605839502aa054414086c70d8a01d400d84390a2a1f1428b8c1a829f1bec2a58cfd0df2196492687231a562d640538f6906361bf483d86db18fa053c605839502fe1d140aa86c717da02bc03a87b10cea1f145b684411326116c6468932829f152c18d8c7d0df633f432c924d0e4634ac3788d45009241ec1ed93ef2d6e137414086c70722101c0d981a9029e01d4338924f0f5e1eb492b46718df22d640538f690de241ec36d86590cea19c4220845b199a17ec0c1818d16da2a8c05f8c8889bb4fbc37d854b19fa196492686f10636351402480a70dfa0e6c58787450db202bcb2292790ce21ebc26e472386361964141820d0c733b24a1c8bc48b171ec47b494751fc22db22a5c54b0df21bc436d8817258e162a307c60b14d1162e57a947d075a1f145b4899311861c748e0454b8df2029c37886db1a622bd4a3e854b075a162638e8b688a971e5401c8366875b37146c48ba686cf162c5594183992250c2053c6fd20f600f409883ad06ce029c4b8853d291203a40c186750ad21e243d7834686cf1b6c37881310b1237ec01e83671585060e32c853d030628142a54589807a1be43788131159a2b24a6d84fb959a59fc5d443ad807a1be43788131075a540c36d95d4875b00f437c86f102621b6c1d68ac5158e2b0c5478a7f014e4bac026898d0d3625a45d293fb28850eb627d803d0df204c40bc8ac915962a44540871d075a331227dc03d0df204c437e86db2672183c27d454b8c7201d227dcac906cf2b2cac78a9082af055c03a41838a7a12ec22884fa826304c41b3817882631bc409886050db6060c2a58ac30f8a26345d2803d18062b2a2a5cdfb03050d9e098907b02b21bf41b341838fd61be4378813120f6056437e8ac51592060c55083678a7a4ce42f4918509761b1c191839d07364bfc63e81b717e6162431b4183942600f45668a8313ba18140b481830f4225ec4c28ba515f620ec92f83090c8a19042168980830718145218a13007a2b344ee81690f42261c41c897b15f62e944be8c2b07d20c246e7925f24361c8c209919303a6070482641318fd641ec0ac803d0dfa1be437886db0cb242cc2a481790646152c9ca890305060f6c1cf818b030e060c2f28543131e2a845568ac927fa362c07a8367131e2d6409880472821263e4c78e0d1595263e76a8e0d27e10d9e1b3820703e608644c787a1159212d4540498f92fa25ec57d898f295e2b322a5d07b02b2152419186fd0df2259c71f807500aa06242a594828fd741ec0ac86fd0df649343f589030d8e26fc2f585490a9601d24dfd07b02b21bec926831b248e)) (q (ReplayFast.packedGroup 6 0x185c4db471997621bac02d470b861e032419746bd8b4a4a9a35dc6bb0d7a1c6c38c903a8e03195c35b4687901a3c42338c0e10f2118e648d85548c67022c731461faa8250022ffc0211601179e8158c088bbb1ec42ee45338fc2372a19bc533066d17663f094748bab1dfc8b9458b87e235022a6c0210ec5152e73985e68a83193c5d7420f8a8a083a28ac15b297514464cd94f487df14f41f744818a76482a0b2cde90645038629f816480eb038403a415582aa01d20adc15b00e9035e06b807481b7036c03a40d981b201d20b0c16100e902c6058807482cb150403a40ad815a01d204ac09500e9005e00b8164802b00540b24471a0f62f32200c111179906fe5318a8f18263e8a0c1c7970b36167c3198631048d044637c80dd1592065c20080a7156e2a8429586f1158a1b6c3ce8983130a391c41d8111064a31743ac87132cfe5a04302966682231be43788ac501ba2b242008aa10f3a25ec5d289831c8e065c053907b02d21b6c0c18797037e1d6c389811107b6547a088c6f90de22b144c18e470db61d6c38f8721130e20e44bd8afb20f6290c50989dd02d2105c208811115060ecc4f88cfe82230e7c38981970f2e1be483d80a7156e1004550852b0cb211c4ab5899b1eb61414106883f022111f6106899a837f1b6c37886f920f605a40538ac9158a1e744c18e4712f62e940c18afb156e14ac5218a1313ba06fc38f884708fa18140d181a109021236343835889031be43cb8ed307b611c44bd8afb13062cec4be8e290f2e196410c868311ca0c24541956b13a6266a0dfc6f90de22b145218a1313ba41ec0b486db1592029c55b82f3109206fc423860d0df21bc45628a431426277483d81690db62b240538ab705e621240df884708fb1e744c2883b23a506fe3ce89831c8e1d64476897d11a214ac93a84ed09de2e8c32986510b9a111c41280991969060e5628ab71486284c4ee8acd2cfe13ec30f81830eb504461cf879712f62bec37c86fd0df619642388b3507fa2e2c088846d00ea0c8c103890305061d140df8349150511c64bd8afb13062cec5498c3f1a761a1c341966c8803065c2d281970a7641ec22b8a08864b14ac2668c5c832f1be455680dd1592065c52e80a7156e14c419d8d80832f1be406e8ac9014e0cec3788ab7155a14c45628a431426277483d81690db61a9c3d2897b174a2bec62f92a322f6186457e86b908c20b9497e8c3f032e03942d98457141215bc2a0853f00aa05fc4818074832f2adc4bd8c5f22f6118430c89831c8e25f45d885311486284c550819711510af630e8f1481bb196436d86f10df2029c06e803b03e600a415e8793064a2a8454c8a970f8a181c4cb883b2dce2ca45284325857a1e4c192833b0f8a264c36796e70f62343c66d8a531a1e336c3038a5486772adc3038aac864b0af43c983250f8a2a0c55696e72d890c9615e87930f62264c367832515065b9c2404325932e20ec15e87932dce0c944f342bd902e0af43e28993131a32345d28ee30b150af67b489dd14262a0c5508aad16ce28e2014c1f300761a6c06e80a720f605a437c86f1236e00a44ee8ac51426290c5418ab715422974295916312322ec443c8839126e126c68d8cb70c960684304851d108e1762014c0a703e600ec34d91b701ba1bc436d8659057a0c943a387c50052360a192c69b0f8a264c3678e871bae09f40fa8e330cf50af601d869b236e1b6c37c80dd03e607ac3ca823714ee27ec528847d0f8a0c240e48adb131a26640608839057a341c5438f2f209209fa18fc3e510a909fe1918c7c83e7079c01d41ed8f2634320f3c69b104633320c1c3ed108d047601c8a58822702fc02d406b8e1629a201dc6f100761be406e80a70db6042c08e806b022604ce1f48acc82270fa450b89e1148e2a14539866915460c24a9e83e7005a0f9471c80c90e3e405a035c6f10df2037401d810b023a029c36d941100d6060c65296c714e501ae37886f901ba00eca08810b023a1b6c035811308960c8c33a86590f2a2e2c3c8807502660a0c1cf8638823b07b456241138db61bc437c80dd007641ec085806b0d3219647f4867b03ce079408e9411022607b601c8a7f14b203bc54e41138de21be406e803b20f61b6c03586590d323fa433d81e703ca0474a0881130f2a1e44099839f11323b22099c7c7131a26645d288390bfe521208ec3db194e2be2089c6db0de21be4053806b2822060c6598ca480d701aca51410b8d92205ca63406ba8fa0eb4a9c8c570f8d00ee0f6811d0f261a6437880dd0f7e0d9437c8e2d292e54e436d80a7022654644c988c300d60cec32c8e5d189e07d433d84431af254944cb883b25be02fc1e985fb20f61bec22581f300fe01ec3a184bd048e1b643c8827f05b600ec192880b08ea042c3029187026507ce3c982330abe07cc4058401230206a40c641f38f261d04362801b05d21e3c0f941ed8d320474089879301ba029c83d81690df21bc436d86590f7e0d9401c84710f22149c18f867b0886112c246854d012a07b4011851114862a0c5508ab714e22ab418481f70aa2243c48a8afb18be391c680917b239e2882288c7c513261b3ca9889951c8e264c46186cf004611142888d7914ca07ec6ff83091a02473c44f451193261b3c9e08a9683db11f40f687c513261b3c45b8d79182907b6538822305ea) (ReplayFast.packedGroup 6 0x2fac38680e917da02bc66b87908237182428c864081fb2d2c540811b14f603f40b1cb49150903f608d8a7b01fa2a0c5308b4b1502293427e81628b2f1e5c718880507fa157a27ec713150229845eb8d9d0f2e18145a2880b1b3e29fa0b1c223149a288c4de89f30f46260c4bd8b3b15f6352c3478ecf0efe19444df835301ee0f9468585971b39046e07e8a8316962a04530803d150a2f4c733803d150a2f4c3898c97044629343d08aff130625ec3bf8e5d16762e9457d8c930d1a0d64302845b01ea03fc53c85430b4653243c2889c81fb29845a58a81149a1e844bd8ba515f634fc53a80fd14f600f45428bd3034a399c3898c930c0a238a07ec97b18be2bec5408223144626f408d8a7901fe14c46c380fd02c5046e54092c51502260c59d897b15f62fc407d80f701ea261c41c897d17621f0c1118a23137a27cc601959506a61dfc189868d1a96116c27e811b14ee14ec2d187971e4a2a1208dd27700b641c408d8b4e98070f6c64b879710161c4ca0e808114f92fc6111835906ae0f6c64b877f0f2e4b147698d4a97af20cc53c4b4b86ca29345eb817914f6371c6dc8b4b14f12f5e1b2866297a71f845d4cc97175106963f081a497672acc08e916314fd1416282874f153629acb6383b715621f244cc883924c606544c988b7131a14ac5038a3713a2071c184953d25a626c46d080c903ee19441db95e11a16233c97145058dba193c0f48de11bdd11c618d87950cb231f44cd820d050614147a684710e952ebe66f8ba787d2534c9f18b6913421b744618cd31c4e29aa5c5c18707310aae1558398939704cca084943928647c2467c721139509c684e8c5b11ca21746d0822b0452236c4678993116633c41bc8ae9065a05c413886e723751bfe24586fe96db29540678a9896cf193cb6c4a418e7a2f4c7c2461d9766290207ec5310c3a03f42be4b5587762f9a1b9c3e913b5053e408911b0a8e053a0c9c60712fa25ec4c28be318be20ec3e482a111a214c42be8c7b0c8a56dc47285c70326028467483732755242e3728d5d200e44fc4854b1f82c202f2587cb5513192c0629892f90af51d363b98f1d0e992bc6440913a9473033c31c49b78d56170a464c3131191263e4c9898d18322e943d087e90c162ad20d6c98f035a00524c7d471035a005a48ac6410c8a133c68448f58e3e1d4447a9080920f314439892168c43188495748df83ea313a44cc823254d21e60fa8c9c8aeb0f9c0de8416896b3cc403a41db8b6a4ada02cc4b502f22a2c02c88df127232340ed85ab1512181ca3141db896a2a1c02c8a4f02f22a2c29588df12721b3c2a8844322c638044a08839126e2f8c669889510f21d3c0e481ed152a1e4c34c87bf0f72303c920880d14c6124c549889904460bd46d8845b0f9215d4306823d1b7e076c1dc939891bf12d40bc8a8b10f21d3c02c8a4f039207b454a87930d3227044fb89150c8a192c3dc860d101a2a4c48389190d9e20e44c992990f920ee446f4907896a05e45458059149e072454386450c0e2a2432585170d3214ac700855108862eda0f6c60b1c3226da02cc5b710f21d3c34c8059120e29d474c836117fe07b2483ca6310f21a6425a8a8702f22a2c295832706122f5c546803b198121e625a817915162a1c4e08a2713ee2a3c1f888791526241c08c96a5152a324c38c899e920f12d40bc8a8b150e21e42958a4f196e241c53a45258d32311a16bc4572d6e1494623867f00ca0b5a25ac4b5131e16c433184570d324904488498f9472298c25a8a8f14ea263c9c08a94931f29d472e8af9101a2a4ca9c8adc896b4db451c8a63096a29d457a8a950d26088c2d8866308ae49041b0942d09262bc4546845b131e307a25ac3f1152628e4531822309692be636494c6896b2bd425a4a398cc60d7c53a8a39151226b454995391cba2b76627953d15b707d48074a398cc60d8c5278e73152a00f40788a8a940b169c76049f18cb601d24d1cdf51325229e73c88a72451263e4a68b3b1292268c1ac9009192524562db85ab149e38745444331922a2a4a157c5b50f7d016602c8877055d016602c887715290166549805915160d8c3f0860b136e27c44d0899f0b6a1b3c5f188d1122a2a1a157ca9500b22a2c1b183f1136e2684646866317fe263a02cc363007a05e44f385b500b22a4c54a85a10f2a394c54440598b6a0fbc1b184291cd64e7c1988aef17fa0f4402c82af008e09724f8c8172a45279e6ea8178937f1dfc3428356936f182ca21498f950e16dc97086b106c61e4c544813715ba2a524c0c309245515d630a86090aea2a52499c4ff0586214248dcda30691241e2a78179120e2a2a48ac9c10a5615543e481750aa21f142688a27054233a41ea887b0b8e170c04c841f028e01a40c888310c8a2a3c49c8c19286654e4483c52b07e22a4c3a789c1144e241c4878bb10d9e22ac49b89931d4a170c32087c90f8a132c27682a12149241e1f8852b0aa21a7c3a78899131a265c455883b0b861904b33841f09da22a62238ee50a3d2266549852b0aa2110c02d89c1144e27dc3e487c5054205d436d84d100a619dc47787850cba196c2238e99012a00147838df70bfd01a629585c70b862e340a38069094d21e63058607152a3a5454447eb9e6e083407047cf819a25b23d7c0bf01791d8e94c801319d22e8439687e68e8f))) (q (q (ReplayFast.packedGroup 6 0x1dac2aa8551017e110c1588bb70926148c234924d015e0854106806702aa52c23b5c1c9159a291c4f08bb10d9e24dc4c986450c964a643e4876b0c120ee495990a4925b0fc456683b7175e32544c9892d14be0c244ba8988975f0fc456686ad86121ab2319c3230f2110fe5518aaf13c2247449b843f206a35dc7f7864501ea040c31981bb176a04d2384c70914bd2e9e26f848e8a7f14fc2b4856701ca2bbc9ac434b81ce0d2a391c0db0ad111c63ca874f027619648fd947d1a5611c41e28722835f06bc00a4b89863613741418b111205143636986d70a1a12f256ec3b70c36379a56dc06509ce48d24c4c5b70d32399452389e1142e26245428e991f661e143648aaf17f22a8c0bc8cfd1ed2016457a8d3d19c1262634c8e65076e262446f8d2093130edc4c48ac08d5b0edc56e46298d5a153c3148b89027600e4356854f0c520cf45d796e71a6205e453d8adb15612e260bc8ab695b70fa45e494028d5b04ec01c833d021605e45508a9915361b744b9468186122e22314c52b027600e431486810d5a20c44c68ba522fa2b6c3ca900a95b700e42db92e1174d1ab6340813b0c5214ac19e8a83061204cc9d287e68d0304ec01c8e991a622e9c696462980720cf455f83e9256a0edc53e8e991a622e9a09dc629085204ea314c10b0d5a29cc3148a850d02264c3678adb0d4a5b9c8498eb71822395a56dcaa315822b1c56686dd0c522a143ca8aaf0c9e3762356c629150a1a044c986cf046e042c35687952afd1ab60858aa3159a205c743906514bd18a63148a730d02264c6698ac128962b1a314c62906be1ab44ef81788d5b04ec3148817258d04ee601813a8c531a044c98cd315822b1c3c2944b0c5229ca340c6ad15822b1c5f6813b95462b6c09d802b14e504ee560833d158e193c09d82f50d92277c09688790d01281634c8457140a04b42c2413b846e04ec16b4adb954600ac0248adb05ad1ab656086ad17e2300e015854f0cd25724025929697e32b1c5f6c83115991ab65608ac710621ab256dc04b2b9127d61cf8fde91d7110c28b84968f9723ac22346ad807a10a4566433d8d5a1a6438995450f260cf45e9880d0d0e1eec1ed87150f962b6c7dc859700b22fb41af89f495b71ab438a8aa70d5a1c543e59545007a1c4c19e8bd31b6618140e547cb8d5a551419e87930d322f4c4069196867b0cf46ba83b7192a264c45b87cb136f54f456d8dce8f971ab4aa2803d067a35d438a87930f96295cb738504867b1ab4aa287150f261a6419e8a5706c2321a19ec6ad2a8a1e4c08c833d03921c4c32586450eaa1d4430287c5101626641ed8839082d0cf63568715128220e452b833d25a2016219ec6ad0d32551401e87150e4224e449b8be3156232546ba87c50dd21b9c46886cf146e274438f836d136e2a9c19e82f90a564a6402d855120d233a4306887b07aa170c20f8068936f00f4558860703951f2e53e8c95132e266441d88390e260edc0e493a308320f6c3aa880b0c0a191a356c6991576534c56386ad0e262fc45628a7f0f2604741db81c9192a276c4cb83db10763bd2356c69929a62b1c3898abb17e22b1401e8ab30f2604743568a8f01e22aa43e583db101618145f9893717c6234419e8a9d0f8a14ac4db433d86361e4c5ef85a70a7644cc19e8c0297e72ca408e47cb823a534c563803d15661c4c34c8abb17e22b143568a8f0636072451d89d514161f2c3c0831517e61b8c37286ab13b60e7c1dd8ded19d229b4394872b0446214407d860d06b2170c44388c697e707243e289991072104c20b83b907760b0c5f986090942235a5f9c7c5132e20ec4c688ab03922fcc306864497e7212c6fe8881028e172a3e5c11d29a62b1c01e8ab30e261a6455d8bf1158a03c455486ad151e0c6c0e487930f96104c1cf8bf30a4e14ac3c88c0315392fce34c94d3158e04740e4871315762fc456287cb082e0b0c20983bb077200f45598a3b13aa282c5f986090c1a214467486e30c9e38e25f9c11d0d32534c563871315762fc456281c90f96104c1cf803d156603c455486ad151e191449b831b1bda29b401e8ab30f26088c5f9956b180643f454e4c038b4e27c42b5866d06912fce29382048f97047455d94d3158e1c4c34c8bf1158a1ab4547831b11ba236c4618be30f920e7c6f68b2b14d91ab618883dd074e4b4446d8be3119a1ab43e54bf1807a2acc3c9880d1b662d6c3dd8bf100960d7c02c82b514da18dc7dc8a9d0a562d9a5f8c68707b600f453f86730d0e0f6c40680390b2e3ee4a0d4673823a2acc3398aa897db2fc438a8bed185a0e8453e4bf18e2a29acb708a5697db1c54a5c4bd7823a2acc5548a7f0ce719cc2554b2d94f629342558da5165904ee1b0813a97a72b1438a8abe969f35ac05e4b319662491c2f285e90a16003a598c15f16610d2e1a3821517e615ac1a284511b450d1e1a38b4f06950b5e22b86990b62125c249850305ad2e6e29e95bd1e4212cc37a85ed0bd2523c0b04b4f8f1a2e6c6d14b45969e0f3675083cd16892d3e3f58b4f17d603a41e7856d0cea114448d4b4f97a62d3ca6e89f18cba27c25e9c7eb0ada2d3e22c95be968b17e47508beb042a2d141a4878d1b462d2e228867c968b3a8410a85f917d615945a244fd96ae0c6c27e8ea10bde1f4410a8be906922d1633e87ff13e113f618d87eb25b2) (ReplayFast.packedGroup 6 0x515a3efc0790f0a1e3432d96350b5a02f42e9859c844300f42f78aa30886156c0678a5f017e1544590866f162e1c3caec80790fbe1e3432d82208fbf2c5c2f78443007a2a8c56585510f020c9c337870f2bb20ce48aa8a73143a1f7cac04a1d8cde2c5c38795d908960582038c03d02f203ac4fd8a85159a2f8c3e286db143a19740384a1d82f21fec01e881500f2287432d816116623724a584a1d98fe41ac91a8cbf20b527ee01e8acd02f2339456543298652499a476c51b0c12190240ec78f250e266a400c45322310c6607085a527623f042b58a09009201d40338469174d08860b09635017903ae18c80eb159a332c56540eb86322b345639455159a196437486e70db62b2c1108aa301d61e744be8be3112e2a543fd8c95150a451c33b8a730886115462e95bd0f021f7e1ed8afe81d72a8c5668a4713c22ae4334879d17ce31744be83a707762ec44688ce91092016c43d88ed01d5088656686e90dce1b6c5658a4713c2285c22b843b188e19f453987fb03ea1e7417a8ab9130626145f38e47106a20ec1dd823d11ea0884724851b113e183448a462d8fd60f3496b4319903a200454a881915962b1c4f08a170c5a122c56087df154619a43ce864f2a8a31744c1897b1b422e8c7238317063210748368f888fbf1fac22b83cd0ada27c40748beb17f61f7a4c4c60d23a518b6316881d90022a5440c8acb150a515c4c48aa30f3e25f46158ced197a200440c8a8528ae2b2c4c48aa3152a2b1c11b93c315722b041d089e1142e55143d08f5312fa260c29c85371856391c59d820b283a007440e4989846e2a545658ac713c2285c3d0897d130630ac7238b3b19da26242118ac12a8a3d4c105900d1f0526260e98b091582108e34e842290032004560881926aa2e44211848b26b62d44271869d0439200640c836d15962b1c52389e1142e4c2c5ab802715722a8c3348a850f4240c44b6897d12f603445d888d10aa2200419483b31ff2368432b892d10521324578480196ae2a8c9858669004e1e844be8bb10aa2261c41c89831c8e2344542896d01a240c455c836d148e278450b880126b613144c4892d0cae0c3456c49898d4e551410549758f1a0c1c59b480192a24c2c5ab866915724d5452389e1142e1f6440086db0e1e05fc4ba830712dd25d63538397248e0e6c1ed828704be104420981d105de0bcc0e08dfd0d752576b1587d6925b20b44248881104a107c89d415380f2062c0c38153097602f2485c0db0ad51eae00c86610a191c96371890a8d030acc0c380668c531964292460f80f205842f49619166108ee5388ac515064f8455f40b3816608ec40b8dc08477096c11d80b306e2183ca6981790d0218a453f8a7914f6495453e8c9122f91a0655b8ac5155a2afc8be89a10d9e5982314c6290a0a2b7455946298a0a2aa2307c17904760eb634c80dd02e719640b9423b82f20dc41d680b304b60124a698699102e37043d88f69047649921d6c65900761a6433c8677042a0834307845500ce112c9f783ad249a055460543ad81660eb2307c17923e655521d6c05906e20eb41d38bd923822f84460425b81661a64314865904b600ec0bc86790cee11542258cfd0a1a41d41e7c09100fe47ca12dc0b30c52196434c803b02f205ce1e7867881671a641b880b302f21c940b991eb034a096c3078de10d0229aa12dd381007105ce1b88699016605e439294d304b61a6405981790e4a0dc4a6981728e4b196441586f9079f264433b87250dad05ce01c85b702f23da4059869906e249944d0899f134a269c36788b71186323466988d1107620e40b9822f06cf35e422186412dc6228a0b9c7b114562a6c4e289fb14ca29dc54b8a9907d20c2490d8d0105ea170c4d8821f02e637f2167c9a51076268464686cf1af22fdc90c901d20fe0b3c7c8425b9ed21ec402487e504772c6c3f289a1134a323441d8ad50c8a19042bd851708b612442218551149102ce34c804b0166351c21440b380962ffc34c872f016619343c2837129a601640248ca91342334c11d85ab170600ba11dc7b11ed22f92059c6991ace33741e780b3009619ec2258da3068652b41b8872f29a601643ed87ab0f22149c65489a106222872059c6991ace33740b481f504761a64025872f17fe012412d83710166016212dc7950b5611a4017423b80961a646b3872f19ba05a45ff8da3041a07d41b8804b00b202cc3ca899b0f2102ce57a83670f6230dc4d089a5174a21d44618c8d1076519c9f2825b1ed23e643228ad5039202cc11d8a548e5f196441586f908e341d433b91f308aa112c03f80910a190dc653986990e5e2b1c09d86590ed62a8c49686770cf21154238895d17fe012c3b2804914be016483a837124f21e542d5802e92bb1cbc34c813b08e2196449686790cee112c22a876b19ce05e466044718d321cbc09d8659125a19e433b844b08aa1dac238899102f21432238c72f0276196434c892d0cee11543b5817908e233f4a3e44718e5e2b1c40b87090b5611c2496c72f007604ea3b5c6590d32042c37c8c468e5f1a644968a850ed616c422b86630e5e490462984971d0a148c4ae476b925a2a140bc866915720fc45668aa30d321dac2db8e9906c23ecc4c48785155e3da41888289087d1dae4968a8502f219a455c83f1159a2a8c3a786990092297c3848ee10b56)) (q (ReplayFast.packedGroup 6 0x10fc51d86a1055e1e1c3c4842103da288a16ac2c9147e021450f8a3313ce288c46581ed8112290c1db808706e502261b88a2f059228fc0f6848711960fc451d80891f3107b60f682c9147e021450f82d5148e1e4c1d8c80d14890b561648a3f07e210fc51d41ed86e228bc0f682c9147e05e40788a3283db0b2451f82d51446012c0bc8a3307e2021404381ed07620dda16ac2c9147e05e45198a2b07e20dc45178085143e022c19382d5019e286c1b184871aee24e46468385959e04da16ac2c9147e05e451983710f6228ac517808b05aa35da1b8c2c9147e021450f85db06be0d8c5118a1b06e2290c4d68179070a28ca1b8c085143e0b2451f85db06be0dc451145db859228fc0428eb7143d16862d28457104628222c3c3cd0ada1164228903d1235149641190908a331a7410983430f1a32e46d144f78d3a4c92269c15500cd121e30386111195022649d8e470112022c77f42c9986656da042c089010a43641648b93147d10fe38e8fa512c22e9430587e4876320345234385810a021c515852b14710b261c28a430592291c406803d07e228ec044808701160ec4389833d0d0e36cc302843f12f21b6c3ec8da700ca2d4436a838325e910fe1c28a430592291c4068af887630e1452182c9148e203446583f114763e944b5883b011637046bb8a2e85930e1452183f1147608dc3f0871d1f4a25845d280b30b620b243b58c8314650e161d88385145e28ec3e1843f146600f40858178887f0224043808b0c0e25e432386db0dba24dc51b86590d3214941448a2a870b56dc49d8e47090e22541d88699070a10fa243c795076228ec04480870116237449c89650ebe1c4c38e8a470c8e181472f880a887f28ec044808b0ec21d7c36d907306790ec61b88a2307624494ae1839f074e0f6c513831b07d2291c3c9814f1022201c4028f0b0a250ec646e88952b650e160fa905486e30edc9099124860b1144316425390561cbc359876482771964182403f84a61912015c02b007e04ec0f38370839f1a944b4402b86e2073c1b183b1007e1a643e0802b102d073e1c286990f2a0ec41b885870f7d00fe1d8837107e2073c55181790cd200fc3178a85147a1e54384403f839e0ec41b886a102f219a455c83f10b0e2a8c566874f13c2285c5238119090e2a147d98f69007e1c6444b843e890f073c1d883710d420fc42c38acd192a404401fc9971076264c36783b106e2073c0bc8ab9155e459c6bb84430a2e00fa0e7c3710d4216840e7442186c6039c8b792591baa0f4e2b585db16f5073e0e7837107620fc45668a5f08420d7c6e683d3155e54cc71295e5152910861d881cf150a10840388c0488430dc452f830907e22b341d883b70392073c560874f046e278450b8a471572108424396070a96276c62780cb132e266455783e507ce20e429d84191a0e15ac17b8dfd088622b445788511616146437184d2839f0dc41f88acd0d42073c3878a5f07a6072454283b713b62bd42a58aaf0f2a13dc5ef470f8c3a0dc22d0d1b70edd10861f88acd017e121c0738420890f0fc456683d3084354f454243d386e2373438441cf86e20ec4038853d0ad202fc2108a952a9e12cc25d83d314be07244eb8a8501d2019c1af81ce87a70fc46ea83ef01b60f4c782806705fa577a210c3b100e214f42b4837107e2108452f836307de168478287850f12523c24391c501b6006c141815f287e0e72210c071076214f42b480bf06e20fc456684210f0a1e545578d3310e630ac70d8a8501d254345cd937724c24f52210c3710762046405f807107e22b3451e90b9150a417c4b383b70bd2279425d8c2b0c66236c66c8dda876316c42d585b7070b05e4384425d89760c8a110ca0f13b22b8a101c65925b508062109052839f00f41f883710b620bf429e8acd0d421efc6db8785155e1dbc52f80ff2a66072454a950d150a54241ed915720be15ac22481610406517c12e82190082346495f4071807a073c0388acd0bde2c5c2fa82210ffe1c3c56e8179042a08443c6865b15962a14539830915fe515c1ed816122a1073e01e87fb143a0dc2038c03d039e1964038837112e205e409d8c532672084422b8e8480e300f4565879f12f62bec4c18b3b12fa2f8c01e81cf0cb22b043e1878d0c9a278450b85bb11961f143e486e50dc60e7c1c29339154627ec0388a9506220ec447281c519d22c2c296888d277609b411481e106a608049e687291a950e165f187c3007a073c3e4839f1cc21e3403280610c06548410a83850cfd073e0e7803d15e22c6c0bc813b2672029c1088338963700f40754af1807a0dc407541cf807a073c5658af1150a41ac99c8aa30f4225f44c18bb117c620d47308c7f067219dc53981f50886088c11e8be70aa21e042048afe839f00f41b881cf02f12bc601e83b715e205e45f38aca95e300f42f881cf16ca0dc40fa8bcb15952b7658b82212529073e99c85f1039d2926191839a943b1a6c3fd470f84422fac33f422189c6110c01e85ef154608843c6866d02f22b2c3ef8a850e1e432a3efd03d069202fc656470f807a17bc0bc8acb1546110c65682210cde2c5c38795d9007a17bc55180bf019e1f7c52f42218cde2c5c01e91551ace0dc45428acb0f4225f45d88327007a17bc551866f162e1c3caec84430aa2156c59080bf019e297c3ef91550442) (q (ReplayFast.packedGroup 6 0x1b3c4618c8d0d921ec442e89f713f615f45ba813701fe29341f4865312d104de0158f690bb226844618c8d0f621b3c4fd857d01ea04dc05949fb80562a9454b8aa914f2458c1f48cff2702294c07a8a67026f0d8c09b49f780962ffc02c879507f61ec43c98f6900561e243c28d4517c90d6e1ad858293e710ac4f7c829110127ae595862c93cf0ed4aad46ff9fa61a6c37f49e5862625824ebcb7715f6389a4d1c7bf0cd1251e3b2866886ef49145e2422193421dfc4a3403180620dda042c085044125e60429220925b00c4042892c859f00c41674725810a1c9247ac085006223d248ac031010a2452138c08504e1233e0188085119d1aee04280310d7525c604280311bf924ce0428031126517fe01880850bfd1c6601880850e311d8e01880850ec5155e018855687c300c41f0496b810a00c4846406f80620214037454d806202142a646eb810a00c437542c1810a0b0219bc085066d0b9604282e4821300c40428108838b02140e2405d810a00c402e4969810a3dba30fc0850c3d25860188f88927702148ad4847806202144234921810a00c497e491b8062021470f490b80620214ae548f9806202145d048d5810a00c4ada48cb810a00c49e648a5806202147ce472d80620214396413f810a00c409f489f810a00c4670489b810a4cf2442c08511a921de01890028bab00c42ea4871810a00c48a1485b810a288242ac085227d21460189078909b00c480645e7810a00c42f3484b8062021482648498062021483848438062227a416c031010a3df2003c031000d20a60188828904b00c46854821806202147c747c1806220923dfc031160d1dbe018808515c11dae018808510a91d96042803110a11d86018808510b51ce60188085109501b6018808500d91c3e042882c8e1302144264053810a014a359c08510911a3e0428b0a8cd30214674462f80623e42316c0311e5d176e018808511f111be0428b40888b0214572443f9ce629321fdc6c902f10dfe0ef80588663164426c87aa83633c441ce81b10a250ab61888a9085271b642858a1484971df46928de0835b06b42cf4037810a00c4466831115d63ce41f98fa1238e0fec27f8f7d00da028c04f88a511ca3a9c1bf82931fe900d65458331150d00c621f89ff0bb61e542378035006e00c4326864f140e00a4222868f0e2600cc50b871d14161a4c69087730f761ee412582ac80672014718939b0abd00c621f89ff0bb611bc72b9541129a27bc21f89ff0bb6252444d8035006200cc3164445929a252444d843f13fe176c3ca846f006a00c4019844513e64b1c4f7862d86ae0d6418880591b2e0fa4505814f142d186e5c98d9688df11bc2edca0f006a00cc3cf898312f62cec316446f806a00c42ed89ef0c3627cc3178a17101a20445098a0b08de3252317c61b0bb61f844f7843f13fe1e5401a80370c5e282c34981df00b219a460f8a0700520ac469089910cb21b4c36b8739086247cc2a1827e8cd327cc222c94d12921112317c035006200dc38e868f16a6365a30dc035006e186c50983f1101a012c5058a1713ee1c746f98aea8c37176c4f78035006200cc30d8a171022282c6cb889116ee18b657d93292a81186e21f89ff0f2a186c501854302f22b4c4f5843f13fe1e5401a8033006e0fa41ac88c511862cec46e8c1f2026281c72680588c371a6421f89ff006200cc7d989eb10e233ba2edc43f13fe1a6c8db89eb011e284c0188033039227b44f989a31929165610980090cfd121e84a82111d4110fe2438a030a6200d40198037087e283c3038583123a24844688b3b0d1a1a3c326864f0e26281c06e93a10da116061c292a6887f10fc243c03d142e4a7401e8a170c2200cc01b8580887f280c2988af7220910863c583858cba196c485437786263caa1b9c07902ae02f218fc7270b2a1094489412187fe0e5413d839702a2019c2628ec902b6197c20d8371007a063c57786d10fb21c4c39b880d0fde0dcc1bb8ea109be138c764879113361e744be88d10a4e0e5c09e81211532319454b41219d921e444cd879d12fa23445d88527072e04f42a88555017e048450c8345063e16e4128836a863f02fc0fa879113360464a27844711de210c0218bcf14ce0e1453441218f3a25f45d88551004a261441d897b18be2bec4c18b3b11a20214090831f070a29e4554907f06123b3c4768ae510420d4a18fc08514f62a94767907f061204ac412831f1c3d0e16303911c86ef0544b0a437387fe0e5c1ca83711d92056c32f815115de1b443ec87ef101a1cdc13d813d007a2ad43ee8ac315de019c32f8ea109c62a7c3c8899b1556181c422867d0d3a07d453782f5044608f444988d122390dc6141827b02b60544258806685ab2acc1f88ab485931f847b487e913422694646883b11462b520f6c901094d022e55b8a5d01e22ab2044c0ff06ae0d643c081a31add021e042801f00622c32042c087119602141b88e73145d021e0428371145e021c0458531090e2e7a042c371145e0b2451f8a1b011205e451981ed148e186c5158085143e022c6bb89390d9e323435285b7008e35e444288a283db286c0448a2b059228fc0bc8a33010a287c1b18371145e022c3c984871aee24e41bb8c8d0b6e303c408838481130b2451f8085143e022443b8a4681130b541648a3f0b6a021450f83630112) (ReplayFast.packedGroup 6 0x2f8c02b8c951d3229ea035c8790e3a29a41f4822300d6088611087e6866b270c16a8a5510f229a455b8335139f1edc53d4923932239ba19ac74905aa1f8440b869300ae0fa42a58aa50a76169c5ef89cf0f1a368c19a8922939f21e4534822300ae273c4618cd306b203d463e859f1562116c60f49cf80ae268452149c38e920b543f0881714aa072455b8a9901de29ec4e1820d05aa2adc0778a7b10f2434c02c831b0392015c1f489cf169a2a94803899b1481270e43c82d5156e34841f48ab1169a401a169c2130d360d7c169487985aa2adc02b96e7138629ec184953d1c8602fc43c8b6c9387015cb738a550d360b5455b87e106be36dc28c8f69073e07246ef42d58e92270c16a869b06be084c787851885ab270c0258cab148a2a9462089a710721e6c16a8a6926c62ffc52a4a4593861f8404783f1016614ec1e690e893871e6c16a8a7b148a023c4e14acf811e0fc44d680b2948b29ec3cd82d513862a9402b8e732dce29523a4cacf14aa1d246e0854b1549290e8038a4198fa2ac23a4ca430e920fc455b8acf14aa072452083a707ba276a520c05700b2446c52088028e9337045678a550392290c02b88031f0a0b8c522874907b62acc19e8aa5056a2bb45698a69258e29eca848c6b156e2d5c54c4ad3a6c6275c46c4acf80ae4192521c6051b82290a523c7bf06cd29166e08aa50dfe2adc02b8a451942200c7c28ab30e8228141ff8059074e54cc7c58a551f2629a2522c60514872a9402b8af920ca2a6488a8a54947f2024191463780fe01ec31b4a3d9c563cc209ac78116ee317c09a4a3b84d609944b84a3980a623ba51bc4570926125c2818d9522564a9a519c0570cb2037413f90750cf1250e53e8d75128528be02b8d34869716d41b0834a94570f543344a278e1225643764a23ad46512a3fdc4570cc643a434c912b0ade208c3fd4a218f16311a4d6c9ad07e20b5c5018048943f015c2c5880d07e2281464c8b5a943b16942cc44878d3a17e42434a1b8d3a409c2d0848797d6121a50bc0e10ad9120631884809427088c3d64a0f80ca2dca1a5c0e706964e0c0704a0ba0ee02f2180c3011551281e2288322887f10fc53c4a0580ae18dc00794a91f0919ce53f83dd0ce51ffe2b7856b1d421ffc0704a03940a0b5a1a3c0e706ba084c1a3415388b2054a4fbca59155203c455947fb825a01223d6d2a31b1246fa128c45709ce137c128909484df3994137430381d227c418180668f2b1e2c9a280e08f27084c34e90948cdf196483a867c8a2b1a5484a44af88ae196421d821c87f703940c643f7908e105c1f084188673193c38e94cb0fca26844cf8cd312a21a2427a8f3c80ef0cf403b42ab8cb6197406c41b5904642fa0a9c7050cfd01de03b8abc8263057c03e853d055619bc09883230dd645441ce8785267242cc83181b502a612fc28a84db03ca0ce20a9c15f072e4544259939502a6019a098c3f702622c14a47827b26710fde228865b00320aac337815f00f6069c18d83fb07ee42ca1fdc7fb25290fde00c807b0a7a4ce414390630ada46cc257935b1a050aae0af807b0a7a0fec93f82ab267242cc83181b707ee15b437584af0976019c143818723651bae93f827f0a290fde29e845104fe4f1a155c3fb02be14f41558451064609fc9b09150855714f41fd927f02be0fdc8a8878d06364a5434d95810cfa0adc15543f78a7a06dc34c83f68cdf057c0db90b30a7a1e4c375815f036e42cc0d9853d0cde4d8422881310646576405e479382be06dc66490b30a7a1594375c7fb07ef01f494a96230cb60fda364c721233118f603c81610bd1154e31787e8886b3c84926827b02c231821e9c2ad1b410d9e37286e30cd10d6e55593f10c0e00f455a42c98a7a2cc2153c1c70382330c33441ed8efe25ec57d806f0baa3be43b54135acda15fa02bc7950f2600ac1fd8f6913ee0a9c16481ed193626844d286cf191a20ec2db86c91542015c31e8d6306ce03d40dd80bf0f5a04d20f6c6c90f2600ac1538c9b133e2f8c4d086cf05920fec3ca8f69215a41643e48c95073e0ee41dd81ed14f62a641b095fd2c8907b63c983fb133e2f8c3e4839f00b21e543d888d113421b3c16481191ed21e242e385c3027a132c1cb9247080e063c0f6814710fe2204431870f01a600942a941ed87f61e543d8899f054e0c5408181ed11c90b26153879313ee0fec3ca8f6900562d6436487b10a96295452889b507d2326c21a82c9133e05bc37542a78f260fec3ca8f690056324c4d2883b15aa1e544fb8aad0f260fec7b4802b1926267c5f18c9514f21e243c38119054e42648b880e707a655b2153c79513ee2ab43c983fb1ed200ac649899f17c6325453c836111a226843678aa50f121e143d88a97112e1f143e485c70b86016436d839f027a12641cb839b2c8a0d0c9f780bf054e07942ac94b1088650b4aaa41ed8a621e4c3ca83fb1ed200ac0f6891d133e3b0c2c141ed8a621e4c1fd87951ed200ac3c48be311a21f242e3839f027a415c1cb89a107b6230c646835a82df23445f188310f8a1f242e385c30dd21b9c0b7842509ea014c0f649ff8f821daa4fbc9f70622016402583090f2a29e41fd8a7b0f2600ac1f8907d1ed21f944d08c8d095629342db89a510761b3c0d286a50d920d9c53b49f787e21e4c3ca83fb1ed200ac3cd85d91342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237413e8629014e05947b4881106020bd401d88790c1a18244e487c50f921ba437383bb0cd21a3c3b288cf03c636c20ffc1650076181c13e8629014e05947b4881106020bd4169871303fe343c1db8c95132a266472388390ebe18fc20c41ff877e029c0b28f6910220c0413e82d30e2600ec304860d19a6225431482f5064e13a41dc82231d9e0f9411e81ff11161dba274c2f500ae163c4ce8e9914a50efe169827d0e26334c4618e270c510b4e0b28f6919a6230c13e862900ae181440583db077e0b4c71343bf814e05947b48811060209f4314860500ae202c1ed82f50b1e1042169c0a702ca3da4408830104fa18a4302805710160f6cb638d0f0d9e0bd41cf83a700b20c6c16981c914a60d841a58345152e02fc3f842d3882e236c4708be310761f143a8864a84fb059401d860704f90b1e36e8c7884fb1a6c16382d30cb203748a3827d1a1d0b4e16381650076182430680a71ed2204455489c900ae244436e87c51326265436788b712aa3cf424f85bd2dce294c1df8d0f04260b4a1dfc1c925960efc42342d38d36015c1af8c0f249654dc1698a97090a2ce49db867a858f029c0b28f6910222aa434d81f5086a244436e81651ed21a6c0fa84351222029c408833d007618243068aa90f8a272411b8057132a26644aa88391e7a39640ea849f052207f4b738889111e294c3b2870903920bbc16383bb082910d632c80dd0cf10abe28b84e884e3032406889a282cb029c3e1803d102e09c4350816500b205e412582af1a1e381c46d88792db90abe1388c2102f109c60b280592a7e18a20b2c03d00560fa402b80a70f86205c0bc8165122214f409890070d2649fc138834b063655ac08a865b13e22c7a138c0571a1e177490482af06c618a20b2c53d026218149bb873b2172019437b95dd02ca10d40b08d0f22a232541ed8993118633fca9e80f50f5d029e02b86050d32029c138891119423da45c7817884e3029c30282710f6a3da43dd87b300b20c441d3803b0c52193c69f88c1119a0dec2df96d88f67015c3d947bb87b63e123dac2710c5200f401583e918d109c6138803d0056029c02b8e8f02f2544c1f490070bbb0fa443c8d0f237a294a138c0a700ae18147b482710f660162138c0570d320f743dd836310f24e2452940a7814e09c401e87b50bb918a643c8a6684e3029c353833d136e01643da8f5f0055029e48882711ed2029c0bc427190f2272418089b700b20e9c3da869900ae1f0c302803d100e00ec1ed81ab0d5e46446b289931332343c45b88c310724b7ca3b8c4f232602642df89eb04e1029e0538628936f1ed434c89b702f2015c5c749b780ae18147b4880710060ffc50287411222177601d87c3060221e44e4864f15f21ec42ee89b7029638e404d849f094627924dbca970f622c4a488c879154d1ed636d869900ae181418086dd10f22a9c3da86590cf219dc4888f69100641d43a091f2922318a40bc48798c22181c015803d00751ed602b8605154e1ed47b4880710060ffc3a08a048f6b015c0bc853d02ca31f23d9c80710060ffc39e8a048ebb2e7442d42c980de1e8a12ec53d0bde58540ac916904ba0b223a4c5f9184d059e2fb8ea10bde4d6c0b389ba8e23115c2108e4084f317dc75085ef04f21eaa356c78b0ad11a8e3518523092d15d61dc829b1c19141601d8fb08a07233c7244335876a210a16ac7e90fda0fb43b2428990821daa125c05706c60aba0fdc53b0b4e48dc504860083ef015cb73403b8e92015c3cd806b0056204401d8a7b0d323a640fb804903f639ec22b891083f71d24035802b10222acc0fb8a6905ea015c01d8a7b1d32012434c880d03f61ed41258443092e124c14485032d6e193432c867f067a27e2125c9cd0e9201ac015880d156e20445598057007629ec74c8a5503ee29a454c81fb066a1ed417a804903921a649e085510ab600bc066845b049625144a5894d17c620ec41c82d50f910cd617a81c912322ec441c89371fbe451416ac5751b62192c1dc884285134a5433b8497051232fc38842898cee125c24986fb1ca107ee035802b15321d244068699156e36dc55281fb05121a646db8aa500d600ac02b803b14f63a6452a8749101a07dc534881115660bd40e48ab7139a236c49b8fdf228a192c75d83b91b62210a0fdc6991b6e1ec4035802b007629ec54c8749101a07dc534881115662adc3268659156233dc36e8963146907de02b803b14f63a6434c806b00561d244068ab7181e0d7c10995370b5656bc28c8a99154a0b4c1cf84850cf619fc9db86db017e350a0f9c057190a03840f98cba80771d24035802b064e204416a8a5500762a9419a874900d600ac4088ab305aa295402b803b154a16bc9708a6905ea0c244068ab7076e273454c8c95189e54f4b638993132a265c0fa81f703f6034406483e507ce1b3c723883b1092210c320875d05461b6c36e87b30cf21964558433580ae16bc9708a0280771d24035802b101a2adc1db8335132622dc6e781f50d9e15c4184881115661ab454c87b11af22174221864d0cf619f434d803b0a091ab63a4806b0056203455b83b7066a264c45b89b6866b1d24035802b101a325455b42d580d600ac3a4880d156e0c248fc86ad153101ae0358ab30d260cd443c8a6905aa2adc4e18fb3139d270e16a8ab7066a0fa45528c41133e) (ReplayFast.packedGroup 6 0x1c6c13086e90e01093e44b805882df14ac49c89370d9e2f8c46885510f8a54442e184430db6126433740b1849e07ac1af87c303f600f401d81b1014e02c40b780570a32084c1cf8d1d0c9a099a127c1fb007a07ac05380b100b20c9c127869901ba19642388434846b07ac0e5c0571d3105be01c94cc816306c40f581fb0636029c01e803b0a56015c058833d1d321a6411a8c6d0aaa154405f844304c645dc0b7891d191a2f8c49c87c517e62b5436e81ca82df14ac4fb82b5127224dc669816f22f608ba131c04924824c42058c0570a9e07ec01e81eb147a1a9c13187c30636029c2fd803b1d321a6406e865918fa3c341e1813b0da2019c0f1843d0162055403e827684c707ac0fd831b014e00f401d854f00ae098c3538a3d0e861d0400783ff1d321a6406e865918fa0f0c33b8c0b0866056a1e1c36d0a560e7c92687c9098a264c4c689970d9e3234455883b0aaa15442e185c715aa3fbc84f841f11f5098e0f580571d3207ac0fd831b007a00ec29582350aaa02fc131835f2621098e0fd803d007614ac2a781eb046a155405f8551088606c405380570092098c3fb948d0d3235447518a25123a24dc15ac64115aa145c6b888a284c74efc5178a0516ba141c6da42358362029c5d886cf126e264c5f986451062199a0d8c1eb03f6015c40891012d4a1a7c6e1804904c60c6c3d98e89046a3c2c0db924d078620140d88523246a1cdc14384e500323cfc248426383d607ec4088dc3014e44041938059049e328439b881100ae0ad43548812849f53ec46190250cca549211ac05710223a243d9869f1026144c290877883d707ec11a8e95099208d40fd805714fe07ac2d792e104c507ae2648a7f137a08d40fd803d007614ac6dc836503d629f4a59864f02962c4c4c68da1093e128c189831512c107ae0f58db90d3216ac01e805701ba196421a8677040e093c22a899b005e49e451944c9846a07ec2c092cf0d2616bc264458183f600f401d852b0d320fbc264d1f5061207ec01e803b0a561b3c45b885d22c64b4c32781f5086a295a1f7c69900ae00e4b7381f3067a0c2464a83b713262654627885d1c8e07d4326864f0cf238d453542698a565b2211ac26914f20c2411a81fb007a00ec2958057192a264c42e864f2dce07cc553426984d208d405381fb07de5a9401c43ef83f600f401d852b24f62c0464a83b7004205bc4c98267123a24dc367840c84d308d40fd80572d4a00e4b73826394c207cc17a8942846b029c11a8263222a29e2131c23503f600f461c803a846b098c5268309014e07ec01e803b0d3632541db8c4f07de08d2131ca53014e07ec131864f03e6295a131c03d007614ac4da8a4d1496088c18495f711ca1e0c42e8da12d5a2474495890f0d72170c83f956903e613244b0896b14ae213c134826312e108d6295854f132626343678c8d115631b42aa8551046a170c2e380990992107c223864f02da2584474885d10f60c3418b8a4d14f2448c0a342678a561f246ef8993131a265c36788ab107631b42aa85510b86171c47696670132107c0c8844712c223a443d83d50eca0a8c253871b04ce2d82206c8a317ee28c46bb43ef83ea10d20b9c73102e50eb63678cea854702640b68146847721f43b741fb83f608ec3a7802b0a9e05e401d860b04df324c4d0899f134a1b3c41d8b810c8a072438c423b8a9e02ca0fdc02b0a9e07ec0bc803b00ae5b9c30592a3133e26945f1883b0f922ca41cf8a4d06be14620fdc02b0a9e05e401d8b0f192907ce01e83ac81870c4c4f7814680d3033406180f1039214ac3e288970536134402c892d0cd20744002831310f60f540f980a7155220c403441f38636015c4cd87910c9a220a0cdc15b072d065e4cf88d113421b3c2aa816d0b8d05ce31087ed0edd02e605c8fa081174fbc50a406b8132171a014c0290116370440b808b0d3216ac137806b0a76115c2c0406b80ae3a6454183092dce29c40148acd02f2284c035408b80522b3402b808b0b6e5b9c74c8a7113962a0c11183090f5a2adc0bc83ef18a61c42045cb590053015c01e803b00520cec556853101165b9c6c88a5c811700f4014869900ae29c40cd881101163a645419497025a08ec0cb8172825b015c1518e990b6e00f422b8a37008a07cc0968a0f0ad64cbc51040458b621fea014c699007a36dc2d580290a76115c953909103f615ac1c2825113e20d92014cdc110222b142d5805700524b844f68a5d0936011454140299b82204434c803d00ae103474c823b005205ca11dc03d00762a84295823a881b37044088ac514e20bd411186991b6e16ac02b8a5d093601241b2840d005e0c6c22d846b0b7a18142c6864518fa24e466995a88b7b07fc18d8dc110222b1434c80570b1e266c6388c7d224e56a4007894d260e20e44fa458f8636015c32e820d286a10d4a03880a8a8b2094877419b807a00ec34c8c3b13ba015c11187b90b5616c42db833b155a2a8452e84ab01fe24744928c8d176223444a4893909361fc42a8911d0b86271c1ab86430136066c20f83e5062613b44ff440d80b230fc1ee840c808b08dc01e803b154214ac65b80cf22c6182430686391232011441c883d09d336c43b243bf80ae49fa169cac9157a2b0c327871516c107fe32d85450f2e55aa0f1c65b086219da0b2c31d250d029e0ff899312ca)) (q (ReplayFast.packedGroup 6 0x480c53483fd07fe3e5427589cd0c4a1a3c3b781a1038233e43ab86468c4b0ffc12286db00762ad42688659172233d424386d30fe62a641c68c7d0a4e31722efc03b19ca2ad22b0cec906460e5c1ca815b05023e52276c69d1089136e3128739125d11c6107963484f309e407044018dc6332a1a7c99b05062f32149c03b156a0a4c55b87a112fa2f8c3c587c50f92325436d839f14f6059410685610cf90a4e01d8ab5017609e455882931abe2ae2149c2930fd629ea18ec0bf01ce34cc52a429380762ad40b88a8b0f1e059c2828293063a1f741cf934d0ab90c7655989831c8e09e455886db146a141c53441678bf2059a149d36f101e29ec6638471069d09e613c8629052613b4330801909b62a2c0b88a7b063a229a13cc62905261f0c276827914f605c45458283080250d213cc2790525136e31987f31cf90c763f98f30852700ec55a87a1156e136c55b862909da0a4c18e8a8a85271e1c330801900760a0ca1a8741179a0a4c40186f11035136e4be8be30c5213b4330831d15160a0ca1a927f0e822d8c41386d309b6019c36d85df0f8e2ba41cf816514f50c764bd8afb12fa00ec55a862909da0f6c33090a3062229ec57f8355063a0834534913325e22bb2314c4ed07b6198401d8ab5157218a41418bab156614144bd8ba50fce1c4c37886d28ccf00ec55a8c07154918a620184ed8cc218a4545817114f60c74106827909d9199669f8a6884f31be413c44ed80762ad455b84ed1f6918a6330801900762ad41418ec9272a0e7c0be907b09a60cc422c86290cfa4d3453d427984f20834adf84590015190e0de80fb023d18fe0fa91a48a5b0f741d0830912fa25ec61588cd15f63f146948e93065a00741bd80c903320524472887f0a5a1f02314d24d08b219f41068341142d114e070908908a5177e3a2818701d2240c2ef41eb8d3a07aa104c311074e3a4c7ae837904320822307c03b18022ad22efca7b02e22a2a269d5ab0a190dc6140827b06e2003c256926d09a5177651584a48b7f203c3818d57245a138c9ad42398206216a0eac3e70edd074e34e865911310646316868b0d12074c680885a82e30f741d08505130e20e4209830b12fa30ac1968171047243c48c98ced119a0de46d481d503220264817423984722aca2decd6115310d3e545823980762ad41d0832707ba1e844be897b130e30ac57d883919da3a4c20881f5043208e4173834f14d1163e32987c08b1b00ec55a8bc100762ad42c68ce514f5163601d8ab5112e2a2c3d0897d1762163455c87c5002643e436d84d115622acc2a8865918fe1e0453483e915fd163601d8ab50f4225f45d887970b1a0c6c29387c50dc629022c6cd130aa116064bd8c5f1306391c64792751d3a452a0d1c10506aa068c6c542df8642583a16cc33f05b200bc16f45699542339454f42dfaa722f9c16f4547932626344618ba50fd25282290d05f0d020e6a289c6051ed24ce42ef45078cba1ea2229c0e10ace15a422980df00cd097673e85ef04ba0c8c30744f9940e25d2276c6db20f6383407491608927012402b869913be16c422b8a3709260d9429d8469277227c481b42d787e20b5c2d88457079a1fac2b3425d8bde09743e9948e89cb2f8c468928e899316cc388447d8e923a84159c2b30a2911c69a7934a88ab0ffc1fe800f0e7a1bcc2388b470a16115436a44718de61e14369845587061f6221ec7970a8e3a24007855f199d10d687e8a9e88671f143e49299054213444bc42859256264c14243c396fa21da199c987107225ec57d83e7085a104a0cac411032a1062170c97b174a0fa45d68c9313062cec942824315fe02a43b5877f062a21b4b368579020d090e11188be803f007c011824285bf296c5488a9f156a284454042b585564eda10bc21721290a26184913084ef15b405f833284cf038c1558b6484c73c844b3424f893e170a120c985107625ec5d28746846b16949ed4231838e377a0d8c02b076e00bc0d881fb20de37c20d8c02b00ae06c430280a70b3a03d44bf41fb82f229446f592f683d7084484a41b19be200aa0b7c2831d923c9c3d540b18f8223f2034c09706a900e6118823305be0b847ad402f8f8607ec0f581b1016201a401c8439007229642d581c900ae303c5368223009200f401d852b0d32052c017833d1576116c3278691128a252c5d8883b0aa223ac325414b93da051606e86591a560a0c4e986d305c208ca034c1eb03f602c42d580690c0a3af402b8c0f007a00ec3068609036214ac0a287c9132626643678cd3107205bc74c8699009200bc22d8235067a42a436e852b0296128c3278e390d220c54222423580ae196421a847d0f2105be01280210ab105160fd81eb036202c40348605074e01642d58ebd00ae0e7c98385ab00ae303c74c81ff0d320124017846b001e163c8938c7080d305140f581fb036200f401d852b165224e449b894110761b3c5f188d1107231b42aa80690aa1051611a80b103d607ec01e803b13da292c0a2831b00ae1a640b786db0dba295c63e8cbb133505be11182f50a561f1446b8993132a26640b788951c8e20e412086c919f20a24021416f89da13e4883414580b206c40fd803d007614ac0b7864111da14741278993132a26343678955115631b42a885c30b8e438c0a28143083e111c4b088e911de0f543b28053094e) (ReplayFast.packedGroup 6 0xe8c1d282e70586145c4218ab30e06049634a8774806f2eb41888037000220b2046c08d14f60494545831b03c1049609280b1156d0786160823f011a29ec55c9133154a14144c28c25063a023453d8125156e0b040518a8b0a0a25f45f1823f2ad6366c051803b2c8a0d2410981e106d50b0611f8125156e00ec55a808d14f62ae44e68a990f4225f44bd8bb117c62bec62f9299112e1f243e28a8b073e0ee418d82c1017e05941a2834904260dac08c805f0aa2134433486b310c6034c04d8095012e07fc43891ab1549017e293805f0f610b0601d8ab50f4225f45d887f112da1e5c708423f824a2adc01d8ab5011a29ec4e6878d0cb22ac4282897d130625ec5d88be3106a2bec1608a992532225c3e487c515160e7c0e28367108208fc05f82ab2da6499c4b68c0b109a0f6c8e4423f807629ec1a2834903ea084c534823f06d50b06282897d17c61e343c5803b13e207843e4839f1c2d0a4e4f8866d2aa10a3e2d2903683c316cc81b4125811a29ec01d8ab5139a07845458125073e40f426287a106220f744be897b130e233457d88391a760de41bd841308220a3c04f82a6824b2ae47108ab3024a1e343c783070f12368c1498a55039200ec55a83dd139a1e844bd8985130e2bec41d88391a76105c6d8841301ea2bb407d82f3074a210c324860521910a4e182829314d2084c41f8beb0fba19f42278d6c852700eca738ab4824b00ec55a87a512f62bec55c812514aa11dc33241259c422acc0e4829314d2084c1a480bf07ba14144bd8985130e2bec61288391d26049420b821900820b9c34e8256852700ec55a83dd2715078655c808d14f6009c4078ab300760f1c18d8ab50f42260c41a81e114aa11dc53482f50c7e0f1c18d834901c60aac5f58be90cf9078601d8ab5011a29ec1e384fd15321e844c3883906362ae4013880f15660db43e189cd0232072414981e10532105c1ed8c0b2da6286470a83448527072408c803b156a1e844c388390636104c7ef83db14d2302c109927c83c31e844c38839039236c44c2883b184a25f45d8864b0a36147444281750ab6499c32182010f961dba0c8c053121a00fa080c80f004d0316073944e8163127428240a38526038204ec7dd073e4462046c5df156e00ec55a8ab9139a0314327808d01622acc3cf87150dc21b7c4c1897b1c8e2cec57d8de30612447c2138b9d28963b3c08080a3013a33fc85b83e7076a1024421875e82e3196c5a541018f7e222433481fd076a2f2a058c17115160c24080408d8612193c01d8ab502e22a2c4e6810115661e7c88f8715011a02c44be89830a3a146c001809d12a2391c85b8f3d04160ed42ee410180762ad4407843d154a4d442de40b18c9e1e7c38a808d12fa260c28e851b12a22cec79e86b71bc62c2421284a503b202c2062c5df156e00ec55a817115162ae44e68ab103220bbc559879f12fa260c4bd89871856391c57d88390d9203141ed83fd07fe279c7ca84eb061233fc90d919301ea08a408081e111ca149c19b8aa50f2e11b413f41e18ca21a0c3df87590a3a19a2080c79f12f6028c0808da110861a0c8a540c59572177c55b8ab10322078418480c507162a6437c82c119e90e2e0b88a8b19ea09e673e87d104f10ca63ee827998c609ec75040c580762ad40b88a8b05de2acc3cf89831c8e1b2459d89cd0e261d0412287590eb615840c781210a3a146c423841b0ede0c1c1da90b7018a3b3c41241e1957200ec55a81711516177c55b8ab105de2acc0c8879f1306391c3648b3b073e078438982451af61d643ad818f0a360bcc3b7888b25162f2a0f0c17115160f2c9ad8b1515720bbc19487d50cb200ec55a817115163d6c262839f15661e7c4c18e470d9225ec62f8b3b12fa30ac5d889cd16221b4412f8281070e0e2c25684b109ae003c04a818f166a2a9422a880b0f22181429382790b0215ec54c885b08c255a41868653003a07840fc861e88ab00ec55a8787061242dc88c80bf14162db2194c80516a22c72177c737101e1bcc17741919562177c55b817115162ae436d819115661cdc40782ef9aae1154402935b07961e145a88f48832300ec55a8171151627343cf898312f6261c59d8afb10720ca40c883db07fa0ffc6a989e70822104c68a8f9505de1d4c0e084eb06123b3c67f876f109642dc04b901e83230ca401d8ab50f3e2ac455b8191061200ec55a817115162adc9ad84c5079225f46158ab1139a0cac29a8a9904f23a844004535853e25f46158fc5144d064601d8ab50f3e1b6c0b88a8b0fba0644631827b1d422a6418482c180762ad40b88a8b18c60a0416041918db600ec55a817115161f644bd8c5f15f6260c59d897d1856273438987ef0fea1d04122856102421e3c18390b706560a7c9018625154a01bc0c88535012e2b642bfc9bf0afd18961748469143a2db2194c03b156a1e7c4c2883b12f62bec4c18e470db62ac455b8171151627341cf83b3076a18941948713048a063c09083072406210c6ee4329873e00ec55a817115161f743cf897d1762318c140827b1d422a6419482c185821b4432687851ac2202c2af8aa4858300ec55a817115160a04764879f12f62bec4e684d906e2490c40586050abe480c1608aa48c4b0ed41d9839f00762ad43cf89871072261441d897b15f62ac455b817115160f6c1848aff19fe))) (q (q (ReplayFast.packedGroup 6 0x18405b83c904f6019485c8389035e180205bc27b072a0e643c6832329a22c1421b81ac80c3015c29d90b90b4e006c06e86c103021b1436193790ce255ac319839900c2019c5778f05016e03b42348a3e81db169c29d8057085e16642e98a0e816f169c29d80570ace3a0c217905f0b3e16640938a2d287901860308f4501d9006e06e8f5b01c206a413d81150f1a0c8c00d85a7016e060465180668303139c12c40b78da22b5c2588a0900cd006e0d4811506461e3406e8f5b04f6038400d86d115ae12c403385b11411006e0d4811507260e1c191878d00ae03747ad8131050203841ba801b053a10bc1c7868704f22bbc31a856d0702060405b81b8871f0454191829d085e06a43c6805701ba3d6c09880e10b6209721c0c5b50a7d0a760d486c7022a0a74191437583521b1c08a832308ce0a76224880884bb159c50684e709b21b4208ac0dd1eb606a413d81150b62114a08ac0dd04ba0e5c1cf80571eb6038474681a9026200ec140827b03163a840338029022a006c14e80bd089e03d483b8861014e202c01584090f910a760d4805701ba3d6c13d8ea104ba0384746829c822b015c06e8f5b035209ec750825d072e062c03380e11d1a01f408a829d896a280208ac0e1022a02f212ec1a900ae03747ad80e11d1a09ec0aa80ad00ce0974271850e84bb015c06e8f5b0ce23a34056813882630a0413d813126ee4ce4007850b230a18f41c98f32835303747ad8057035206bc3c68fad064506be7468161073906a606e8f5b00ae06a40d781e79d1a02b41ce41af835e06a406e8f5b01c21e3418d83230db210c42b385b5256e417c5c541af835203747a281e7035e2bbc30041af9eb6318c369924d26b61e3432f80ad140106a60d781a903cf139c26c86d4835303740d78f45035106be06e8f5b01c20dd20d4c0dd1eb6038402b81a90c664c6422886010ad906a606e80670f1a3c0430081398b621ab206ec13900ae0e3c06e80e118f9037609c839100ae42e429e838f1d1a19840d7806301ba143209cc05703ce097409c90b90cc20a0c48180dd0f5602349cd8bcd286a3c9c1f8874a830b0a0c02a83308273079c02b84551d1a197c1c68139080a07bc36c8437096e4dc41fe863a8273015c22a8e8d071a0e0432f80e104ba079c01d83db08da0fc473e816b1ed24fbc0c281390fa2519209cc05702d600ac3f489a51076267c46889a1116e3a34183865f06da58540c683fb017e10fc196832f053a06a436c871302722b520d4c499084e170a0c2c1a9030a16d40e6446d80ae1154746838d0cbe079c01d802908da1b6436b871303de1b6c1ff8973005511b602b84551d1a0e3432f80e104ba079c01d83db096210c425b83fd141a00ac014836d0b6a029c3f48547134a1f1441d86db0da610fc3898ad52b3e04e21fec3ff07fa006a22ac0e100ae09fa0b5c80d1cf90456070844f022a16d445d816a889f169c62a425d83ce00ec025802900ae0f6c12e878b0a4e038429d8903073e0f145c4871303de0ffc01587e7133e2f8c468844f0b22126405385c2889f3124014425d80ae39320f7c245241d079e01e8131080e079c16d8c61249a12cc98241e780ae14f485c8131007a0f6c203920f03de17a425d816b00ae14f485c825d007a079a0f7c03d0056015c29e90b904ba00a499c95dd03de0e7c02a87c91eca26342e88ba50fd2029c611963503cf079c1b287bc87b3062c1ec416fa21605ba0b5c0e10b6a1c8a09cc60b0a62478c4d288870b86171c41d89a110ea04e4a3386450c8205ac7c084c710f619a2213c53115a910264c98997191a20ec78c8ad487f32ecc54e43c183820fb4209438b8ace076c2b64359908e10646d883b3128d0cde02c8a90858727c4161431d80562b2a182c4a3093e268a0b9c1730fc90b860fa800a85730bf415c4195876a0cb2006c2f5001a10640ca81c71086140a166ce210b7e1a5c1cf8ef0858715b42c384590cea56fa14cc68f24e108fe3788c7e83c31d947de40b18de21964720408d8cc24b5201dc08d0a0a25ec5d28ca9011a02c4308803b14f614144bd8ba51dee4a1495d876b10da1d944568889130e20e457d897d18561f8c38e830925d233fc595919304520bdc0fe8417065e07241d540b18a0a25ec5d28c93011900ee01d8ab501622bca062c23f0c8902c65d280b107d20232058c08d1dee031452a80b10fd21f9c5d6829903c22ada14cc1c900762ad404689cd0f422f9c4c78985130e0ee441d8839082e0b0c11fc8d525661f120f0c1c900762ad419387c30f4226144c3883b1072105c20989330532234c48283c1009e192c3aa851e818b02c4545831b064e023401d8ab502320fa40f083c7047e031453487a312f62e9477b82e0847f00ec55a808d15321e844bd8987174a2bec41c8ef719361f9c5d6823f12da026e166885f00d2034c0ba955a80d3026c03442cd90d21d941d582cd06b108fe3c0823e858325b4933823f8a5e20b20f0c03b156a02341f489cd156e199c11f8a990f42332c4c7858d048225ecaca87c9174a0ee46498bad03c108fe01d8ab5011a0fa4333811901622a2c18d93b32762138c92680c514d21414307861705c107863b188d507f225e2058c03b156a02c455b808d07c61e844be897b130a261c1208ba515f620ec41c8aeb188200dc38983e3139a07246aa84170c96) (ReplayFast.packedGroup 6 0xfa43f0801902f21ec45b78a77002a50240bc801900ae3a6456f408b992201c600c80a719250066038801902f200ec00a85ab0116023c4f68029005e271454d8eb314ee294418481b1076e053c3e48c4f2a7a072419e8a9d132e032c4ed8b610dba20ec1f383e50522253c4218cf2811736e4038801902f200ec00a8365009600a401789c51536299489e8a9d029e00aca0489731bd63b3450986e51bce267c3c08313062a0eec46883050b8501c600c80570b5e4b8400a879b1d3201c4014802f1536299453b83090b2607a418e814f153901c61f8902d04b5006602b80710032196c228808b0696414434c8fe88117169c038853b08a215ac504865b00ae55ac95b40718a76015c93f80710a7602ac147407180e20c8c2d3853b002a02f403a80df01b6198c34c89ad011600f4712810b09261c1c0f5408ba122283c30082510302085a038c53b00e202b414740718a760efa035ca4b0956299a00dc179005e00a41f8804b002a0cf41f487e7134a20ec01d852b06da1e6c3058b2901da03748db8a4c802b00540a5808a802b005400d8029005e01c4045814f153a15c44e2817900760db402b8a77061232541db953d132626544c689971332313c4618cd31c8e22ac41d88392406028c05b83db00d61814304880b0ed61dbc389888d10fa0a8c04b80d51d9e0f0a06ac85d0b96075c21587c0812f230c0008097257e088c94981fc80d7035429c806a81ab045406a8cf30392147428d835881ab03cc06a4115838e05b432384190b8e146c3aa877d0a6e111434540f390be23b43b240b794ee40a44f380691aa6035497d8106814710b41f389da8117006c014802f002a27140bc803b06da1ec40538a97011629dc1848c95076e54f44c9898d189e230c42e88ab1a02075c2e385c3013227cc151408b802a006c014802f02f21ec40538a971b22072c5284071803600a40178015138a05e401d86a706da015c0158deb2552324c4d0899f191a2f8c46887c9192a0e7c1dc83bb14ee0c6c03887b1147a2a5c2e385c30a9604f42658a51072e491c3348361080e21ec1ea8345031e03640a3841b0206129c27a858280e3006c014802f002a05e40158deb1926267c5f18c9514ee1f241cf831b1bda051200dc015011601c401586f907e2028c00d87dd0ece17644d0817907e2012c461802b06da1e6c0d2803b01ba4ba4295957c8037028c00a808b00e200ac00d899b0df2012c1f8839f079602dc08a86b10bb2267c4688179007603cc09e911d03f629da079c323133603cc05e80f513d2242208ad35b00ae197c2588e0b0f2102de1cf80a3002a022c038802b00960fc42ec817906da1e6c4d089a70d9e20e41fc803b07d2104417a8a611bc20372038c80d0b2e01c45168f848147015c3cd8605016e028c18e40b7802a05e4305803a811702dc00a804b01161d9c4ae880d005603b60bc87b100760db402b879b127a03761848c9313d226bc6d589a1133e2dd40ee88b711a2171c2e1809f033210ac3e0887f054606540a3408b816e00540bc804b07e21e6c04581a503e60c7205bc01502f2015c3028f69014736cc4068071100d022e1f8830900c201f640686fe80c300ec0158061116a267c2ec40718e820ff2030cf690f6200ac09b85d913421b3c43a88c3191a519c4fd91bf0afa188c237401b802a05e400c86610506006c58a8aef1d92240c0bf815112ba20340f7808a803700540bc828300760cc43eb880d0056182c00a817900760a0c19887d7101a00ac2c8849900ae42e45e6808d0a4e19841f88f35133e23442e6813d231e4e5200ac0dd00361c4c03885270a7a028c0708ec9272a05f409e801502d62bbc015906f0b2232a424c90e1133d005606e807101c214f405b80dd00e2038476480610052029c29e80a3272a04f41cf8527002a1b6c3e3898d1156171a00ac5b101ba01c407093950a7a1644764817d002a01f48f9878b030a01ec02b856f06820b7c6078232816f4e54764817d02dd01c6030801b0e26037402b90b9016e01c4191863302aa05840ad86cb048a0e54076839f00563da408a85f71bce00a208ad35b0c0103b602b90b900e202dc05681390c6501c605b80dd00ae3a3432f839300e21b5c21880ed1e8a4372076c0b700ae3a341c9865f00e21b5c21884b1093242e4093831b027a0e2c01d806100361c4c300816b00563da42e4923b0fc901c605b80571d1a0e4c030801b0e26037436d80ed1e8a139c5778029014e18046f2807081db015c746831b016e11242b6856702f6076a05bc057003603740d48e8d063602dc362839900aa11442b68567030e076a05bc05701ba006c0d48e8d016e0454287844d01da019a08ac0572172037400d81a9024e02dc746831b0cbe4adc2da8115026209ec033844d163104c632f83990dae2dc42188566824f04c458241159cfa14fc3ea8ecb1d4102de2d8805701ba006c65181a880c3006c06e80570a7642e403080b702aa06a205bc53b0b4e328a030c06100ae14ec85c801b01ba02dc033844f022a049c0d4c3231ba218ca093c0570a7642e403080b700ce3a3432f844d06362c6208ac0ad1d1a197c2588ede816f018402b853b2172169c06e827b016e159c74181e701db1e34191843129a102de02b80dd0a76169c03080b7079209ec03280ed22a20c8c582860081db015c06e853b0b4e)) (q (ReplayFast.packedGroup 6 0x203c04880b3017201fc03d82db23e6091c4058605006a16a412e4035807a00ec3ce897d17622f8c46880350b8614ac44b8aa081731cdc37880a70cb21b440598797007a157c40580b923e659ea05cc7970e6e202c37880a70cb21b44a1080b38f2e2cd40468281001e266c2af80b281231bc439b86590f2e00cc40786d1014e00f405c880b200202441ff808d07220e0c1c6800f039a266c89984b70a1212b42d185fb09a64c240c640918f2e1cdc05c880b20021bc432c80a70122035634a867881731bc439b86590f2e00cc40780a3014e18142af8281185d028e00a873701721e5c0518a5b03921bc432c80330da2035406d812481d70edc072c9db2066377a06dc0150de21cdc32c87970066203c56480a705a20a942af82ff101608fc1ed93f913b5035601e84d50a021db407240b98cb21cdc37886d1007a02e426a8501097a1a540f140b9802a276432c87370de21b4424c803d0d4e1d3c06a8ac9017224ac4438e410d9e265c0768a9e814700544ec86590e6e1bc43688499014e00f4353874f01462a7c06d80eb01aa2b2405c892b110e1b3c4cb80ed88664f02075c7370de219643688695007a03aa06dc695007a036c075c4d50a0203960f184bc81b716b43ba82d1054a0bfc0238495092e11ac8f940d5814e1bc439b880f0eed02e600a803d00762aac298835b0b8502ce25b85092c6a168a053c6f10405028e37884c8811f00546698c190f3e1ff203ec323033501c636983710da1018606b80bc80b31cd43b0895e80af2bf4556404b8cbe57744d4404580f206dc0d985eb2b2e02f2017c5b3146d00ae1e384fc805302fc0728beb0fba15941c28d36803703ac00ac01b002a046403040158036023c017801500b21e6c025831d008a0e841ee802b00ae294c7fd8d5311b6428c1d880288037005402c83dd0036230c7b3879b00960c7401e803b0a62023c72e80710d0a2172038c8791b25006e3cd804b063a005402280590742264c3e4801b005101860178a5303ee00aa025c01500b2018479c804b1341018601787e1005609f47b480290c2605e2025c045011e005472e88c3237e086445b804b00b20e841ee802b005e3ce429989a700c220e47ac404b808a005402c83a107ba00ac017808f1cba1e6c43c8cb1017226844cf89a716ea36ac45b88cd214620e410c8379005210440ec82e700c2012c309803b0a6225a2025ccb113420f74025852912d1018634d801500b20d8c12a81f5123d0116047802f14f2005402c83dd0056397402b879b008a0c7401e96e716590116047802f0056015cb73843e80570354015808f005e005402c803d0ce600ec00d80291c5a06ac29883ef00e1006e01e802f00fa006a017cdc1011e00bc0308045005620345018070808b00bc0308045005220346e0402f802a016403087e10ae2023c72e84c1005200bca9c87c91326266445b88c31072029c1ee8a77065a028c05b40a7802a01843f084c1011e00a4a9c87c9133220e44c988c3116e1a942d58e5d00b2015c29d824b1b062de419681f507ba486c6948f5d017e086407a82e70ad65a2c5bf4061811e005402c81df00c200ac0e74061802a2bd4047805903be1ac40bc8acf05b1012e3e68a96805700541f88029011e0184059802b01b6187472e804b0b4e278c0d88d828097023c00a8059014e012c21f40db81660356047801506fd02ce9b6806187e200a400a80590f3605e401d90b1063a5a94030408f80ae3a640474097807a00ea047c08f0d32015c1af9537258e14641098f0f012d023e04783f109260182047c049011e01c416b80b3101a370400d408f8396023c0bc8061002a1a643974097802a0164014802f074e225c4cc8839012e3adc6db869f23a1025e017801500b2225c4cb883b14a207240538644811f072c02b95370092023c29d85b10d32555a045c6b714761ad2038c029002a016421c914d08810186014802f002a01641ee833e809742bc79c4045805e005402c953f14c9006e00a80570b16508450f401983ca04ba00ac04b0f36006c18e936d00961e6c00d831d007a006400a833d00c200a40388aa715521b746fc8945008a08ba038c79b00360c7401e804b00c201c4022c69b003216c4022866308ae208c1288a0c80e31e6c00d831d007a00ec298804b00c20064078811d00e2022c024808f8b621a6451b408b85ea1e6c00d831d00960184014801506960fbc4a140718032292c34c812c80c320345ab404b8f36006c18e8061005e00a40258057101a20dc34c902d1e2d0186030879b00360c7400c801500ae2a6c54e80710096162c4068a7707b620dc1848a2314c901c600c803d1ee22a5c00a8a9b0f62015c014913d1b222994b738a5080c31e6c00d831d003200f401d83f1005200bc54b92cf01e216dc528401b803200543f0807100520fc4214804b1ed2022c030808b00e200a402583f1061229dc0d286990035022e00c801500e20fa401483f12862269c41c89a119a6230c025842917ae1f847b4833d00ae1e6c045830919fe2dd4047822f2406279c8288a531aa647bc0e483b3108630f2047c79b06da00540388029085200ec00c87e11ed214c406e808b80960fc400c81a5090e0112038c0711342267c4618be30116023c04b8c95002a1b6c00c9255099210fa04bc0711342230c0478057069654dc249408f805e) (q (ReplayFast.packedGroup 6 0x1e8464f846325222614230883b03b6190207ec0d719962a0a041c99b069e2c94764407d8a561392031c6770cfa1a744c8404180c6035c53f80fd00fa298402082230c3501f602080970106035c023869d149a07243d2897b130a317c612883b024603d40938d9d0c0a01f440f412794f2343c8bd96e30c9103f60318041012e035c041847901fa1e940238985149a309441d81c9024603d40938caf14f1049e06b87971b3a18142d1807d835e266a031c09701ae29fc04189bd00c61e944c18985130e2cec41d883901fa1a7409387970b5a16945268a7703922f0c4c48d9d11da192c06686050a2e1474248884708b611a420b84191bc60f6c1f0839f14fa202c53a82451d9201f2093c985107625ec62f8a791a1e45ec3b4845b14ee12442d9851719e6293207ec0d70f4a25ec62f809701fa29e4687917b08c2049c2d98d9d1499049e53c85311a1e035c3d28985107625ec62f8a77024e2f0c6bb8c5d1fde0c9408c909f10cd03f62d680fc80c7025c06b808300c607b43cf8a7f12fa260c5f18e47106a2cec1038517091e116c2358de314fa0a3c36d87c502210a3e32c879714fe298417a80d7051e2a0c0798be72a7200cc5928a2d01010a3e530863f0015081e5308a7f1bfe392436d87131aea196436980331322002c07941ed812e035c0418a791a1e1e7c4bd898518be20ec8bd845b1fe2123a031c0d7012e1a748ce84970a2e137c2928a770f3e1da44c28a7910761e5c32580631ff9020e06b844308ae453c53b40638d3a035c896919d0106125c23480632d6e137c33f8525040e29dc4cd9635178602fc6224105820a07b2145c52b231509f63ad84cf0ebd09e6303840c814f1e0405341358efe04d2038c08d00e109c62dd860084df16ec2fe40178b76005a131c5bb0bf509762dd84c2807717a401d425b8bca00ea0b0c1610075055e0ab803a84b317b401d42558be200ea128c5f50075092e2e9803a82b3056401d415f82be00ea123c5d7007508fe2f7803a847317cc01d42358c5600ea119c4b9007508c6313803a842f12ec01d4209896600ea03cc0790075080e2a1803a83f714f401d41f7804224b200fc01f127507ce27d810a83df2ddcb3641e98b5a48fa0f3c77f13d506fe0df8336832f14ac0cb41e5820a08e2030c99b00c1017e34b8488807b00f402f41db899a22a20ecc52b049d073e010827080671e5c01941cd89be2b6a011c02312d5072e0329534837300944b041b78f3a042a0d9c571046906c629d86bc835f19742bb41ad8a760a3a0d5cc77025d06a62fb912882cf0c840b3413b8dfa04ea0d2c5e3007506762f5803a8337132422b85b3104628246294061ac6a018200ac0152135065600a8434831b00542b44187802a0d6a0c2c01507a5060600a82d282fb00541564085802a0212049c0150125020600a808082f700541454179802a561a0b7c015226d05ae00a93f882b70054827414f802a545a0a5c0152691052600a8a28828b0054a0b4139802a4fb209bc01506d504c600a8a6e825f00544ec412d802a2062093c0150b71049600a8abc823b00545614115802a2052085c015159103ce00a881a81db005455540db802a2a7a06bc015150102e600a8a5a809700543cc4045802a02e45648035063a035c302860b0076150c02287130e76024c802815f07b617ac2f292b509661b346e4925127f1011600a803515922a7c05c80d7063a182c01d85430c2e185430289d901b6264c4c689990d9e22dc4618b9910720114548809307c60e9c02580f3027a17ac2f280ed096637240e8806702d2042c399876e821721f4428814901321552079c01515220ab41bd40ed802a0c7454883e30a862b245f785eb0a9217942598da31b92019c6b58373224e003c2018208809700545648a91074e00d418e83e30c16179c54040458a8603b40798967009601146e483d90a920c8c1cb40f38cc202347a582830642526c0ac839b00aa4dd2022c967009637241ec854906460112076c5430636098c7908dc9009617ac25995bd249a0112025c15900960582022cbef248e1524022800e81b7005401a831d0c1600ec3028ac9112e238c19b40d7806a0c74649801501422764353874f133e26945f1883b0f8a1f2432083b9099e25e205cc01515922a7c01a831d13b21a9c3a78aab06b614a405090ad066e02e401d8fd90772035c26286690c460b544d0899f0d9e2f8c2198d7881af00544ec93f9077256f41ed87e9164626844d286cf107635e4b33864109de0a6205cc035063a1d3c13740b38e322efa053c5c30b9606747e440a392fa064c6fc40a1877608c2048cf6d0a6202848458883110e171a02bc1c929dd00d604880b302320bbc05382810e6e1bc404680a3006a19643688499007a00ec3a7805707fe003c25b85010eee1fcc319852701c21e844be8bb111a2170c19d8f7117021c6202bc37d012202cc17780a70e6e1bc404686590da20dc40518035007a00ecabc91f309ae0c8c269850b270a0e5c06b8787073e02f43d080f512fa25ec5f18c5f0f92015a059c09105de028c01a86590e6e1bc43688499007a00ec3f086a70e9e02c459087a112fa26145d88be311a230942e1946706763dc421985508123196439b86f10da2029c01e86950cf20f3c158407f912e3dd201ac0a30cb21cdc37886d10932029c01e87970066) (ReplayFast.packedGroup 6 0x4dac19b812d07c607246a69007074a2694052883b2565029e3f080cd014e05bc6a940a7807e042c09280a7039204bc36d81390322133c11f860b002a30f2066c0cd066e00fc08586db11b22e940928ecd047e0a3c9ae40cd9c960492053c1c90fc21d3c0968b571ba60cda052c74f025e029415082ac814b0f8c097874f055a355414a90d6807f0494043803f0172029406b8c95178e2632052c7e1024a0d1c098801502de2cfa01fc7e10f86049437186e50dba0714043812f0db607240528015014e0e7c1dd809300a6243401f40cb8d2e053201fc31b024a00fc22b8e410a2a24d472a865b00322e947668160814f1f840fb40a5839204bc06b816b1bbe276c8fb86170c2a0fac0658946810f049405280b9014e0c740668131010e0a941f481c90f0204bc12e8337005603bc08586dd0dca276c1dd866900a608d4486817684bb07240979007134a269c41d88392566072414d9363210a104c1d282ac83ef07240b78d4c83230e7c1db87dd021504e61d983b5055903be36d84c5099e132c371810b26b61f7411f860b0c8e37dc2e14087814a02e406680a70392049406d819101ae077c06780ef010e133c2688c3481df0a7c1508c4d0535021e18e80ef061e1e0404381388323036c053831d0efe049436d8191038a0474096810b0dc21b7c0fb41918e9e029406d80b9019a04c4053831d03921e04092812f0322353480382a11342267c4d289a70d9e2f8c41d88392566105c176825d18620ab212ec8d516510646053816e819b029c18e80a501721e04092812f0db603340e286e50dc61a5c0c880db01de035c109867f088615444878bb10d9e2e9449b8993075223e48034191819a071434b86db02fa0a940a6c21318fe0a4c33f40cd8216097415280db0216029c3c08125042605f418e8a19017e05bc0a640a7814a0c1c36d817d0612035c0668213014e042c01592d9078e2864a568d6d2da657d403294b0814f0c2406b80cd04260c54189831102fa025c3c08125025e1b6c0e2869718fe19fc221829301b6029c2a840cd8612035c0be831506260c4405282af012e0c1c09286db026e0b5408582b30dc61b9436e80b903921e043bf812f01b6029c67b805b126e03340c842d580560f1c169c34506865b4c00c42b38a76169422b8fc11caa28241e6831900ca09c2157c097014a02e4131c0f101d909760be802b0549091e0788096814b029406d86db02fa0c2406b802b021613240e2420781ce44cc149858482ab11ec09840c3933616741748470814b030c08580a5063a0494103815502de401c4d388391a29081e3c0877f060e049426284cb09a215444878ba516be00548038aeb0d7e0f6c19b825f26b60e520aac10b063a1dfc36d816f0272035c0aa874f025a07de0138207066d055609786ef055a255c4ac81c7046a23fc0bb413982160c743c0812f0db60c2c186830f02721d3c80382ad13421b3cab44139866e0c7408e812d0272440c3ec89a1133e4d6c36788d103ee08e2061c0a5063a1e04092812f0dca1b8c061830d061e32544c9898d132e1b3c5d2883b2ad23bdc80383a907d62122061c31d060e049406b801502de030c95a8131073e11da061c31d02de0c4c1118247200d02960be80c30612035c04b8119025e049436e8719128a24dc2a787c304c6071405287810efe0c1c36d836d06260c54053805b0aa202fc22193871caa07fcb1a899b017a05543cb843d026209743fc8d270b45097672a899b03fe025ca46806705661814318864104ba0aba159c79703d1029e372890f0d9e22ac4c9929906ce0c1443d80a6818702942a781250db6042c06182a58612035a0fbd5690aaa07dc2a840c38efe0c1c0be8097078e4b640ff84771c4204c408e80c301c6036413784e31ca9030e17a8a1903ea36f2052c7810efe03b40c382a5063a025c05286cf191a154404884d1203a0c4c0dc40a5812e1e04092892b1272171c2e18fef1312128c0be80a5025e0db406142a5854a0c2406b818705661f84085818701da1e040be82d31c9e46b2169cc8d0af613bc3678027025a15443a7901d03b50ace4d080150fc90ac637086df0cd10ab6029895b0ddd0a960c380ed024a04bc36e86e50dc60284029870f0d66243443283090142046409783150062034c6b18c891762117449b95cc848f1e044d0899f0d9e334c5f185550aa2307c3e4841d0a9908ee0b082470cb61e420a6c14d0aa905de4d2883b007d0066630924700310536a13890e810f0fb41f58cb7010e182c30a823b0299021e06781c907da0fac65b8cdb0c72185448c8087076a05da11acef70e5a1f9a118c2350462003a103c30b01ae1e0409787d9207a1f5c11c860b1ab2081c4cf429d834a538c01d428f835204946b480ec844f18dc12d41c1838e07044a3420791a219ac46888e5223a0c5c45241ed95522a9c36e8aac838b049436e811c82471e5c0d485a526b638ec516832881fb119447988f7104a089c3b04041808203f4091412784220ae2091c09702461c0c71080f91d36062c03382b304dd048e7f980d681fb010401a8a7d01ae26f404b836d02462a0c07e86e30dca1e844be897b130a2f8c57d883b0f920eec1b381c50d1e21ec093878110ee480c114835307ce102c3b786090c89049e46888c912de0c5418280a682471d3c06b880f26a210f453b8a791a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x317c57d860705c902ae2d2853b2122115c0d6869d1436098c0e984f70b4206bc00181b10216314c32d909503d602ac033859d0a461a8c302824d2d721dd438987f51bca0c7214fcecd06390a6e5ea823f03f61f840968c59034b1f5c3ed82b7034a096c5a8969c846708cc0d242958d2e0fd2149cbc302150a3e10486d684e705641348f4b02c109a610b865f0da1098e0e9802e84bf0824aaa42058f1a197c0b0839a83db0a043a186d2821f21dc88687c081bf08240d2404798f60a84359402f88ae1a74087802f008e121c0da80bf01be10ec33d870d0d0207b405c80ed030e081404b85311ade444c6994205825a1f6a0f6c047090e06d406f84570d3a19ec0fa8ad1017e043c63a820481bf011c2438507036a196c06f8beb0fba0e7c34e84570cfe07d441182c3017e043c0f68d4f040b010453e8a851abe29e20f6c047090e141c0da865b01be2fac41182c3021e00bc34e8457024a047406b80b901da061c13b88b3174a317c6b9831d0956025a023c1ed008e043c22b801b04be08140f5879d003625ec5d2851324c9081600d825f0db608143d0425f824a047408581871dd9081600d897d12f62f8c5d287c5283d07b634e882308ae1e4c568878d13e215b46dd8d7c808f025c0878041040a011c12f853103da332a12fc047021e01040178309223e2a9c52b879f01fe25ec56c8d8715f626fa023c10f0082081404b8125023a03b4327853106122174163402f8d3a011c017425d866e2a24298911e840b025c0858aad157e14c4184911e821f208c2d284f70a0e06b434e81b10cb602ac2ce8605143627c408794d30fca267c5f194a71852042a087ca1b0b4a13dc28381ad0d3a06c432d851108b602b422b89f10f1a3f0405f85a1040a1a7400d8097008209c403284e71e4e2dac33f8e5d03ea0cbc96f810f1171081650d8507035a1a740d8865b13e202b43c680bf08ae3f0436d800303d619fc1ec81f5003601045b58e5d177507c615891df0f7d05c60b0825a80eb1a5c581813080571a5c05286790f161e3432d80bc8007049436d802b063a025c3278075038a047408587150006115c0bd865b02e216cc210417b88ae047421d867d026207d46c74171817205c42fb848701e204c40768ad3035a0f6c1ee8337079a417c4984171a04e098a0b6c8ab116503ae3ee808797fa15b2001c02b063a021c04b81250c9e01d408e86e10dbe03ac2b880db032a2514327852b10ba254c44188871b42243c38a812f2d5a1554072860d0c1205c40018005094610742e586bf0d2205b4162884882e3111c47488f108ca378a072c52b0b86447425180e481d7036c295812f01da061c0bd96ad2bee24ac6d0911d121e1554072c44702da28e203ac1250c9e00ac18e8097010e1b6c09381e3021601d407681870a623684441898d110e325444b87c90b8e035c19b839f027a0c6c00c851480eb00ac18e8127010e1b6c03a4061a76211446d1853b0b524ec492c84e304e252b40bf820d00c101d626481e3021602e4960833700ea07fc0b880d702d6237a03ac0b925820cdc3cb853b24fe10f40e4832303e203ac06b807503ee0e7c07241f7868a0d24109813683e31cfc39e87f70dd6003a0f1c0f908fa3882093c74f024a193c015831d012e021c36d80db0a56049c085880f01f238840c5826f027210f419b8e9b2db204c434b85948273036c29580ed030e05ecb5695f7127239d46bb846303b5049e043802b063a049c34a80d7024a00ac18e8097010e1b9406d852b0c9e04bc36d888311ca0a2c44388c107760d9c09c82130cfe110cb56413981b614ac09781310446081490183e70eca25c47074127812e036c092864f04d1024e09780ed030e154a015c02b01b61f840438125025e1b6c00a81270272024c06681e3021604540e286e50dc61a5c0fb82bb05f61dec0f88517073e379c3e48615132e070463741f781b61f8400a8125019a04e40f1810b04ba1a5c08a874d05fa0a1c0fb839f0469097634b80a483ef1f840fb823582de4ad20fbc16b06362f120f8c6970ef61d343b982e305ba0e641ca81590f1a32fc02f41e38406193c3f080ef025a1a5c052814d0c0a08c46ae82fb133e25440bb81e304a208e43ea8067042209cc15c41e38fba00ec9ad849903c6135435f83230eea097c171839c82ef092c0b087dd0cb638bc9ad414d8d2e029409f815902c2196c0f1867700be138c0d2413f8d2e096c0ce82510472078c25f81f100ce140417e83688127021c01581270272005406d8125066e08dc32787e1025e1b6c0498aeb0f8626844cf89a7208621744668951136620e409f839f07420a841d287dd0fb2035c1288239025a084c033874f05720ab412f9022827f0fcc7538379029a09ac14a826d0dbe1f04153813f0c2a146c61e414d8a5e0de41bd826b052a09b442687c1115a255c43f82f70dde10540278c8a827304948dc80da824f005404381310fc205bca0540efa6aa1f6411c935a819b03b40c38fd6814f088c68240a58cba3a2a01fc65b08a219da015c125010e00fc052801519f6269c41c899f12a2268446180b902161f8436d802b066e34fc09884870fae1324096402b8fc205bc327810b025e1b6c0158b5701ae04b44f38d1516561d3c1568131098a408c9ad825f0fba049c75040a5807e042c3f08087024a1b6c05380d70056) (ReplayFast.packedGroup 6 0x1c0c0a68697014a01e209fc7a112f62bec4be8bb1004e1c0c00681a5040604fc10180270e0608c40d58a95124e3a4c69d86970426320414a82fb043203d412b848508ea167a0d5c31b078e4b641259246827f1e844bd8afb12fa2334013870303522a544938af506221a5c63f8213014a04fc32d813d015a48f41bd41a9804e1c0c18d83c725b20534128823900ce085450c83430fbe04dc22182ab0cf90696557804b034a058c221831b25b2395412882390476358c03380bf03950696590855081bb003406e8aa282e31e0409780b903923634901809d04522144457414992fa23944c18b3b12f604d44d988c90eb904b646885550546447206ed4091cd1009e006801b025a009c0b880db0916035c0a4836d01de14ac30580dc8293009c096848b02e2108c0a440df8472037a0b8c12d004e05c4389800d09161e7c4c3883912f62e944be8c2b17621be43eb8b9103160e7c32c801b078238f457580ef29fe2a3c4e08a7507a2059c14682a9165e108c3a581bf0576210c8e141718df21f5c5c8818b0cb21b4c36882a916a2019a0b3d62f2ad103360d589bc80ef2fdc4e4402782ce000c08e801b00ee04b409280cd133e2684669800d01b6009c2b8864f025e05bc4d9817082f73fbc873866882e3193c19c8de3063e3b3c2a240cd853e2bac0778336804f04940768187019a35a40be8027059e035a0b3d49f003503be9aa80ef04a22faa08fcaa31582047c54a416393162a52091c4a30109047e295934081fb107407e4117866e11ec07bcd3f026103ae54a82531056045c54240bb861215cc45a86530f82040c2bf409d882e4ac4209408789de13c464f406b82de1f9a00ec07902e100365a2800d01ae00740f1845700521be432c800b00c607d43698713048a063c08e843b02620bd4097830902f6088c11e8893112222546158afb12ca45044d89203066a1d7a014c11d00060494017801f89c204c200ec01d0df232f432c8e4102590076006831d168a035c0018125002a193c00e833706160f8c2f08aeb122626840ef885d0932208c24381b50b820a7200ec00d063a2d145ab812d0e0624fc26485150f1a02e407b81c901da061c70c8d68801b2d140438041003e115c0f1800d0df21964005843b03ea1e7c4be8983185620d46769134801b021c0f1801f168a010404b802f005200340d680bf1cba5a5c546941514c500365a28087012e010400f81e3005200bc22b87a112fa260c4c289871856391c59d883b10722e5c035830b074233b419680bf0ffe16cc8548ff90e2a2c24327911f0416007429c800c80d72a345448a6304ba1c540e38a35061a0c3c0f8402995762a3c18583a10f3e42dc4be80bf12de06b40b1401f968a021c0208457003e047c005824503ea00a43c792a5024100a69a886f90cb210ec22b800b03ea01043cf898316ae047c3f787f712f6317c723897d18561c4c25786a7012e1f0c0758c7d0c663a8418384f9086e0a345ca832f076a048c05f90370b660b5c0358e491af61474513401f810e2d1402080bb003e03842ae816703ea4aaa00fc0bb010e4d440178b5706da2d1402080970f86027475085f90bee1f5414680290f42260c59d801f154e02469a3822e803f1e844c2883b12f6317c4c18e4712fa23443038531038e3aec30c8641034a147400f89d114d641a451387211af5007e3d089851076181c320851d12f6317c8bd84610c323aec0e389831676193c00f80911372187a0d2c9d51576093c14c4029a6a201043cb81ad0b4a12041568b25060e00a416d401f8f3e261441d897b18be260c41a897d11a20bd43038afd038e32bc63386411b3a3e0428e887b003d027622b8b45010e027402040bb810e4d445ab8b450082025c3e881b30f4225f44c1897b130a2cec57d8c5f184a06943c380e10176074457e917b17a20b9a0d2cc5f005e115c04b90910ada16cc05f830900d6597ca25896f02c714c4554411f8cb21be4046889d01c23a84075c6590df21f741cf935b08b215b405f824c810f2d140d28703010e115c72084c90a2a1e2c075848728ae077c23f95c6810f021c0d28703168a058c22b8e410d2a132428a878b0f1a197407b87a112fa25ec4c28c2b174a2bec41d8277090e0abc49183db182e528207bc1ad0352286c4c885208183030407b811e82c7021c0d28703047e07ec3ee935b08b20276184809c810f2d14542816314ea3ffc0b181a50e0608fc0fd87dd08ae021c28a4163968a058c5a281fb05be39b45d48a84834b006c0968cbd16ae06941f18bbd053506965468a8f0e2e38f4614823f0c0a0692045c12f0006049438a808a8287050cab942e987be442213ec1d70c5a001c41282f512b6233c3ad827d0dd9003641287bf001a3e0a173cafd03ca0c2490142e58c8a1904476851d03810b8e1848040838f071c65742df847e39f409686f30fba00ec9ad42dd965202e216dd05f256e24c201dc209007609ce139815f0e7506960fd81a48387104420981bd03850b6657a8f2485af29641808d9c858f293c2558a88858b0c6c090824511390b0e8bd8de3154d0ae601d8f3b04b50abe1578ad485370a6c00d42b787fe005a157c6070c162aba156c48113562c942af9366854f1e5c2af8f631c0a202a152c2230261070e0e18846849b19f40fa8d4e83d724540eac60d0edd074e1f281d4835f)) (q (ReplayFast.packedGroup 6 0x14ac00486f90cb20c9c1b683c7063607b416281211252091400787a1041a25b436884b7095a25f404a80bf0932019c46881f702d20464069885f10f644ea02bc00d003a002437c86590f3e25ec57d805700ea094c54383dd0d3a5a0a03ac797078e020cab54057801a00740048035153a1e7c4bd8c5f15f6260c41a89c5012e2a5c8bd8afd0c3211840d78bdb124211ec5438a65078e0c6c17a8275125100263ce8075003a015c2b88097001214ac4be898312f626145d88b3b15f620ec2a884430122203c71080f90e060a5481e8695039902462958bb10aaa15445c0809115762a34094898911da3a4c188806904021112048c52b176215445c0898912de0c4418a8a8f11da03f46f14075803a015c3cb8571012e002429583c7063607fc710896d017e28640b281f7103a07d41098019012a04643c8813d0c9a1e844c2883b12f62bec4c188350a5625b4010897d131201d446888c90b8e172c4728609094600c4412876b10d6074c1158562810f05946d68e5480af015c00e8097001214ac3ce897d12f626145d88afb18be20ec2a8844301221d3c38182952a4a181c6bb901d010e076a048c985107626244be8bb1170225ec62f8afb13062cec0488abb154e2a3416181af1d2502464be8bb1170214ac4b7804d0d5d015e004801d012e0f1c18d8e2117861e8405f897d130628644688835167607d41098019027a015c03acabb234e29aa02bcc670121002600e8097001a2a6c3d0897d130625ec4c28e4716762bec612883b00ae25bc7fc92030a7201b44078703006e002454382952a8501b654d89c5153a0be44768b090416111430682e480af00341838311150e0f1c01b8a9d28962c24532834d042611dc50c805714a101ae3d089871072261441d897b18be25f44688c19138a2c8454b88c90c0e1ae48bd8afd038e319c32085c3020613bc2518305104a20a43b781d31a2a0a5c130888105d6215c1d18146809b193c0a4403782020072013c60b1ed6182c295811f1342267c4d286cf11a220ec00885550aa2170c88e89890c82107c3b882a2803b00dc006801d00d604bc18e80db01ae182c951852b061232dc4f489af133e18bc3d681dd11a2170c88e842b013e0664414886f020d007600e8659006e009c006832718e601ac18e80db02de04c430592a30a5626844cf89a51186234441d85c3165212648cf873b1a7e0132035c027003a00dc006806b154614ac3d0897d17620f5c2a8406b969200da02fc76f083a2092026c18f1342230c367899f0a56065c2aa80dd00d2057201bc01d0cb2009c379803700da01d406b831d066e0e840268697014a20ac33b807917f207d4108844b00be247c0ab88b300d62e9480c4075804e0074379803700da01d40ef86971056029403c82110cb219dc2258bf900be055c03586051ed62d0c07540759cba2bd4013874f001a2a544e08a870f4225ec5d28afb237e0d546208aff2406324c015c7a1130e20e430a8617113600aa036c69504a500de013801d0de601b400e80270de609cc9ad890300f201d401b8c0d050208149cd4037a6b60e6413d80370fb901d6379827326b601ac0ce827b042e292202cc4ff00b101b611c82090076164403c406b81be096c01bc25100cd00ae30a86170e7201b443788b1013a07241d5896c803b0074013800d024e036c015852b063a182c092812f02de1fa459e89a1133e269436788d112a2232441d8555223a07642e18989002a02642ff84a10946193c35b882504c21dba015c01d004e1c0c0b7806b1342267c45b88c3119a00dc19b817d00ea035c0ef83a11b5234a4195832d027a03d40fa80bf005501d600e8125063a003406d806b134200dc0be8337004e334c03a89a71072230c4cf816f0e0603dc3a78237042631fc00a864d0f1a23940b8826725dd00de013801d063a01ac4d088c3116e05bc00680db006e035c97482a5061203bc0494037804e0074092831d00d626846698075134a20ec18d803701720b5459481370c0a0692035c01d063a0054035411f8c1605cc310887d177e03762958bb10259007600e800d01ba0b6408f40dd803a1e844bd8ba501ba4a8c56040dd8f4225f44688bb1003a009c381800d236a2a8c29588c90aa225b4327896f017e26cc1838309150a0f1c96c8a19003205fc09e826f0b96131425181b8806f1c0c96c82510472019c10a82671431007600e8ac1004e1d3c1f487a112fa25ec4c38ba515f620e462080dd151a32a45d68ef706223be401b876515fe0724456809c81bb00740138ac107d21e844bd8ba518822a9c4be8c2b01ba29f418480ef2989037600e80271582003454d83e90f4225ec5d28c41154e080c38181a9035608c200ec64f01ba009c8da89e10f4225f45d88c2b027e2a140b3801d029a14b454a414d8ae21e844bd8afb0612480c4c18b3b12fa30ac4f0816301de29cc5c28aff1362352c1f387290ed6212c4368d9d0002041a077c0ef04061c0c0a68697014a08c40bb81a10fba491c12882390f1a017a0d0c39f0faa373c15c8fea82c718140d28a73170a352c0d084ff09b500763d0897b15f60c249018c5f13062cec4f08703155e012c095816301de06d481a8c9f08c2079448d81d10d2a0f6c03c81bf0f22196c0b081a7072e18dc3ea801c837f1e3475f8322836b18140d28a7304462e142bc9576834b) (q (ReplayFast.packedGroup 6 0x7404b800d000e036c295800900822ec461585510116373a000c011000e047401e88c111b624dc4b18007003a025c00680db11da2624004804107661a9c2958309003e04bc3e1800b00020014027857100461474222864b0816486a005c007003a025c00680db11da262400480410df206441d9839f0a560c2400f812f00c641fc48c88bd0e1607d4036800b098a1474137864b02fe103c481875f01be0252031c007003a025c00680db11da262437c86a7001201042958309003e1f0c0278797010609fc901841b0109013e09780ed030e35dc172851d1dd23be4513875a807b00740048041000e004437c8191012e003406d852b1762154422186590df219dc004801d012e003434e8063043a2cbc26c8b251e8a09ba008c01d0012010404b800d000e036c2958309003e0474097812500220cdc1d083dd227240fc064803d1182236c49b8c4b05d21044476876b0eca0bcc436817b0c0e041c694403d874214ac5d888cd11a2050c1bc826504da09ac2ed860910910046003801d0012010404b800d01b604741b6801080470004184868f06b221ac0e9876f0392041c11283508023049432783090a56049401191390192000c097885910ba1e0c008895511ba24e445e898911da373c8c9829103f20f9409186ba804714ac184801f025e0ecc00886550cae008c2b8806b10e6230446d8937131223b4027803d20fe243c48c88ab117a1c2c036851d093e192c2e5840b013e0d52036c68f0e12074c3b7888f06a6087c0fe406b8a562ec4468907f0aaa1f04182887f2275008e2958309003e04bc07681870046262470186b880470c2429580231182247449b81090a3a35da011cbb101ba41fc4f740118a560c2400f812f10ba220c3c196ad1c4624ac49c8bb912922624476907f0aaa00442b8809910fa1a3c24f913a802314ac2aa812f030e00440724007800e007471080f903160e7c38180350012010404b87e1001a09bc3d084c51d3625f44bd8091176230ac62f8b2100b2059c818830912de0cac1668aa714d645ec230802280b301ac54d403d904a0262003c009003a01043d0897d1762025c01e852b0aa22f0c064898510762624615809d172a260c7238007003a0024020809d0f4225f46158bb1012e00f4295855108862e54036800b03ea0cac1d9839f19da1be432c86a7178603244c2883b1312059c4bd8afb13062cec3f08a8f240607b402c8ecf109213ac08d800f039e048420d832280b3016400886450c8213cc0e0406d8f4225f45d8852b0aa22f0c0648985107626244bd8c5f15f6260c723806d000f001c472406d81262aea01ec00d153a002400e80410f4225f4615809d172a261c41c8985107630944bd8c5f15f6260c59d8e47012e480c0368a9b0df2196406090b706560ccc0fa882b007a075c0058651009e294406380b701a20f740f68a86818f071c06340d1952e02dc3cb855f07b6202c122810d08e6120c01b403d801a007404b800900821e844be89831c8e2cec4c2883b013a30ac4bd8afb240601b454d80c1065607d44158333216e196437c898710722b64298803d12ea02dc1ee8a8701a20c8c06fc71315ad030600e8009008200341d080c1150d0346345869d2af9031e30386190956427c0f040c1801a007404b800900821e844be89831c8e2cec4c2883b013a30ac5ca897b15f6480c0368a9b0df22a741cf83b507660b9430286070c1a2a5c42187970106192c0e481e914a101b6353896f1ff214e4036409d80120b8c00e409990d61dbc083828881270c244c48bb122c62e042958ff91192239441287c104f221ac43f81071a5244c404380dc809f07240608db10f8220943b580870a36192201bc183145a166a00fc0d1076a44e2003c6510ca6209400388cf11de4fda004c01d012e003400480db0a56007c19b817d07ba00dc01a811d009e04c4595822305ea23044628bb1106a154411e808b88860b82027c037003e1a7412940378012007404b801f066e05f400680db0a56000c092864f16ce06546d096ad10b204c449b890f088625544c48555006e047438a808b1e7a1adc02780c7094609b40dc40378e060a5200fc01d006e1e5c1e3831b003e1be40418c7c803f002400e80370122047400181250c9e1c5400f801d012e0c6c1e3800d0012036c295821308ee286405f96d30aaa31847bf890e8123203c21e40878c12075203ac31b026e0b4a01bc00901da007404b800d01b614ac09781871b2202e401b833702fa0f7403a8035023a57dc23d81170262227c46088c71f16194c5d888d110760e8c00888a5223901d600e8097001203b401b8337001a036c29581871b2202e40928b6702a900de004801d012e003406d852b01da061c6c880b9078e0c6c01b8477023a04c417a80750df219640908929048a07d43688223093208f495e889280eb002400e8097001a036c29580ed030e364405c83c7063611dc0988037023a000c270812480af299475982f91c6d002600e8097001200d437c865900ae14ac048879700ea1e744be898312f623447238afb1786317405f8443010e19bc005899b0932084c63e91c1060e368c20d84370b86172c47286050132083c03d82a70e2641b432981b88123007404b80570a56002437c80910f3a25f44bd88d115f63174221866f0016126410992ed2a49024600e809700ae) (ReplayFast.packedGroup 6 0x1e7c4bd8ba519521c4c4be8be30f8a1b6c57a90070d2a03245f38e970cb2003a064c01318e611ec3cf897d17c61f144c28c2512f62e944c18b3b28ce3914546928525321c92013c06d00c63edc01340bb80ee2712055c013036227c40d6404f8026080c033804f0276589412d84730906524a047c0130366139c15940418026115c0d6803f1bf60c0a01fc259225100b619380138026045404b8041007e0244097816b023a0c2404780db192a0a2c4c98995133254f462786510ca6230c723883901921efc41288890156194c06681fd03ce02ec01640cda3aa4a4c05dc71f03a502ae37386e9039d023e08a8041007e0c24009811d0122025c04780ed0a6202ac4c988b71186217496981f50c9a34041849203025e024422b867b0cfa1a7436d8131005a175438f876a815700fc08a8091192a0102047c115008200fc1848013023a02440b5812f012e02ac1b680ef038a04940808ae90c9e1c544c9885d1d5e334c047853905e63b3c8a4810f114102ae01f8013012202ac0a7403f822a010404b803f019a026403687a10a560c244be897b15f6317c90180cf00a218640d180bb0ed5033e08a80cd002601ac04b803f00da14ac02087a101d60c2488f897d116a239406783a101de00ea067c6530f42260c723830901322f2c19990b70192209413e88cf057d00fe08a8041012e004c066809900d61e8418480cf00a200fc29881110cb2041421d803c819f004c066806b022a01043d0898316760c2404b897d116a254404c80cf07420ecc1da803b01de03f404a80eb1d9e14e418287bf05620392067c11500820c2406790b6819b033408a40ef8026021408440eb93062cec08a8041002603f407780eb0d0a3e5a08ac01300360454048816b023a1c7411a41158026006c08a8ce50026045e0798068822b004c64b8bab14fd002e554800b14b1041e3898ed0820b088c4be897b00de239457d871f020a0d5a081c5a504c501a65d5806a802701a4048816b002600d4001812500820c2404b864f020603b42988b328207004c04b804100d200d41848003024a193c048816b051627f406d80cf817e06b2034c013008200d403487a119ca00fe04b8051012a14c401f40698026010401a809700d2033c04a80f70106193c3d08f97130a14ac612806d035a035c05f8d7e81af1a542d281ad08ae06cc0c484970a46041a034c0130f2e010401a809701ae033c04a803d0612193c11187a31f2e260c4bd852b16762bec03680692aed035e0098041006a025c06780950c9e066c4c0806c819f004c066cce5008101a61ab845b01ea2f7201fc64f1f2d00ae1b387c4802700ac009809101ae01a418e4013819a004c015803f020603cc067402b802600ac048810b863a01140018015011705bc5b4402b819a004c01f81030e9e1e844bd8ba5011608dc015408b99360142015c7a112f62e94942808b01322bec2b880f30fd20c241a9802b19fd040e3d08985107625ec5d2897d17c62ec43a78ccb18da09043e483a90542382494c92850ec61d944bc885f09a24acc2a8855b0392582a01fc10314ed004e009809101ae0c7401f80698f6e04c201fc31d012201a419b80ab01da00fc0928003188635a201fc04b007d01a604890a307c6267c62080688027004c066d59100c5004e3cf897b174a02c40098cfb0129004e4bd8ba51832324c066940512fa2f8c009897b174a260c59d864f0e4e401c3448c97283a3bec1de82cb10a9029612a8066807f1a5c37880a5007e0c8a052c6970de231f405280e082131e5c6688597164a28b404040699dee024418590a315d60f8c79c88c111b613fc875950700d220b2000c001052501860008060820f0004138404580020112081c00103190406000818081fb00045e940f9800207ca07bc001093503ce000813281df0004ad440eb8002546a072c0011ab50206000808081bf00046e240d180025832067c00102f1031e00090de818300040db40b7800251ea05ac00102b5027e00094da813b00040a240998002277204ac001157d024e000811481230004085408b80022a0a042c00101e5020e0008a5c80db0004550406b80022b12031c001159901460008aac809f0004301403d800229c201dc0011525008e57e8caf1f02319a00fc2590dea00ea00ec3150626216a008c6e71995003e36983af0ee60b4417f400d82b23c14139400b81fe3c62004c5370a7220944108305010e1722003c203046208cc12d815f001d00162958f08800300740048041012e003400380010e9e00d471080f9024a062c184826f1d36024432781388003001c08e801d012e003406d852b025e002402083090022000419b83a107ba44e4002903f1182236c49b8d3b18960ba420888ed0ed61d94179886d02f6181c1d540018022196437c801d0012010404b800d000e036c2958309003e0474097836d03da000489c80cf019202e400288c111b6247449b8963131223b40058051051a0bcc1ac841103760f6c1f281d30ed621f4473886d028e008c2b887970abe041c9c2880710164afc0078223021a02d4098815109d9008e028809711da1a9c295812f01da061c6bb88a31fca11840fc84a71b9e05b42e2400b800e007404b800d01b623b44c486a7001201042958309003e04bc3e1804f0ae202643479203098a1dac9ad886d00c6041c11492be800b)))) (q (q (ReplayFast.packedGroup 6 0x3e29d80d3003e0034071924701ee001c13d80a4800b003c00280c0801f00140298051023e00f401d800f00d6026408c898312f601bc41a8c5f0e421c7c6cc8055008601b441e82bd0ec9014e002811f0076003c019879f00a61e5c016c0d3013a31f401c802c80a725ec5d28005013d00ee007800500d6025c03180f3175500b6075899a8043096412a80af0166019a002c00f0232008402a802d000a017c3d08ccb12fa26145d88be311a200ec41d80bb0f921b9c36e86e900ae017408c896d02ea014c359890110c62e34068405d952e23d4164405794ca0174533402d8042003c04b801b0f4225ec5d291e48043003c04281190066015402f802d0146006c084859700ae1c4c5e187a1199600844be897b130a01a438c8be310761b7447692892532262453589d707ca41a2051cb49005b003c04b801b00aa15c43cf897d12f6261c5d88ba515f620e42ec80a31dee185401640a3801e2c9c54e405f8066034c6718120805b04641f487e7005a0b02012c11b015d003e0078097004a017c02885310066034c051803d006a025404c864f04461e944c1897b00de2cec62f87290e56015434686b90ed6031c03ac4610061017e012803301a6028c01e800f006a025404b812700da14ac3d0897d130626145d888c9167620ec675898900b30264063864f173a088c6a583150d1a1ca402f4025801e00d404b87e10e9e046401287a112fa2ec402a80bb0e320162009c0750025006600c80128197032c0094129852a004a093c2070025048e0fb801280c30184009409b98e6004a016c02d0135048623b8012823f11ec009411b84ce004a08acad10025043eb128012821b0c640094105868e004a081c9f1002504063d3801281ef318400940efaad6004a075c9d3002502be057801281d3052c00940e7ab5e004a071d24d00250386927801281bf451c00940d99816004a06ac0e90025034e18d801281a300b406940cf878a004a059c215002501fe1068012804f084c00940258026003c04b80330636081c01a80a30e9e0464665879f17ce260c4c282a1167620ec01289c514ca3acc54d83bb08021a3c9e48d4b0e5207aa007c07f001e0154013400f802600cc18d80a300fe1e944bd8ba513062cec059809300c603cc05b87e70cb21c4c00740c98026080c049831b0cb200348e2800f06ee08c4366819c817b004c18d86590072274c26e40b380261bc462983c502b2038c0b28efc811f004c04780791c9902ae3788659001d028e009835d04260ad4064407f806601543a7811900fe028c4f080b31545028e0198b4900ff004c049847b0636028c3788659011e003403f800f00f20364505873a8147004c049869508f60c6c051878b0cb619741558161039602f4a5890772c6a4934a5e81cd044d028e009869517f241ac926806702b2038c0b294b0813f018c0798bd4804b14ac012408f8026003414189030cc2493437a828e810f0eb44c9402598ba0094059403f811e00fa040cb4f0025003e34a800e80ff1a5475f400b80162b1a034c6e70dc62aea01bc7a312fa25ec01b88e480772ec405d8719153900de57d8c5f0afd00ce0438069012e00dc0198099007601ac04187a512fa26144c38bb1107620e407b807f00da14ac4c48c3111da192c19283f680ff00cc01b8069010e020c3d2897b18be2bec04b80df0956040c02840338026021c034809701461e844be8bb117c61f14a8886db0cb200cc10980aa8067021c0348097006e1e844be8be32a2219643e286db12f62bec4c18b3b010a027c03f879700661c4c5168e2707b6020205acbf5002501fe3d0897d17c6034403f8d9c81471e7c4be801300d2025c01b808717c623443e287c90db60a843c982b30f4225ec4c28afb18be309441d82c728ce43dc02386e711da1a3c05185310c0e45ec63381930b86109432988a48147232c900404786022aa47098a58806f00dc009847b016900de0438085019e01a404b80550f3e25f44bd898517622f8c4688afb18be20ec3e286db23821f240089511006e02eca92807f18ce028c023908b0ca2163a01bc0130cb21e5c2d68033145a0914061810d041a395401b84730cf10156009845701ce16cc81b856f01c21e5402a8164819f004c034809706ba1e7c4be8bb117c6084c1a382b50f8a1b6c055c67d0886225c06740878156021c05a40ab810e01a406a8697010600d404a803b012e0c4406380ab00a214c468b40d58026021c0348035012a193c04b835d04261a5c1a382b504ce4bbc33d806d060e110c48b40c7a24201b204fca4b1a3e298a043c069006a027c0438069012e1e7c4c28c2528ce39143cf897d17c62a3454487c50802193c0c94087813e01a43cf8985184a25f45f18bb1006a1d3c04b869501561f14a3386db018e035444b879f12fa2f8c3e2898316762a3453192991b3a100437293c90d1e021a06ac013012e0a542218d1f019f33ac54340c9a77a004a04fc01308f601a401a874f012e1e7c4be898312f62f8c4688b3b15f6317c04f95250f921f14298860715fa3a5c4b785c3069a1aaca0e409f802601a404b879f12fa2f8c08c8061112e027a063c0b314a1027e4e080b3150d01a60648063013e01a400980c900c602d463980c71cd10326a3480c915ea2eac7228a8e819b004c378865904d2368c3c88079041a0352064d4690126) (ReplayFast.packedGroup 6 0x3ba00ad52f0015003e00580110c9e173c18a83130a561f144ca89550a82265c41d898d1156264c66988d703b2128c41288f312161194395822b0d210026000800b00221f144ca89550a8226344558b990c9e0cdc0be8185074e0f741b7837902820994136826b00110016000800b0216002c0008005063a02c4001801512e50016000831d000a005c00180150002002c003c08b06390016007869508ae0014003400f80020c7419b801b013604c40078713170e2baa007c001066e006c007804b0199005e0008044801f000400b816f003a003c022401d8002002c18e8003002a2da200bc001066e006c022801700020cdc000800b2a7e04c200dc00100160c7400180151ebd005e000831d020a000400580b921a60cda008c001025d002e0008090800f07ec010400581aa040c62981008003001c04b800500660db4005809901060044036800100d61e8c02b897d130626144c389511c8e2cec6128839002e025407e864f1612017c105822b12e2039435f95f30561005e005800100d6001404180110f4625ec62f8afb13062cec4be8007012e01b42958099002e0144891861901fe4dec4df803708c226cc1898445104a233c34540178016044432c80010022001c00280330f2e00b400680df01ce09240754001801600440368007012e001401980d3002e314c00080cf009d005e002800b010600440368007006a1e8c4c38839130a30944c18b3b12fa2ec404a8097018e0c4c02f8ceb08860164094803c8023002c008801b00a100460058011002e03f404c87a300de00bc01e401b8066001c06991330033040c0d64017801600cc008805d002e038c00c803f00a10066019801100ba005c07184590016001c01e8223000a012404a864f0106025c29880ff1cb6116c34a8d388023001400580830066001c04b80d30cb244cc41980508017001401980070022002c04b80d30f4625f44c18985130e2ec45f18b3b184a20e4a338ce3024602fcb69805b01b2294454d8b25173a2d5402f84eb0eca00aa008c00b0066001c04b800501a6196401a87a112fa25ec4c2898717622bec612883919c6048c05f96d3120603641ed8b2509d6003405d805b14a22a745738b5500be00448ea822b128d00363cb899b01dd002e003800d000a00643d0897b18be006c0058096803300cc02e8ce3002f00cc0038005026e019404b80d3024603a406a807f002e006415b80ac802f025c0698395072e0a1c056807b002d006e0028033000e034c899810319c6048a006c007006a00cc06986592266025c002879d12f6317c005c047000e025c3ce897d11a225ec62f8985107600140088b5525123094a33870f1102002c33489871072017c0e488ed09d1002e002803306da008c5294007800e00ec00280070106002c03687a3130e20e44c28c2512f62bec5d28983167625f45d88063013200cc06980f3250a33ec649805f0fce2eb43b5876f012a1c4c32c8111013601c4046803d0446086c57f82430152271c3bf8315006203d40f780510aae106c4cd87ae8017001c0318117000e018c019805d001619640888e408017025490280b6800f1e7c4bd8ba5000e002caae800b000e20ba005c0070036001c3cf897b18be001401980d3001a012c63e801d164e002a00ec0d300f203ac1418039045a00740718bc4801b0034003879f12f62e9430585d8801b001c3cf89871072261441d897b174a25f45f1803304061764302801f0082214c00640418cb2082437d825f0b2206742548160803f001452c89d5003d007632c86fb051d003607180d301b20e540ac95aa800f1e7c4c38839130a30944be8bb1000a00742a7800700ee00340208a5f15822abc590805f009901063cf897b174a01043cf897d176201dc4bd8afb174a014c55383e924e603fc3f3848d0269014e3cf897b174a014c4be8be32532260c59d864f200e241c1f68068801b007400280070f3e25f45f18bb10066034c025800d011d001e00e879f130e20e44c28c2513062cec4be895117c60014003806713c2297c560864f25322e744d9805f00d21ca45d18ecf09ea117c52386b480d31d941b38cca80bf001401980d3037a0f9c321805f0825019e3cf89871072261441d8c2512f62e944be8be3000a519c00f804080bf0e7c027c0bf024501060028cfb14ad001e4be8be31762001401980d3013600e4075899b000e00363e4839f0226048a003c6f10cb2471404d800d0192001c118819d09b2038a00ec79f12f62e94027805f0082013c3cf897b18be2bec4c18b3b000a00cc02e806900ce278452f8a7315824f2411180a72aee022400e40699f4e08ba033c79f12f62e940338005130a3094a338987107220ec4be8be3003d019e0028a571ad2294a020c04f0f3e25ec5d280050066017c02e80410092035a032c0650166038202fcaa307d252da02ec0270d2e032c0a98c5301aa02ba027c0330136013c02e809b15462a5c04981070155013e32c86f101361e7c4c38839130a30944bd8afb174a260c59d8c19000a00cc069836d28ce02c45518a5114ca4a1409b957d07d2039c64991bf033e1f9caca92770486266c30280a9062a1c4c07a80fb00e21ce43b5876f110200c43478147083613141428081009d0086010856c80bb012c05e40578a561f3a029c3eb202900ee07980f8803f07242ba92850189)) (q (ReplayFast.packedGroup 4 0x3b400b87c5132626544618cd31c8e37fc6bd86c909e600643b585d50b9e01d4346401987ce01ca00bc0030002002c32c814f007203ac00a800d06da04c40008011000a002c37386e901da002406d80970cb2061c07880a10d6619a4420887b00863664449807d01ba063c1224015800200140988223063a05bc38e822112ed004e00580010cb2002406d869d016a045436d84430026025c04387c4802700140058001063a05bc2c440098002000c0048028801f002c0018001000a04940e284e08013000c00580010012053c05e803901d6015422b80b9021e043407682470095002632c869d08ae0452002c00300020472001c0010016001401a8003024a025c3a7800901da061c2988df9123a24dc007805501b61f1446b8d770256264c25186cf03b635e2007c001030e0b72004c00b000200440028097006a0494001874f002a036c3e2852b132626544cb89990d9e255441d88390a82002400b8131001e02e400981c918620e7c071864b083213141788298801f00040028097006a049400180150012036c3cb85710e9e003c34a85ad0c0a030c32e807f17f2009200bc0010016001404b8035024a000c00a80090f8a264c36780db004e33ac02d8443017e04a438280ae802b00040028797012e00d4001853b00c202e400a83370032) (q (ReplayFast.packedGroup 2 0x2c00280110012036c00681c5024a003c3278131023e02e400380970a56173c3e283150626264c4ca89990d9e255441c85411e7a128c24f88250372074c2ac91d50a9a070a003c003000a002c00081250e2a0714003400d80060004002800b0022002406d8659002604c40a78039044603ac00a8097001a) (ReplayFast.packedGroup 0 0x30002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465810 : (runProg 6 (evenMask 217) (s2465810,get4 s2465810 0) p2465810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h50 h51 h52 h58 h59 h61 h64 h91 h100 h114 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465810 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z871 u50 50),Z3960,(R Z871 u50 50),(R Z871 u50 50)⟩,(R (R Z1581 u91 91) u96 96),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,(R u100 Z1838 100),(R u51 Z2606 51)⟩,⟨⟨(R u27 Z486 27),Z3670,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1213 u96 96),(R u71 Z1988 71),Z2788⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z905 51),Z3982,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨(R u1 Z382 1),Z3521,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,Z2691⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3721,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1260 121),(R u100 Z2043 100),(R u51 Z2813 51)⟩,⟨⟨(R u7 Z704 7),Z3883,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1482 32),Z2221,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨(R (R Z976 u28 28) u52 52),Z4010,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1687,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z424,Z3574,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1903 u69 69),Z2727⟩,⟨⟨Z590,Z3764,Z590,Z590⟩,Z1312,(R u121 Z2100 121),Z2846⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3911,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1506,Z2294,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3413,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1008,Z4032,Z1008,Z1008⟩,(R u51 Z1760 51),(R u121 Z2532 121)⟩,⟨⟨Z457,Z3618,Z457,Z457⟩,(R u71 Z1155 71),(R u70 Z1947 70),Z2757⟩,⟨⟨Z625,Z3826,Z625,Z625⟩,Z1417,Z2152,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z814,Z3937,Z814,Z814⟩,(R u32 Z1537 32),Z2320,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3970,Z876,Z876⟩,(R u32 Z1589 32),(R u48 Z2384 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4080,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1842 100),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z501,Z3691,Z501,Z501⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1997 71),Z2793⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,Z2202,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3988,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u1 Z1656 1),Z2420⟩,⟨⟨Z391,Z3530,Z391,Z391⟩,⟨(R u70 Z1091 70),Z4128,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1879,Z2701⟩,⟨⟨Z562,Z3735,Z562,Z562⟩,Z1275,(R u57 Z2067 57),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z720 71),Z3896,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2253,Z3084⟩⟩,⟨⟨⟨Z188,Z3375,Z188,Z188⟩,⟨Z986,Z4014,Z986,Z986⟩,(R u100 Z1721 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z431,Z3579,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4165,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2738⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u121 Z2107 121),(R Z2855 u115 115)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3919,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1516,(R (R Z2300 u46 46) u61 61),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3422,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,Z4039,Z1017,Z1017⟩,(R u100 Z1774 100),(R u114 Z2573 114)⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,Z1164,Z1952,Z2768⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,(R (R Z1424 u91 91) u96 96),(R Z2166 u122 122),Z2893⟩,⟨⟨(R u65 Z828 65),Z3942,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2327 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3295,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z884 114),Z3974,(R u114 Z884 114),(R u114 Z884 114)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2388 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3508,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1848 100),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z521 u91 91),Z3708,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2003 71),Z2803⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2211,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z948 u91 91) u115 115),Z3996,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u65 Z403 65),Z3550,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1884,Z2712⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,(R Z1294 u58 58),(R u57 Z2076 57),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R u100 Z2263 100),Z3095⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4021,Z992,Z992⟩,(R u114 Z1727 114),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z440,Z3596,Z440,Z440⟩,(R u71 Z1139 71),(R u6 Z1924 6),(R Z2747 u125 125)⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,(R (R u27 Z1343 27) u28 28),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2862⟩,⟨⟨Z792,Z3929,Z792,Z792⟩,(R Z1528 u96 96),Z2304,Z3198⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3432,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1827 100),(R u114 Z2580 114)⟩,⟨⟨Z472,Z3642,Z472,Z472⟩,(R u32 Z1174 32),(R u7 Z1967 7),(R u114 Z2780 114)⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2170,Z2906⟩,⟨⟨(R u65 Z837 65),Z3946,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1546 27),Z2362,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3315 u96 96) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3978,Z898,Z898⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2393⟩,⟨⟨(R u1 Z373 1),Z3514,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z527,Z3715,Z527,Z527⟩,(R u57 Z1235 57),(R u48 Z2013 48),Z2809⟩,⟨⟨(R u7 Z697 7),Z3879,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2217,(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4006,Z952,Z952⟩,(R u65 Z1681 65),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3568,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,Z1892,Z2723⟩,⟨⟨Z578,Z3760,Z578,Z578⟩,Z1303,(R u57 Z2083 57),Z2835⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,(R u32 Z1496 32),(R Z2272 u112 112),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z4028,Z1001,Z1001⟩,(R u114 Z1736 114),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z450,Z3614,Z450,Z450⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2142 u46 46) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3933,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),Z2311,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3439,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4053,Z1037,Z1037⟩,(R u100 Z1834 100),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z478,Z3661,Z478,Z478⟩,Z1193,(R u7 Z1974 7),(R u114 Z2784 114)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),Z2188,Z2910⟩,⟨⟨Z850,Z3952,Z850,Z850⟩,(R u27 Z1552 27),Z2374,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3258 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3961,Z872,Z872⟩,(R (R Z1582 u91 91) u96 96),(R Z2381 u112 112)⟩,⟨⟨Z315,Z3458,Z315,Z315⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,(R u100 Z1839 100),(R u51 Z2607 51)⟩,⟨⟨(R u27 Z490 27),Z3677,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1214 u96 96),(R u71 Z1991 71),(R u114 Z2790 114)⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3983,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1079,Z4122,Z1079,Z1079⟩,Z1869,(R u100 Z2692 100)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3722,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1261 121),(R u100 Z2049 100),Z2814⟩,⟨⟨(R u7 Z706 7),Z3884,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1483 32),Z2222,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3359,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z977 u28 28) u52 52),Z4011,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1693,(R u48 (R (R Z2457 u44 44) u46 46) 48)⟩,⟨⟨Z425,Z3575,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4162,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1904 u69 69),Z2729⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,(R Z1317 u122 122),(R u121 Z2102 121),Z2847⟩,⟨⟨(R u32 Z751 32),Z3912,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,(R (R Z2297 u46 46) u61 61),Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3415,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1011,Z4034,Z1011,Z1011⟩,(R u51 Z1763 51),(R u114 Z2568 114)⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2761⟩,⟨⟨(R Z627 u69 69),Z3827,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,Z2156,Z2887⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),(R Z2323 u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3263 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z878 114),Z3971,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u32 Z1590 32),(R u48 Z2385 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4081,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1845 100),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z504,Z3694,Z504,Z504⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2794⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2204,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3325,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3993,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u1 Z1659 1),Z2421⟩,⟨⟨(R u65 Z396 65),Z3534,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1880,Z2703⟩,⟨⟨Z563,Z3737,Z563,Z563⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2070 57),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R u100 Z2257 100),Z3085⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z988,Z4015,Z988,Z988⟩,(R u114 (R u100 Z1722 100) 114),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z433,Z3589,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),Z2739⟩,⟨⟨(R Z604 u5 5),Z3791,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1321 u122 122),(R u121 Z2109 121),(R Z2857 u115 115)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3920,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1517,(R (R Z2301 u46 46) u61 61),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3424,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,(R u100 Z1777 100),(R u114 Z2574 114)⟩,⟨⟨Z468,Z3633,Z468,Z468⟩,(R u32 Z1165 32),Z1958,(R Z2776 u50 50)⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1426 u91 91) u96 96),(R Z2167 u122 122),Z2899⟩,⟨⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1543 32),(R Z2328 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3301,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z886 114),Z3975,(R u114 Z886 114),(R u114 Z886 114)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2389 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3509,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1849 100),(R u114 Z2684 114)⟩,⟨⟨(R Z524 u91 91),Z3710,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2214,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z949 u91 91) u115 115),Z3997,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u65 Z1675 65),Z2427⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,Z2713⟩,⟨⟨Z575,Z3757,Z575,Z575⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2078 57),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),(R u100 Z2264 100),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4022,Z998,Z998⟩,(R u100 Z1730 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z442,Z3598,Z442,Z442⟩,(R u71 Z1142 71),(R Z1926 u46 46),(R Z2748 u125 125)⟩,⟨⟨Z610,Z3805,Z610,Z610⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2139 u44 44) u46 46),Z2863⟩,⟨⟨(R u1 Z795 1),Z3930,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),Z2306,Z3199⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3433,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4047,Z1032,Z1032⟩,(R u100 Z1828 100),(R u114 Z2583 114)⟩,⟨⟨Z473,Z3644,Z473,Z473⟩,(R u32 Z1178 32),(R u7 Z1968 7),Z2781⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,Z2181,Z2907⟩,⟨⟨Z840,Z3947,Z840,Z840⟩,(R u27 Z1547 27),Z2363,Z3244⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3316 u96 96) u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z3979,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1640,Z2394⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4118,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1854,(R u114 Z2688 114)⟩,⟨⟨Z528,Z3716,Z528,Z528⟩,(R u121 Z1249 121),(R u48 Z2019 48),Z2810⟩,⟨⟨(R u7 Z700 7),Z3880,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),Z2218,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z972 u28 28),Z4007,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u65 Z1682 65),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3569,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,Z1895,(R Z2724 u61 61)⟩,⟨⟨Z579,Z3761,Z579,Z579⟩,Z1306,(R u121 Z2093 121),Z2836⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,(R u32 Z1497 32),Z2276,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,Z1746,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z451,Z3615,Z451,Z451⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2753⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2313,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,(R u100 Z1835 100),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u27 Z480 27),Z3663,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1196,(R u7 Z1976 7),(R u114 Z2785 114)⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),(R (R Z2191 u44 44) u59 59),Z2911⟩,⟨⟨Z856,Z3957,Z856,Z856⟩,(R u27 Z1553 27),(R Z2376 u112 112),Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3259 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3962,Z873,Z873⟩,(R (R Z1583 u91 91) u96 96),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3483,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1840 100),(R u51 Z2610 51)⟩,⟨⟨(R u27 Z493 27),Z3689,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1215 u96 96),(R u71 Z1993 71),(R u114 Z2791 114)⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,Z2197,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z909 27),Z3984,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1653 1),Z2408⟩,⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),(R u100 Z2693 100)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3724,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1263 u91 91),(R Z2061 u112 112),Z2815⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),(R u100 Z2251 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3372,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z979,Z4012,Z979,Z979⟩,Z1698,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z427,Z3577,Z427,Z427⟩,⟨(R u7 Z1122 7),Z4163,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2730⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,(R Z1318 u122 122),(R u121 Z2104 121),(R Z2853 u115 115)⟩,⟨⟨(R u48 Z752 48),Z3917,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1513,(R Z2298 u46 46),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3417,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z4037,Z1013,Z1013⟩,(R Z1768 u36 36),(R u114 Z2570 114)⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,Z1158,(R u70 Z1950 70),Z2762⟩,⟨⟨(R Z628 u69 69),Z3828,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1422 u91 91) u96 96),Z2161,Z2890⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2325 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z880 114),Z3972,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u32 Z1595 32),(R u48 Z2386 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R u100 Z1846 100),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R u114 Z2796 114)⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,Z1465,Z2207,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3994,Z925,Z925⟩,Z1661,Z2422⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,Z2704⟩,⟨⟨Z567,Z3739,Z567,Z567⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2072 57),Z2820⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R u100 Z2258 100),Z3087⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z4016,Z989,Z989⟩,Z1724,Z2488⟩,⟨⟨Z434,Z3591,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4167,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2742⟩,⟨⟨(R Z606 u5 5),Z3792,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u27 Z1336 27),Z2112,(R Z2858 u115 115)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3921,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1525,(R Z2302 u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z4044,Z1022,Z1022⟩,Z1783,(R u114 Z2577 114)⟩,⟨⟨Z469,Z3635,Z469,Z469⟩,(R u32 Z1168 32),(R u7 Z1962 7),(R Z2778 u50 50)⟩,⟨⟨(R u6 Z638 6),Z3833,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R Z2168 u122 122),Z2902⟩,⟨⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1544 32),Z2360,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3313 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z889 114),Z3976,(R u114 Z889 114),(R u114 Z889 114)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨Z368,Z3510,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1850 100),(R u114 (R u100 Z2685 100) 114)⟩,⟨⟨(R Z525 u91 91),Z3712,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),Z2005,(R u51 Z2807 51)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2215,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z950 u91 91) u115 115),Z3998,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1676 65),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3564,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,(R Z2721 u61 61)⟩,⟨⟨Z576,Z3758,Z576,Z576⟩,Z1297,(R u57 Z2080 57),Z2830⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),Z2265,Z3097⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4023,Z999,Z999⟩,(R u114 (R u100 Z1731 100) 114),(R u57 Z2505 57)⟩,⟨⟨Z443,Z3602,Z443,Z443⟩,(R u71 Z1144 71),(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2869⟩,⟨⟨(R u1 Z798 1),Z3931,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),Z2307,Z3200⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3434,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,(R u100 Z1829 100),(R u114 Z2586 114)⟩,⟨⟨Z474,Z3645,Z474,Z474⟩,(R u32 Z1181 32),(R u7 Z1971 7),Z2782⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,Z2183,Z2908⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,Z1549,Z2365,Z3245⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨(R u51 Z902 51),Z3980,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1857,(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,(R u121 Z1251 121),(R u48 Z2025 48),(R u51 Z2811 51)⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),Z2219,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z4008,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u65 Z1684 65),(R Z2433 u112 112)⟩,⟨⟨Z417,Z3570,Z417,Z417⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,Z1307,(R u121 Z2096 121),Z2840⟩,⟨⟨(R u32 Z745 32),Z3907,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,Z2287,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3410,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,Z1757,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z453,Z3616,Z453,Z453⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2755⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,Z1415,Z2148,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z808 1),Z3935,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2315,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,(R u100 Z1836 100),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z481,Z3665,Z481,Z481⟩,Z1202,(R u7 Z1977 7),(R u114 Z2786 114)⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R Z868 u50 50),Z3958,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1575,(R Z2377 u112 112),Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3260 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z875 114),Z3969,(R u114 Z875 114),(R u114 Z875 114)⟩,(R (R Z1585 u91 91) u96 96),(R u48 Z2383 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3486,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1841 100),(R u51 Z2613 51)⟩,⟨⟨Z496,Z3690,Z496,Z496⟩,Z1216,(R u71 Z1994 71),(R u114 Z2792 114)⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2198,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3322,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z911 51),Z3987,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨(R u1 Z386 1),Z3525,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4127,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),Z2700⟩,⟨⟨Z556,Z3733,Z556,Z556⟩,Z1269,Z2064,(R u51 Z2817 51)⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2252,Z3083⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3373,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z985,Z4013,Z985,Z985⟩,(R (R Z1716 u36 36) u50 50),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z428,Z3578,Z428,Z428⟩,⟨(R u7 Z1124 7),Z4164,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1909 6),Z2736⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u121 Z2106 121),(R Z2854 u115 115)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3918,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1514,(R (R Z2299 u46 46) u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3420,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1015,Z4038,Z1015,Z1015⟩,(R u100 Z1773 100),(R u114 Z2571 114)⟩,⟨⟨Z463,Z3623,Z463,Z463⟩,Z1163,(R u70 Z1951 70),Z2767⟩,⟨⟨(R Z631 u69 69),Z3829,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R Z2164 u122 122),Z2892⟩,⟨⟨(R u65 Z826 65),Z3941,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2326 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3973,Z882,Z882⟩,(R u32 Z1601 32),(R u48 Z2387 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1847 100),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z513,Z3707,Z513,Z513⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R u114 Z2797 114)⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1466,Z2209,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨(R Z947 u115 115),Z3995,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,Z2706⟩,⟨⟨Z569,Z3754,Z569,Z569⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2074 57),Z2821⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2259,Z3088⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,Z4018,Z991,Z991⟩,(R u114 Z1725 114),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z437,Z3593,Z437,Z437⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2745⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,(R u27 Z1339 27),Z2117,Z2859⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3922,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1526,Z2303,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1798 u115 115),(R u114 Z2579 114)⟩,⟨⟨Z471,Z3641,Z471,Z471⟩,(R u32 Z1172 32),(R u7 Z1965 7),(R Z2779 u50 50)⟩,⟨⟨(R u6 Z641 6),Z3835,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1429,(R Z2169 u122 122),Z2905⟩,⟨⟨(R u65 Z835 65),Z3945,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1545 27),Z2361,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3314 u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3977,Z892,Z892⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2392 48)⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4113,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1851 100),(R u114 Z2686 114)⟩,⟨⟨(R Z526 u91 91),Z3713,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1234 57),Z2011,Z2808⟩,⟨⟨(R u7 Z695 7),Z3878,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),Z2216,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4005,Z951,Z951⟩,(R u65 Z1679 65),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z409 65),Z3566,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1890,(R Z2722 u61 61)⟩,⟨⟨Z577,Z3759,Z577,Z577⟩,Z1301,(R u57 Z2081 57),Z2834⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),(R u100 Z2269 100),Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,(R u114 (R u100 Z1733 100) 114),(R u57 Z2506 57)⟩,⟨⟨Z448,Z3613,Z448,Z448⟩,(R u71 Z1146 71),(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2141 u44 44) u58 58),Z2875⟩,⟨⟨(R u1 Z802 1),Z3932,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),Z2309,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3437,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4052,Z1035,Z1035⟩,(R u100 Z1833 100),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u27 Z477 27),Z3651,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1186,(R u7 Z1973 7),Z2783⟩,⟨⟨(R Z656 u46 46),Z3841,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1449,Z2185,Z2909⟩,⟨⟨Z847,Z3951,Z847,Z847⟩,Z1550,Z2372,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z903 27),Z3981,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4120,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1860,(R u100 Z2690 100)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3719,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1252 121),(R Z2034 u36 36),(R u51 Z2812 51)⟩,⟨⟨(R u7 Z703 7),Z3882,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2220,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4009,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u65 Z1685 65),(R u48 Z2444 48)⟩,⟨⟨Z421,Z3572,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z583,Z3763,Z583,Z583⟩,Z1309,(R u121 Z2098 121),Z2841⟩,⟨⟨(R u48 Z746 48),Z3908,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1500,Z2289,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3412,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,(R u51 Z1758 51),(R u121 Z2531 121)⟩,⟨⟨Z454,Z3617,Z454,Z454⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2756⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,Z1416,Z2150,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3936,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),Z2317,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4059,Z1043,Z1043⟩,(R u100 Z1837 100),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u27 Z484 27),Z3666,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1210 u96 96),(R u7 Z1978 7),Z2787⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R Z870 u50 50),Z3959,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1576,(R Z2378 u112 112),Z3256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465810 ok2465810)
