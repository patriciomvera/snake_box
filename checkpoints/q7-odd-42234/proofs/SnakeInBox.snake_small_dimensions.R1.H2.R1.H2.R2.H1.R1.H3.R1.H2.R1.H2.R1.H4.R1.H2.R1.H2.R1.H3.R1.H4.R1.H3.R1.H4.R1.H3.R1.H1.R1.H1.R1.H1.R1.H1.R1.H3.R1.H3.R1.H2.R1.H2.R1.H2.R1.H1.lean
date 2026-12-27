import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2448682 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 15906218149) (lf 981897982156300482) (lf 9298226494919463764140)) (node (node (lf 1252017190694215698) (lf 138552693194836) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 846777897163571364) (lf 5704933397) (lf 141303956300009)) (node (lf 10805829783) (lf 33539064504349) (lf 1576312102422429726) (lf 3416479)) (node (lf 385063) (lf 55530236715075) (lf 1117024664621449384) (lf 3342663))) (node (node (node (lf 1679533) (lf 98967321215016) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 13758980293) (lf 110621361578709332567638062)) (node (node (lf 828746454143238280) (lf 131956697071716) (lf 828746454143238280) (lf 828746454143238280)) (lf 466985) (lf 16510599318) (lf 141304224653533)) (node (lf 2885984291) (lf 139100905971885) (lf 811043) (lf 3326223)) (node (lf 101716168319113) (lf 954875284611965122) (lf 130307900137643) (lf 3277149))) (node (node (node (lf 10134659219) (lf 1474612) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 7449731147) (lf 1657386792662171696)) (node (lf 120409073901723) (lf 136901614280873) (lf 122610379350219) (lf 141304358953199)) (node (lf 12013887651) (lf 8523341883) (lf 128108474425541) (lf 3408169)) (node (lf 96218878664867) (lf 4899528773) (lf 59930565189677) (lf 3457387))) (node (node (node (lf 117108257235091) (lf 139650460008506) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 62127843434569) (lf 8892402629997261095088)) (node (lf 12684894365) (lf 103916399648923) (lf 12839352759550854397980) (lf 141304359002353)) (node (lf 125905692565667) (lf 1441185969377509408) (lf 196819964149830) (lf 3424567)) (node (lf 3020251173) (lf 1044949476249731208) (lf 139104127639781) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 1053962173398212802) (lf 69826572574827)) (node (node (lf 10671546515) (lf 128657491050586) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 6241820693) (lf 140754200477928)) (node (lf 14966579355) (lf 4094074925) (lf 140202699612367) (lf 3383707)) (node (lf 11678310562) (lf 55531042086981) (lf 1925227) (lf 3342667))) (node (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 14832771277) (lf 140203907735759)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 5704851481) (lf 140754468831452)) (node (lf 3422871587) (lf 1135011022429913244) (lf 15369789635) (lf 3227927)) (node (lf 128104984289417) (lf 1026937276964864197) (lf 129207851638955) (lf 3375461))) (node (node (node (lf 12013723795) (lf 136351522422836) (lf 12013723795) (lf 12013723795)) (lf 131953275027628) (lf 14027448523) (lf 141303419363561)) (node (lf 981886983952629915) (lf 136351858458792) (lf 122060556427466) (lf 141304358887615)) (node (lf 29139809902627) (lf 8523341855) (lf 125909316706469) (lf 3195179)) (node (lf 129204227498147) (lf 114912455614661) (lf 62129722662957) (lf 3309935))) (node (node (node (lf 99516339658901) (lf 125357748158536) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 132505178595529) (lf 811091)) (node (lf 14832607389) (lf 105015911211163) (lf 139103053766861) (lf 141304291885296)) (node (lf 125906229469349) (lf 5033730115) (lf 1612349146315407398) (lf 3440955)) (node (lf 4094042157) (lf 58829979607107) (lf 139104127639725) (lf 3539321)))) (node (node (node (node (lf 40134926082057) (lf 119856968712216) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 7315497035) (lf 69826572574767)) (node (node (lf 3825410069) (lf 139652607492186) (lf 3825410069) (lf 3825410069)) (lf 1396146674166186006) (lf 14765695124) (lf 140754200363192)) (node (lf 1318945) (lf 8389107741) (lf 1144036915530023070) (lf 3260685)) (node (lf 10920724719606218145828) (lf 125907571876035) (lf 13355938164705535475786) (lf 3277139))) (node (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 15906611405) (lf 1144046262788374734)) (node (node (lf 10404368998033204142098) (lf 136355548954736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639541) (lf 52233044189259) (lf 1153060608667254972)) (node (lf 87650737709102135901454371) (lf 516155) (lf 1053967672365564066) (lf 3277083)) (node (lf 8560081976655523119240) (lf 1468216364308684866) (lf 1062978719843958954) (lf 3539301))) (node (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 434227) (lf 13893198023) (lf 132507057856721)) (node (lf 4093911069) (lf 11584834534455804051498) (lf 122060489179290) (lf 140204310257855)) (node (lf 55528894308389) (lf 139650796044462) (lf 130307497435301) (lf 3309873)) (node (lf 129205167055019) (lf 128107132035269) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 810733705035423890) (lf 138551887888456) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608782356) (lf 131955422757064) (lf 2023651)) (node (lf 4228128799) (lf 855787295844155546) (lf 1135028616763703500) (lf 3187075)) (node (lf 1026919682362613922) (lf 13356277955) (lf 136904835899593) (lf 3408193)) (node (lf 7315365933) (lf 129206509478091) (lf 139104396091597) (lf 3391869)))) (node (node (node (node (lf 13423149193) (lf 131951596797976) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 6241755205) (lf 69826438324303)) (node (node (lf 101715094462601) (lf 2031736) (lf 101715094462601) (lf 101715094462601)) (lf 466997) (lf 14966907031) (lf 208915598639164)) (node (lf 10805821596) (lf 103916399665309) (lf 6778806339) (lf 3211535)) (node (lf 101716705222823) (lf 117111747322053) (lf 131407546245323) (lf 3359067))) (node (node (node (lf 5570207763) (lf 102266661453876) (lf 5570207763) (lf 5570207763)) (lf 7583703085) (lf 5436465223) (lf 1144045712696787118)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 12765570287955625001034) (lf 210015244632126)) (node (lf 15235063971) (lf 516127) (lf 1603340847750594596) (lf 3195173)) (node (lf 58827831877675) (lf 13893165251) (lf 68727060930667) (lf 3457383))) (node (node (node (lf 10182836931263069331474) (lf 128655343566906) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 417827) (lf 16040714439) (lf 141303419314353)) (node (lf 10537361557) (lf 105016045559987) (lf 68725718605901) (lf 1153061708849987774)) (node (lf 95119098552483) (lf 4228358193) (lf 1062975421309026468) (lf 3473717)) (node (lf 1053944579064430763) (lf 936859236700815496) (lf 132507057873125) (lf 3424627))) (node (node (node (lf 954862087519273109) (lf 125358553464916) (lf 954862087519273109) (lf 954862087519273109)) (lf 101716973740181) (lf 6107586627) (lf 17114800375)) (node (lf 6375596059) (lf 4094124085) (lf 1135028616360984732) (lf 3260675)) (node (lf 2751782947) (lf 15235342531) (lf 136905372803241) (lf 3195205)) (node (lf 15906218155) (lf 120410416439491) (lf 9298240007368016167116) (lf 3506557))))) (node (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (lf 15906349229) (lf 1053955576194228418) (lf 9298240007367613317292)) (node (node (lf 87421443301523) (lf 139652204838996) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163571348) (lf 51132995624981) (lf 141303956299961)) (node (lf 14966595743) (lf 68723570860085) (lf 14967070927) (lf 3449251)) (node (lf 96218610196643) (lf 55531042021443) (lf 1080992018976014504) (lf 3162443))) (node (node (node (lf 13691617436) (lf 102265856147496) (lf 13691617436) (lf 13691617436)) (lf 16040468655) (lf 14832738507) (lf 140203907735787)) (node (node (lf 828750302635278472) (lf 136354743648356) (lf 828750302635278472) (lf 828750302635278472)) (lf 466969) (lf 16510402710) (lf 141304224653501)) (node (lf 3422855203) (lf 139100905971869) (lf 7181459523) (lf 3178773)) (node (lf 128105521160357) (lf 1026932878649893058) (lf 131407411962059) (lf 3318163))) (node (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 6375989319) (lf 1657386792661942320)) (node (lf 120409073868947) (lf 136901614280857) (lf 122610379350171) (lf 141304358953183)) (node (lf 15235113123) (lf 69823216705583) (lf 128108474425509) (lf 3457321)) (node (lf 102816082665643) (lf 40136939708425) (lf 68726792478797) (lf 3309933))) (node (node (node (lf 99516339626131) (lf 116561655005256) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 14832378013) (lf 103916399583387) (lf 121510733455565) (lf 141304358969585)) (node (lf 125906229436579) (lf 1441184869865881632) (lf 196819964149798) (lf 3473719)) (node (lf 4094009387) (lf 1663051) (lf 130307900350669) (lf 3424633)))) (node (node (node (node (lf 1597603) (lf 98966247473176) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 1679437) (lf 8523751535)) (node (node (lf 86871620378770) (lf 131956025983066) (lf 86871620378770) (lf 86871620378770)) (lf 4228325415) (lf 12544200348022960848916) (lf 1153058410315186360)) (node (lf 12819095703) (lf 4094074909) (lf 140202699612319) (lf 3178765)) (node (lf 1384489) (lf 11953868503918762827842) (lf 61030211084331) (lf 3178833))) (node (node (node (lf 1695903) (lf 1376296) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 15906513101) (lf 140203907735727)) (node (node (lf 50031738740763) (lf 136355146301546) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 8120868889) (lf 140754468831420)) (node (lf 6644097059) (lf 1135011022429847708) (lf 15369789603) (lf 3162395)) (node (lf 128105521160329) (lf 1630279) (lf 1071986469458690250) (lf 3391845))) (node (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 131953275027624) (lf 14027448519) (lf 132507192074417)) (node (lf 1286173) (lf 136351858458776) (lf 122060556427418) (lf 141304358756543)) (node (lf 55528894275619) (lf 140200551866543) (lf 130307766132933) (lf 3244331)) (node (lf 129205167038635) (lf 128106595147973) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 117108525703317) (lf 128656283091016) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 132505178579145) (lf 811059)) (node (lf 8117414157133615939732) (lf 102816351084699) (lf 139103053766813) (lf 141304291852528)) (node (lf 125906229502117) (lf 5570601027) (lf 136905372803301) (lf 3522875)) (node (lf 7315267629) (lf 12175256455500821782594) (lf 139104396091621) (lf 3187075)))) (node (node (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 5436448837) (lf 8523735147)) (node (node (lf 2214797321) (lf 1867876) (lf 2214797321) (lf 2214797321)) (lf 1396149973103722518) (lf 14295793812) (lf 2072701)) (node (lf 2214846489) (lf 68723570810925) (lf 1859683) (lf 3293453)) (node (lf 10920724715757726105608) (lf 117111747289283) (lf 13355938164705535475754) (lf 3342675))) (node (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 8707854109071898132676) (lf 1144046262788374702)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 52233044189211) (lf 2089087)) (node (lf 11208532131) (lf 4228341791) (lf 1876069) (lf 3277089)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 1071985919098699946) (lf 3359079))) (node (node (node (lf 46732801122323) (lf 119859250413626) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 14966972619) (lf 141303419347153)) (node (lf 6241394717) (lf 11584834534455804051482) (lf 1810525) (lf 140203773386943)) (node (lf 55528894341157) (lf 139650796044446) (lf 1062977070778040516) (lf 3375413)) (node (lf 129205167022243) (lf 114912455598217) (lf 110016382146554406048989228) (lf 3482023))) (node (node (node (lf 954848893111279762) (lf 139651399532616) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363446580124630417428) (lf 6107603027) (lf 2023603)) (node (lf 6375612447) (lf 846779546229620890) (lf 995415378645057692) (lf 3195139)) (node (lf 1026919682631049378) (lf 13624713411) (lf 136904835899561) (lf 3440961)) (node (lf 11879686315) (lf 120410282221763) (lf 139104396091565) (lf 3416479)))) (node (node (node (node (lf 147339658756124) (lf 136349643374616) (lf 147339658756124) (lf 147339658756124)) (lf 7449600047) (lf 7315497029) (lf 69826438324271)) (node (node (lf 101715094446217) (lf 2064508) (lf 101715094446217) (lf 101715094446217)) (lf 3825639465) (lf 16577716375) (lf 1711436585126035516)) (node (lf 10805821592) (lf 139100906021045) (lf 6778806307) (lf 3244303)) (node (lf 128104984289447) (lf 125907840344261) (lf 131407546245291) (lf 3391835))) (node (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 6376005711) (lf 1974385)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 12765570287955625000986) (lf 210015244501054)) (node (lf 11476983971) (lf 1040447) (lf 1603336999258325028) (lf 3227941)) (node (lf 58827831861283) (lf 113263121064130) (lf 62129722712141) (lf 3359083))) (node (node (node (lf 10182981046451145187346) (lf 131953878499386) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 417811) (lf 16040845519) (lf 132506789224625)) (node (lf 12684861595) (lf 105016045559979) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 99517145063587) (lf 4094107697) (lf 1062977070777794724) (lf 3522869)) (node (lf 1053944578930204834) (lf 8560226109437932765320) (lf 139104396091627) (lf 3473779))) (node (node (node (lf 1237015) (lf 128657088397396) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 6107586579) (lf 2040055)) (node (lf 6375596055) (lf 4094124077) (lf 1826911) (lf 3293443)) (node (lf 3154452519) (lf 15235375299) (lf 132506789159081) (lf 3293509)) (node (lf 11879686309) (lf 129206509461699) (lf 9298240007368016167084) (lf 3539325))))) (node (node (node (node (node (lf 141841429446674) (lf 3473791) (lf 141841429446674) (lf 141841429446674)) (lf 8707709976289488486564) (lf 1053962173398221003) (lf 1957999)) (node (node (lf 10268893331) (lf 1785946) (lf 10268893331) (lf 10268893331)) (lf 828761849185206420) (lf 46734814781461) (lf 136905775456441)) (node (lf 10671579287) (lf 68723570860077) (lf 17114587355) (lf 3482023)) (node (lf 11275657378) (lf 55530505183301) (lf 1117020815994978472) (lf 3195211))) (node (node (node (lf 385055) (lf 109962437656616) (lf 385055) (lf 385055)) (lf 12819226795) (lf 15906480331) (lf 132507192090831)) (node (node (lf 828750302635262088) (lf 138553766936676) (lf 828750302635262088) (lf 828750302635262088)) (lf 991289) (lf 135254830006422) (lf 141304224522429)) (node (lf 6644080675) (lf 851282596235411612) (lf 7181459491) (lf 3227925)) (node (lf 128104447385737) (lf 1026937276696404162) (lf 131407411962027) (lf 3342687))) (node (node (node (lf 12013707411) (lf 128654940913716) (lf 12013707411) (lf 12013707411)) (lf 132503030833321) (lf 7449731143) (lf 1657386792527724592)) (node (lf 837756402579759250) (lf 136901614182553) (lf 121510733373595) (lf 141304358953151)) (node (lf 8338730055520019054755) (lf 69823216705567) (lf 130307497681093) (lf 3522857)) (node (lf 129204361732267) (lf 5436416071) (lf 68726792478765) (lf 3342701))) (node (node (node (lf 117108525670547) (lf 119860189937736) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 1513254010252525640) (lf 9445818464106941382832)) (node (lf 12684861589) (lf 105015911276715) (lf 139103053766869) (lf 141304224751857)) (node (lf 99517413531813) (lf 1597507) (lf 196819158614054) (lf 3359035)) (node (lf 7315234859) (lf 58829979623499) (lf 130307900350637) (lf 3449251)))) (node (node (node (node (lf 13020446866) (lf 102264782405656) (lf 13020446866) (lf 13020446866)) (lf 4228259887) (lf 5167996997) (lf 7584211023)) (node (node (lf 1253401) (lf 136354072559706) (lf 1253401) (lf 1253401)) (lf 1396149973103820838) (lf 121510330671253) (lf 140754200477880)) (node (lf 14966579351) (lf 8389107765) (lf 17114587343) (lf 3195149)) (node (lf 26940786663461) (lf 112713432342723) (lf 59930565173291) (lf 3244369))) (node (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14832738501) (lf 140203773485263)) (node (node (lf 50031738707987) (lf 138554169589866) (lf 50031738707987) (lf 50031738707987)) (lf 3825639465) (lf 8120770585) (lf 140754468700348)) (node (lf 3422904355) (lf 1135011022027194524) (lf 15772442819) (lf 3195163)) (node (lf 6789194545579406164104) (lf 4899528771) (lf 1071986469458690218) (lf 3424613))) (node (node (node (lf 801725406134829203) (lf 139650057355316) (lf 801725406134829203) (lf 801725406134829203)) (lf 131953275011240) (lf 14966989007) (lf 141303419363537)) (node (lf 1946378261) (lf 136351858360472) (lf 999920078253801626) (lf 140204310388959)) (node (lf 29140078370853) (lf 140200551866527) (lf 130307766132901) (lf 3309867)) (node (lf 102816082649251) (lf 110514274869385) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 117110136316053) (lf 131954818023496) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 114912791199944) (lf 679987)) (node (lf 2214846491) (lf 855787295844221098) (lf 139103053717709) (lf 141304157634800)) (node (lf 810742502202319010) (lf 5570617411) (lf 132506789388489) (lf 3350935)) (node (lf 4094009381) (lf 113813212455107) (lf 132507057823949) (lf 3219847)))) (node (node (node (node (lf 11275534473) (lf 125354526933016) (lf 11275534473) (lf 11275534473)) (lf 7449468971) (lf 6241787981) (lf 7449960527)) (node (node (lf 84122774184073) (lf 1917034) (lf 84122774184073) (lf 84122774184073)) (lf 1396149972701069334) (lf 120960574849172) (lf 208915598770268)) (node (lf 2214830105) (lf 68723570810909) (lf 827491) (lf 3326221)) (node (lf 10920724719606218145800) (lf 125907840311491) (lf 13355938164155175485482) (lf 3391829))) (node (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 7583703087) (lf 1695823) (lf 1080995317913600174)) (node (node (lf 120407194837147) (lf 139654083887216) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 51133398278171) (lf 69826438225983)) (node (lf 11476967587) (lf 8523341883) (lf 59930162520101) (lf 3457315)) (node (lf 8560118009301034107016) (lf 13490512067) (lf 1941613) (lf 3408231))) (node (node (node (lf 46732801155093) (lf 1523770) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 16040714443) (lf 141303419347121)) (node (lf 6241361941) (lf 11584825526706189451290) (lf 68725718605909) (lf 1153061708850118878)) (node (lf 10773132750418941878306) (lf 139650795946142) (lf 1062977070778040484) (lf 3391797)) (node (lf 837765199746654370) (lf 128106595131529) (lf 110016824881924623630434348) (lf 3359091))) (node (node (node (lf 954862087250813074) (lf 119860995244116) (lf 954862087250813074) (lf 954862087250813074)) (lf 11363464594523139899412) (lf 5704933443) (lf 1859763)) (node (lf 2080595991) (lf 855786745484361882) (lf 1135028616763703452) (lf 3219847)) (node (lf 1368103) (lf 15235326147) (lf 128108474212521) (lf 3522881)) (node (lf 11611234469) (lf 129206375243971) (lf 139104127590605) (lf 3441021)))) (node (node (node (node (lf 1417373) (lf 138548666662936) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 7315628109) (lf 8523735119)) (node (node (lf 720660063086346376) (lf 2080894) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825639449) (lf 16510599366) (lf 1711436585126035516)) (node (lf 1335331) (lf 139100906021037) (lf 876643) (lf 3260687)) (node (lf 128104447402121) (lf 125908377215173) (lf 130307900334283) (lf 3440987))) (node (node (node (lf 5570224147) (lf 116560312827956) (lf 5570224147) (lf 5570224147)) (lf 11216124826914795126824) (lf 7449747535) (lf 62129856946225)) (node (lf 102815008776339) (lf 8120639513) (lf 12765570287955624935450) (lf 1720444884026638398)) (node (lf 12013854883) (lf 8523341871) (lf 1603340847750348836) (lf 3309861)) (node (lf 10994520702001000833058) (lf 1646665) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (lf 14832345243) (lf 105016045559963) (lf 68725718556749) (lf 1148553160883421374)) (node (lf 125905424130211) (lf 1441185969646010416) (lf 7449894951) (lf 3359031)) (node (lf 1417261) (lf 1044945627757707400) (lf 132507057873101) (lf 3252619))) (node (node (node (lf 1677910035) (lf 131955623329876) (lf 1677910035) (lf 1677910035)) (lf 103916265447573) (lf 12470404363979179180050) (lf 2089207)) (node (lf 6375858207) (lf 8389107771) (lf 69825364451407) (lf 3326211)) (node (lf 335911) (lf 1017924579749298371) (lf 136904835670185) (lf 3211591)) (node (lf 12685025453) (lf 129207314800843) (lf 8855504637150434525356) (lf 3359103))))) (node (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1053962173263995074) (lf 7584211051)) (node (node (lf 10671562903) (lf 125358956118106) (lf 10671562903) (lf 10671562903)) (lf 846776247694688404) (lf 6241820741) (lf 141303956185273)) (node (lf 12819095707) (lf 68723570860061) (lf 14967070879) (lf 3547567)) (node (lf 11678318759) (lf 55531042054213) (lf 1117024664621220008) (lf 3293515))) (node (node (node (lf 148439304618014) (lf 116559507521576) (lf 148439304618014) (lf 148439304618014)) (lf 16040452267) (lf 14027432133) (lf 132507192090799)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 8120868937) (lf 139104127525053)) (node (lf 2886000675) (lf 1135011022429913260) (lf 15772459235) (lf 3277077)) (node (lf 101716705222793) (lf 1026937276964839618) (lf 131407411765419) (lf 3514795))) (node (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 97318457409704) (lf 7449862223) (lf 132507192107241)) (node (lf 981871590655615122) (lf 101716906541208) (lf 122610245001371) (lf 141304358887647)) (node (lf 1351717) (lf 8523341871) (lf 130307497681061) (lf 3162411)) (node (lf 102815948431523) (lf 5436416069) (lf 68727060930661) (lf 3285391))) (node (node (node (lf 117110136283283) (lf 1638472) (lf 117110136283283) (lf 117110136283283)) (lf 837768498751226002) (lf 132505178595533) (lf 9445818463007429755056)) (node (lf 14832345237) (lf 105015911276699) (lf 121510733455517) (lf 141304291885304)) (node (lf 125905692598437) (lf 4765294659) (lf 196819963920422) (lf 3391803)) (node (lf 3288703013) (lf 58829979639883) (lf 139104127639757) (lf 3473785)))) (node (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 6241755211) (lf 7584210991)) (node (node (lf 18143619768341) (lf 138553095848026) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973103820822) (lf 14765695172) (lf 136905708339384)) (node (lf 14966841503) (lf 8389107757) (lf 17114587295) (lf 3244301)) (node (lf 31338833174565) (lf 117111478853827) (lf 61030076801067) (lf 3342673))) (node (node (node (lf 13825851550) (lf 128654135607336) (lf 13825851550) (lf 13825851550)) (lf 8781505959783715651750) (lf 15906480325) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 139653681234026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639449) (lf 1794139) (lf 139104060407996)) (node (lf 6644129827) (lf 1564735) (lf 15772442787) (lf 3244315)) (node (lf 8560118009301034123428) (lf 5302198343) (lf 1071986469458493610) (lf 3457381))) (node (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 16040730831) (lf 141303419347177)) (node (lf 6241361947) (lf 1531963) (lf 120960977551514) (lf 140204310388927)) (node (lf 55528357437477) (lf 105015844126878) (lf 128108474179749) (lf 3326251)) (node (lf 129204361715875) (lf 114912455614601) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 117110136348821) (lf 136352864600136) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 131955422773452) (lf 203416228479026)) (node (lf 2214846487) (lf 855787295844221082) (lf 139103053717661) (lf 3162371)) (node (lf 1026915284316102818) (lf 6644392003) (lf 132506789388457) (lf 3375425)) (node (lf 7315234853) (lf 120410416455883) (lf 132507057823917) (lf 3375485)))) (node (node (node (node (lf 13423018121) (lf 128653061865496) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 7315529805) (lf 7449960495)) (node (node (lf 101715094462613) (lf 1966192) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 120960574849172) (lf 208915598770236)) (node (lf 1297054836638056472) (lf 103916399665325) (lf 7181475939) (lf 3162383)) (node (lf 128104447402149) (lf 125908377182403) (lf 131407546245347) (lf 3424597))) (node (node (node (lf 3422724115) (lf 139649252048936) (lf 3422724115) (lf 3422724115)) (lf 3288703017) (lf 5436465227) (lf 1144046262788145326)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 52232909905947) (lf 210015244632158)) (node (lf 12013838499) (lf 516143) (lf 1603340847750594628) (lf 3178789)) (node (lf 1400875) (lf 13893181639) (lf 62129722712165) (lf 3424615))) (node (node (node (lf 46732801187861) (lf 125356808634426) (lf 46732801187861) (lf 46732801187861)) (lf 483379) (lf 14966972615) (lf 141303419314385)) (node (lf 6241624093) (lf 11584834533905444192282) (lf 51133398294557) (lf 1153061708850118846)) (node (lf 10773348923201055662114) (lf 1144019321196232862) (lf 1044961022799544484) (lf 3424565)) (node (lf 1053937981860438178) (lf 1044949476249747652) (lf 110016824868412175078228012) (lf 3391859))) (node (node (node (lf 954862087519248530) (lf 1736788) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363464596172608667668) (lf 5704933395) (lf 16510632114)) (node (lf 4228112411) (lf 1548349) (lf 1135028616763637916) (lf 3227907)) (node (lf 2751782947) (lf 13624729795) (lf 136905372803273) (lf 3547567)) (node (lf 12684992683) (lf 129207314784459) (lf 139104127590573) (lf 3473789)))) (node (node (node (node (lf 1679517) (lf 139648178307096) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 14027432139) (lf 8523735087)) (node (node (lf 828750302635278484) (lf 128658162139236) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120639541) (lf 14899789974) (lf 1711436585126035516)) (node (lf 2617548835) (lf 139100906021021) (lf 811075) (lf 3293455)) (node (lf 101716705222821) (lf 125908377247941) (lf 130307900334251) (lf 3490139))) (node (node (node (lf 5570256915) (lf 119858847760436) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 5302214727) (lf 1657386792662171728)) (node (lf 120407194820755) (lf 101716973658265) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (lf 15235080355) (lf 8523341855) (lf 130307766132963) (lf 3375401)) (node (lf 10994736874783114616866) (lf 44535120453701) (lf 68726792478821) (lf 3441003))) (node (node (node (lf 99516071190675) (lf 138550948364346) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 1712209) (lf 9445818464107210014896)) (node (lf 10805813397) (lf 103916399648939) (lf 68725718556701) (lf 141304359002361)) (node (lf 99517413499043) (lf 1441185969646010400) (lf 6644359207) (lf 3408183)) (node (lf 3288703019) (lf 1044949476249747592) (lf 132507057873069) (lf 3375481))) (node (node (node (lf 2080579607) (lf 136353669906516) (lf 2080579607) (lf 2080579607)) (lf 101716973625493) (lf 1744981) (lf 25233924152)) (node (lf 10805829787) (lf 33539064504365) (lf 69825364451359) (lf 3350935)) (node (lf 319523) (lf 1613893) (lf 1117024664621449416) (lf 3227975)) (node (lf 12684992677) (lf 129207314768067) (lf 9298240007368015970476) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2448682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c551c25d0ced2a862dc8694953f00240618a3a953b19f433b4a9b871e15fa54cc3ff11d20bac2684a978b8e14da54ac67d09412a4e2698a8e85bf0b7c2d8492386061a62366c6cd0b551c0638087f1141d1f56337819312461f52548c67f0b8e231a547ca7d0d312a3628a8a24951718fc544c7fd150f1ffc3e54a8584ba0bba541c9e90d312a064f486b694ff231c33f4a7d932e1fd253dc6070a3a1582496c52f1259254603d895094f309441374a73809e29ca3aec75d0f660a342b1832f0c0a1b5a53bc067050d1c2615d867f0e121f7a53ac2c900da0b32384c7090f662982539c37f092529c6526867694df054449e49e393c61d722d2c5a505e929b633d86888e071edc3818a6b90061ada534c60b0d6d299e31b85aa94cb16d429b477f87621dfc0134a6380aa09ca530c17d0ac525de0be866f0ac625dc3eb4a5f8676278452ec28d14b7200c3b0c7e50ec129664018a578fca1eda52ac29f0cfd266627d89990e121ff44f04a5385f20b4a50fca1f14a30a343eb87f30ebd293e38487d50cdd293600380090a61292e17b8698832b08ec0ca4a4987560f62523c2c30149291611d864094870bdc1374a418c121ada51fc9150a7128f628b85389477100c2684a398dc21aaa4acc67d12b128de37086a88eeb14c433b47078e0e1dd251ac6130ac128ce4628a229463095c1474a2f831a1902462c8c50f5928b6309856294570e1429b4a2989f61322513c331051d28960be8564944716fc34b4a218cf219da50fc2570cdd287628b8a1b8b6e14da379c7ed0de51c3638680269433094414745958b2a164c20883ea942f184c4fa4a1585f20d7a509c2b104a60be4137470b8e16006a463c8c70fc523ae1c385368de31bc44754a118b7e1a52507c30d0d31283602a8270941714dc504c8c70f5906e60dc81bb097612e405480ad07d30fa41f288e68d7b0cd435e47838fd61e0a194c37308420e9a193c329003a0c9a503c6ad0d5613bc4d84a058fde280e38487fd11ad2806024808a93ff10ac213855293fb248420049fb885a0e824fcc42d074d23d627588f493e71f9c33f475593e61d524fbc1ff004527d619d86b893e71c044f8c7e10cfd27be161868c93db0a5c34649eb8d2a27a64af87ee93cf188c49349e58fea1a524f1c7ff0f51278619d86ba93bf250c3d449dd8af21ba24edc1690ade1552390c32306421c824ecc5270ced275e0b4856f0a4e17642aa443d887610f2390c5f100451bfe01386ff0e41275618182d293a719d42d649d1818613424e7c67b0d1927361b883ba939717b401147458e0e1d124e4c61d0d6d271e4af87a8938b270434c473f8eba1c2439f819293870e742a949b18be226c24e0c8c50ead26fe30589bd8a2a15824ddc5150ac926e628a860b0ac525be36b896f0db126de114802e887b10f435b496b92d619fa4dac7f30ea926ce4cd86b68f571fcc3d549b18be6008a4d7c8df0e7d26b633d84a092c719fc30589629357253435c49a98c161ae24d3c99b0d7526962bb868893470e6424749a18eba1ffc3b7499f8e061f8a395c7eb0e55267635c899b8ffa1c244ccc7df0cfd265e38187e30cfd26562be89669327043c1aa472d8d76111c35c4719804e02c438c87ed0e5926462e3893c931f262c3a9498d87fe133a4c5c7090ffa1aea4c4c31b05dd261e3fe87090f9619024c2c39f00451d0e17e86988e0b1c143a149838a0626061fe84d092ff17dc011497d8fc225ee3f987f08e831d543808741032525e646f875292ef1c043da497589f612824b9c7090ffa1ae24b8c3ff09a11d6e383875a92df143c4b6c62b005d25ae3f089698fe61d5413947958fe61e524b3c2c10d1d25963d7875892c71ae44b0c7df12bf1ffc3fe495d92861f7a4adc7e30fca1f3a4acc5050949255e1d7856092ab145429d495385a21d96384876492a30eac251494f8bc21aaa4a6c7e510051dfe38d87dd0efd252e28e866e92930eac2b0491392261d524a3c253060609ba4a2c251053605f413985650ea6250e3ff87b2928310b4011493f870e14ea49ec5150a7124ee0338490927311cc33749218846248249bc2510ffa200c38487030ea61dbc3b0827106be023c1474935841206f2499c5570aaa10bc2f780229263155c2aa842f074124be22c8928925b074c2d9492b8a2e16fc2c847bb8ffe1eea494c22d005d249e33c86e30da9249621284ce92471ffc39f4921884a1aa248fc2e1099524760e182f092370d341a5802e923314ac33b49178c521b8436a49158f56244e3f987e09223204c02a8840921f1d8c486c7d30f71242e1378909828e1562483c67d069a143c36e490581d20bba481c2ef1203043c26548ff8186132a47ec5370f5f1c143d748fb82fa0a3247cc6710b5523de2ac85530ae605b2472c00502a6239247ac4e9004523ce18f88dc91e316b42d9820311df1094011470d8e321bd600d86f50e1923b6303856291d71bbc00248e98a5a0ffc2d848e7800a239600d86ef0fd61c2a471c28d11c31f7c46fc7ff0eb923762f485e70045236e1fe88d98a12132246bc3410d7123562e388d3861a1a5a468c67f1131233e1c3886687670ecc1fc837c919b05fc0c088cb800a009c37987ed0e31232638c8026918f1a54462c7030fe9230e337867f0faa1ffc3ef48c186ea0dcc2d548bf80ce124a45ec06d0925) (ReplayFast.packedGroup 6 0x1f4e00382610fa51fce49186950b8e210a3f6c9c10d2d1fae00f80c48fcb16ac3cd86028fbb16b42ac8799826a1e623ecc151128d1f4e03387c7850a0a0c0ff816e8f4f094c156815104dd1e8e19882a106b91e7e2b8868e8f3716ac0fc85b28f3307d40b6479384ae0cc4150817d051a1e464d0835c829f053c49e478784a22d4a3b6c21d16a1006e3b6801a800b1db4002474f8eda1d3a013c7a3004d1bee3d186fa8f0b1e8c3c347118f8e1c4237ec7c70df91be63e386f88def1f7437b473b8fba1cea394c7dd0e511c963ee87248eef1fb43c247498fda1d2239cc7ed0e711d1e3f587468cdf1f9433743e58fe60f923b5c7f30f351d9e3f987668e6b1ffc3cc471f8eee1daa38ec7a70f3d04c63e981308cdf1f64337447d8f2211f238ac79308f904c639a8130804f1c7c01347118e3a009a00dc71500351c3e387801a8dfb1c4400d40058dfa001237dc6fb00091be637c80048def1bdc0024937853a24da4efc51513bd2d560258a708be314542f84b398a4e2ce24c4c25d131124d62b88b1886a719ec1a941df83be24d257fc42115fd1bbe28a851f0a4200140ab86ef0fd61cda5a9c66b04b2055429c4b5183e609225a7c0e909f22d36010832c96970ff42644b4987fa16c24a5c50309911f5e3f987d712952d1e1fe85aa889f197c2278666968b0efc31f4b4387fa11725a0c5730d1d1f063e987c0967f004c0524b3d8b42133a59dc26f0eaf1f943ab47bd8fe61ef259cc5e30b5610842a94b378fe21f8259ac10905dd2cce2ee85df00452cc646e86aa965f072c17647178e2e009a596c1f903ad086e18a86988433086c10c828c8e27006c3d18712965716e434b46f38de600123bdc7a30ef5274e4e982ec9653074417647798fda1de2593c04301b201da09dc13d02760bb2592c9e90d2d1fc63f987f10d2d2c8e0fa82ec964305fc2908562963f074c1764b1d876a128a58dc25d05d92c6633d868e962f0e442a94acf84ca2b3a58ac3b509392c4629c86410ac6051c5884b138a0a1b72588c23102ea06b2585c67b16152c362b9868a950f171c57c47b3950e1eca585c57d0d1d2bee1fd837c95f3190434b897b0f992bde1cd855293970bd417680db11e117ee2f789ca8bf317e401085fa9517095c1a082d294a3007c00e85fc93571394356896f8996132410180db1242008a1a9c10b021e12821a8c35300520d4249cca8b11ad1ede4d587b68fb720ac44b889d10aa08ec19a835c8f73089c0eb475d922609ba328c4ef09da008a0d0c1a303420f82323c01f00420c922f8c67f12ba1592220c2fd10b10f0615082fb84ae081e198828c837319ec52886e312de19ec52886e3134a2c3431582210be215e433d8a511236215437189a50cf629443238b0b065e246c58682070c56088455784fb0be206e4328866304ae0bec1e043e58fae19ba1e0c5b50fb626c450380e915f10bee371867b13da05f458682210c561b8c33d8a51134a17c432886630a2a16d4014832f1616191c146875d0ebe1d8c3ff87f30fa61ea43eb87b90aca0bec57b85b5136203a41d589a50cf61ab450380e7107a218c1e0853d028e0a2414382c31402128a17dc9390a6e0e1c43241b98ad619444438857105a198c4d88257054205f42ed8afb01960a3444f86ad140e1d7c3b1851d09a621e43f987d308e61d9c3cd87b9097606e425c856301560b4422083e505f61c32586c67b14a22c340174b0f82ba1552586c67b0a1e2c22585c67b14a21b8c28286d90daa279c315802f020e042c26584d1094a13a458546478cf629443718647160b2c04581c62b06961b5a528c50d122d191e37189a5160a28e42f585db0b6a19ec34485790c8e2abc36b8505140e0cbc1288a5116060be442a4a5190ae0be41298a50934b19ec4d24b0b86ee100a582c6e3160a18a4315867b005e143c36c8b0982161282583c56b0ab52c16371867b160a1a222f8c65f0cca17c42364b058dc619ec36b8aaf0a1a143c282856b0aee15e4328832f05ee0d3c11086630b6a1a9c2ed8afd09220944528cb03113e21e4443882d02fa147449c829914a12c0e58187db8a2a20944148827070e1f6c49c46518ca211b421486a896070a6447e4b01805e246c28786d891fb05445808a6e8e2f1fac38b47db91fa1f6a580c96504dd2bfe1b9840293bf15844ef853695fb03944d84afb8e42210a57bca370d5a2bdc4d88af981ca124257bc72110792bd637686d495e7094c1374aeb8dbe2baa578c6790dc61a22577c23b0c892bb628a8a9695d719e436a47978fca1e5a3d6c7e50f592aa65548804928b05444a24ae986762b8a573c2c70d1d2b962d484d095c70944507829915b92b8609c8530957f171c55f4adf8a3a184c5304add8fea1d841474adb90061ae256cc009008e28ea56bc5a905e92b5602580c491d714542e388ea95a718142d64ad1900627d2567c04705dd2b3640187e38fca1f8c565c2a50cfd2b2619d8ac7854a269a562c2670ced2b0e3f387d30f7215841d5849c95831f8c3f2880313c1253633786b7129a1f6255ec6bb157a200a55fc6950fea2af63f287b7137d2aee53e874295730cec50c47fd8ffe1ff455bc33b13511f463e987d0956b098433b4ab38ada270a558c67d09392abe33e86d4955b16dc51e4aab8cd60a3238dc71b004d2aa63e987b90ac12a9e2f58a38954b)) (q (ReplayFast.packedGroup 6 0x94c4a94c298a4e1562613c58d037d30961ce855a9847124443f4c21873a123a60fc14911cd301e1cb848e88fb094c17f82710dfa00d439880b080070004001847c8b17227409883411056162c60382ad04a60c0c60f86bb100620043ab897b04e212244914c1f84a60c0c07c82d30ed22ee63ab87d91771301e41584af183e0ab412983030c3e301c35c4c1f905612bc1568253060623443968c07900620043ab897b0ece0c0417f892305a6137460f872b0e15234612983030e221c5c39888d112461a5c26e84df0e16254e17f81e512a61d4a468c2530fea1fbc3ab8765183e0b4a2c5c82b04a60c0c44c82b5180e224c46887e10fbe25ec3b3895f0d2e0b4435c85b50b1606dc3028c190b5a22522c7c58f037d307e129830104e2014c05841318262210260ec60b108d303e35686ab0bee23d2292c51b0a321bca098c131059e226c607852510ed303e44e882b095e303c3d287a71771306e5b288969833149c60bc61311291e9617c833504a61d4c3b2895f05a60b4435c86bb01f2085422385018dfe1e942804c0f90560ab444c899b113a20ac19a86bb09f61ae430282f9055a22646038893059e303c4b786ab11ea07f42538867132e1dcc3ed856d0cbd305644b86091129304e293855492eb1d7c400828f0d7601ec4ba4bb1851e08645d880809823094c17c88fc981f303c2fb88f512dd303e4b784eb136223744508609113d30362b88688981714bc0e485ac8603094c180805780ae09c2604c5270bca1562603c1510eaa2bca601c271009e1242600cbfb11652ff630588b292df1ab44b786a897b3114c57f49ab98060b4a292c4e50d5a1aa410189ab041203940118921099e010c5c0420989ca1242098c8410412226c4158c0111320ad43aa8877105622146038893056a22741298bfd09fa13fc292827105ee253c0984525910a13fc27e88771056301c44982b508e6094c0298997100619fc3f083e50a4a22545ec86050d720d0c28f85211195149627f84fd0a4614943798c0911912ff64158bfd113930261a1861b0d71301e15a847304a630165d5867e9803082443b888508e620ac6008bb9912619ec344856b1772225a601c71f100d3006334882a97ff15ac5dec60b112d19a61298bbc85ff094c17f448584e619a4242853a97fb0ad45f84bfb8c16235a5f4c9790f4d263e23a84770de10826104889b105622144498841131e2fa444c498f84a620ac44e82cf0cf61a3414b8bfb112a0cd43d382f9131e1d4c4da876512be1dc416982d10d721f6c25b81b70c0a176c52785130b592fee14b82531056054444e851714e61d7c4008b7906820a3c5fcc4fb00f626b25fbc47b0ded269e15d89a697eb0d045f9c17d174517562ea801b0f892fc633f896116f12fbe0a88a738f5626d429d8a7304e52fa615a867f0fc226d43d3420984122fa444e889b1056221444c8841129a0ad427e84ff026304c444a4bed94061f7a098c67f0fc204c43f345238a4606ee23c83e482632434129851d07ca11ec23c8bed0ac6185c38d86f7037605240984bed82f605e44654be997d222725f5c2f904e12fa6104889b10562264420894d056a2f9e44a861313652ea65d486b697cb155c2a9820102d92f8e4ff846c97c308ec1ae42ff85fe2f760a6826e8413226c33d86890ad6082427d849d0756227444b894d0c16225428e8bdb8ac22f46486880511ad25362f08bdd086b19443544209908219ec344856b041220dc5dc88b48413094c33d868d052e2de44018801100e1d5c52b87670e0e2f6c3288bdd17a2184c4a6851d145a15841d5849d094604342888435066a0be41388af305a20b4c1ae811f04120d7c01c836d01da232a5e8cbd1105d2f7e11d864297bb17dc29386ab03fe07dc2ac85ad0b620e5c22a89fc8f071e0c3854bdb8cf61a3414b86890922123c027854b04e20bdc3584bd98a4e17842d586a90d5624845ea4bd78a4e178435486ab0aa610b45eac0e909e52f4e383880697a32de41a0829b02fa296c5d14bcf868223ea5e6c23b055a0d725e5c7250e5d2f261a0828e929b1474309894c978f0e5c1be4bc58a3a227a5e1c613113d2f0602d86f90e4d2efe12b8bac977b1e9c3a98515149d2eee05688e697730be45dbc23b0f252ed612983e4976719e436c4bb18e521c6a5d7cb79175b0f944004bab8fc214541f2498f866a263c3d34ba99006267c5d3c67f174b0aa414f88208f4f0be43d34ba384ae0a325d0c1c50b5d2e7e249837109452e76286850f005d2e6e226845707bd2e66006837909452e5e19882fd06b9272e0e989ca90130aac1548808972b04240634b938bf6008c1cf85589723089c1158144971f074c59985ac971b2ccc2d54b8b805a114c5c4c5b30f360752516c51d14592dfe5bf8b87915e16fc4534b85915e22d45c1c6070b212e0608480c496ff22bc5bd88a696fb14542df853696f7145c29b4b5d96ba22a42df88a096f30d0435d4a8d914e2a3441b4b7788b614445bac0290c6d2dce2978b7184be19da5b7c6490c9e16aa5b6c52d0ced2dae44c8b6990ce12b44094b67871e0f625b2c60711292d8e12f867702720a025b0c2830512097c0b74b5f85420a8c4044b5d8b72171c44f4b5b818a133a5acc00b028210042d94b578a5e00325a9cb5109ee123a5a8c49301ce123a4d0c1f30b591ffe1b983930fc9) (ReplayFast.packedGroup 6 0x13224f9c90d13e532f652787de997718fc1e2856092ef181c28e897681a30d84068835c99730bf434b4cb780f6128210cc34704321ae265ac1d10b5932ce19d828c996319fc3ef895f142d28fe0a88a3f0cfd32be087810905e1263e4c7873702a932b628c851b0de132ae3038c8299530efc2b04c83847605f46418562994f0b143464ca582fa0642651ca01194300ac1dd4c9f861a09c23f6c7ed04e11e8e11d87a2993b1d9c26580a71515040605280a10202046264dc1030139326608384d0992f293c3f74c95823203fc08184ca9927114c26741038206046251ec153147932462f285e30045323e1618c8d80da0a0a645c3210646008a4a0c6ab0d520c84191894093ef1aac354855501d227da642c31d063e1944011842f0d512d162178022957f02ec267495b8fea1eb429b48e581ba0bca3d2c67305de0bd40fb832c8f1f0bbc0fb82f48f03094418688fc8efb0bf45db47798c7e256c33f41bd8422049c0de46ff950a0bcc1128b2c890f05a42aa443d8676094456e88d2881b29143d587cc878f19ac137438b881a0e2a1d8c14b11c90e1618985d10d2d095628d825507c90d9e2e385150c161e941b3856113be2afc3da8a5708321eac4bd87cf127a1a5c31f80d703da006c21e878f078e11921b3c60b0f4a1adc28a85c7070a110c1d887cf0f9a1eb44bd85370d2a0d9c3be84190ef2121c1c543b18c161e9435b8443070a1ae464280fd0a2a171c31f87170dfe1e2c3c083b10a6e1ebc3fb8695082b105423243b188860d9c1d847a58c1614542e38803100220143d68a5712f61f4449e853713721e9434a869703da047c20c80d70e261cf44698154870b182c28a85c7070a1adc40188050f5a1f445a28536870b182c2e38385078a18fa1c2c60b0a2a171c3e787cd0f961eb44bd895f127a14dc34a86970d7207b41c280d7190a322637a8c7e990f134c2474c858c16171c10b820d1372320e3d98640990304140454c7f888603f44644c7d8922124c074898498f7004c1ee4c79915e23b628e88ec971319d45c44c7789fa272263ac4a308ae2732639c37f091d31c623984ba98df01040384c6d98d60b42489c91304e126a640089a898d704840f081be987330e43fb4c69824a055a4b9c9730fdd1c7e38f87fa941b0abc5064c6787960dc41d14c658eb21ebc5564c63975a1ae2556c1511559317e50e89c7148130e63e8863e986b21a42538878985f21ac253887a984f184435c497f8bea25fa5e7c6090d7128be232801b0f1d0bfe17f8840860b0c14468c5cd0d2d1e964dc85c7145e24f20bcc52102f2158a3d0c48f0e330dcc23ec42107450c06272848e85ff03b444e4215809e1252098c06b092103b61298131179e20ac10a889b06060bfc19a82ad0e3221dc07686bb0e5a1ae430f88d108fa1fd43f787fb0eae1d94383830105a60d7c07c87118e22045a23ec33501da1ae4156830312461a5c26a85b50f4a1e9c4a38893028e15ac61a40ed855a0c0c12988031002201c3ab897b0ece1c1c180892305a60d7c26a84dd01da11f238cc2ad066a0c0c23f8719055a0cd41818253185e1aea17fc131179e085444d882b112e0d0417f87a11351234618182530566317c3a9875b0eca1fec169892301f2135446847a190ee0c0c129880310021d5c4bd876712461a5c16982d117fe135426e84df0b6a16e42e381b7110a1bf4389889511261cc43a6852711d216c41fb8c61028e09d40298483016219bc012812f825e309a17fc29b05fe11fc181871984a61c6433d87a118b6248a3d0c25309a612cc24882d3009e1e823edc75704e10bfe23f830304a61aec401880112f61d9c491869717fe0b4c16885cb019e138438580ad096a19bc097851f0de108564158253059e1b9444b833505f20ab43ed87730ee21dbc3ab876712be0bfc57982d305a21aec39686b9029203e410a88c90c1230e2630c5550ab215c41d04c5f856628324e0c9c104e1317630e83af1552272262dc97b12e930be40188010eae25ec6174c59809e254a06fc0a10146037c08c477d8efa0ec262bc335179b0be45e64c559702133a629c491187e132a620cc41099131462ec8552989f07dc2d64c4d8ab21e642d84c4b8e8e06fa5e7cbcf1055312623185bb0c7d2f3e5e78898988f14bc33b4c45987e1242621cc3f099d310608484ce8e231c443994c3f81b2010c03848e182fa19fc4708ba2979f0ad433f82530fbe237c5e74c3d8bc21aba61dc41d0de930e63a481be986f0ddc22883ba985b17842ac4bff860a1a5c0f282d0826304c4420414f8ba2053a5e4c25717912ee61a088e382fa238c33f47d9883e11b2098c1311139162e2b88a6c826320ac14d882b0b16094c0988303110a0d043ec87530eb61d944af87fb05a61aec25989228fb30d0461b8bb910ee094c18182710fb2013c4498c2d0fde257c35c8bff14d92ee644284d512462ee43fa4c37910a226453e830304a6248c33f87e10fbe1d9c4af82d309661aea61acc190aa930ce1ce84929863038c052458b8b162272617c271009e30b6491895389a612422c5c58b095e04c4415834105361c66129830312a61fd43f787570eca257c13882d30d721aec39680cd006a187c07c871892a7094c18189230d2e10744a984e1019e035416987a184e21d5c3b444e189c21bf43d04c2b81aa1d563aa827092a7))) (q (q (ReplayFast.packedGroup 6 0x1d161a582ed044e1b721acc10f1669064614d817d0a2a054429d87a90f62237c3a2875b051a06441ac826e9c6f29646c64d958c1636544dc4e3589c6133a35fc33b0d7d07562d885ab044e0752718c5ab1c6216ba719c623171a16bc36b8e318a5e38be11281d49c5b13a42758c8b166134a669486a89c570e7461085530aae2d442188e298402008a713c45106ee1002712c2651c47098c0064de7820a379a710c5b91089387e05d82f29c3b0edc24e4e1b85fa338a65ec67f0a2e32f270cc17d02fe0552625c7e90e0e1f7c46f87e10ece25ec17e82570e8632e41828ba305a60b4420e80cf0b721c2c67481271895234625f84b901f2234270bc6290da9385612086629c27042c02641a7834e0052708c4490fb1383e40088d69c1b020c0064e0b85fe20e2704c9e913c1381e3178627109a38161b3884693bf0e1c4ef4a8195022842701c613108938064f48b789bff184c6c34dfd84ae20e26fdc423080537e614c8a269bef325c34a4da590b6215c6d288229beb215c0a888229be720e417e8d189be3042c1a74def89a2132406e80c49bdb007427c4deb90b6171c42b4de980aa37026f3c0470189352e36c8d4b0da9379650788429bc7145429b4de190ee13544424ddf879a0f3c2194ddd9bb6134426480dd085213e26edc449083e11ba6ecc32909a2132406e842d09f1375e04384a09bab03941964dd38a1a18b436a4d4f87ba0f7c21383a69a97042c4974d47845600ba5ccc18b1a8d03b613480ec87db14b41f64a3d8b8228f2319c671173118c606c802289eb18c4016863289e313c400f84f49a8f1acc17f40ed8d6603b21f6c3ed1a9510f614c843c947f0ad451f47ff86ea1ffa5acc67516b130461568c1097bb0ab45ee4b8b88b62e2a51ac51d14690e2e2978d4686d30da41c5412f83ca04ba5e3c529178d15162a28d4e9a1304d46844c81808e32026e8c16d0ab1373e12b87d69b9b0d045d14dcb858624d26e4c30d14f30a6453c4dc784c619da6e2c6df0d111d06008874114c5370e2b58af09b830c0c3f647a385fa1e8a6dfc2c316310a7614e8a629b7b0c0c34b4dbb892201044d64db9858a2c626dbc33b1a3936d64bd88d29b670c343f64db1826a05ba6d7c31b0d5d36b64a483d89b5705446814da983a616b26d3c06d050d28c61988a30967f0afc0368b3e9b4b171c3c0420d86be0d8c106823c9b470e3c2474da184a20a426cfc30f0d2d367628d811f0a71366e30f86b9042e36326ccc7ab0a6d1cfe39f82909b2f00240384d9594b21afa541ca830d71364e2bc868e9b2326d413b41e983d208f26c7c33f0d75363628a85629b17051c1404d89857619fa6c3c33b0d72200c28a8d529b0b19ec33b4d838bb61aa26c0c0d306bd35fe186825104e11ffe1cb87fe9afb0c446bdc4df0d3135e666889e09a2f0a941494235846a345a2e6c5cd047219026bbc5530ab2068c2c34d758c220d1c35c4d7382c60a1a6b8c33d0c3e1ae26b7c30f06b910ee21d84470c7d35b61ff84c8933b0a944ce4d6b86f20eea6b4c1eb06b9359e2db89de9acb030c1794d638b7e14e2505c5c71415358626a86949abf1ebc3fb88d49abb01042514d5b99d60d7a6acc5110941355e1ba83a69aab030c2674d5394ae29826a8c3750745353e1ba8d129a9b01b42484d4b8bc60e542d5845906f92c6e18d8b1a88fb230423e4d4990c22b7c42c4d4783a616c269fc2850502039469f4d4584ba0a046a1c3170632008a6a0c25f0a560a1414085550aae03942178d3f8406008a69ec34b03a218bc36e86710b5934ee0e882ed045a16b2613c20d184d0c1e34a86990b960c1c3854d398ce60bbc17a80e903ee008a69bc2c10586005269ac0bb01d534ce29585589a6310c4074802297ef11e45fb4d2f84ba3232696c31d0d5534ae35686a9063e26c2694c8dd06461ab2693c4950aa20a1a1e3c7ad0eae0f1c29d4a2b8b9e28aa692c25f1a470984006420f8d721cb4079820f1191081e103885e8037006c3e285d29a4314d41e34d1f8cfe245450e4c939926132a68ec25105320a3268dc0e500e134664108847176e20e268bc2390e19345607480dd05e11e0614d87809a2710bc1d14d11884a100a687c6730945343621084009a17036c0624d0983ea0752683c5f30d55341606e80c69a070a7c128875d8eba19fa4cec33b133934061418287058205ba67fc30d0d3d0ec61c48383076133f630986b88a330e0428c853a99f70cfc3864cf98a3e148437b4cf7899233d622d85aa99e718b428486dc81e703c407986ba99e308841244cef8dba192436c4ced84760c3457c4ceb92f61dc259bcb370cfd33a610b8ce8825304a408f826e99d3082c1ae4c2d8a4e30b2673c25b08ee0f92473c03311cd339618d828699c7135434c4bdd86122f72670c34b05d9337e184826f03cf079c1ae4cdd8c461bb266dc73b02ad336622185608e031c043b84cd783a216ca56dc76115b53356116835499a707441a582f499a30c3419d82510532200c403818d8eae1d84383826f051a063460fc30d06b905360a68c1e80af0c2c02b4a1585320cc450a4ccf8d761cb42804ccd8d1a1a242b982c6999709c43ab87f5141d332633886888c33186438b4cc786920a3c07d86ba998b106434a48d1806a02ba189c31311a101fe1a4807f051d330e2da8a7e99830da41f54cbf8a16) (ReplayFast.packedGroup 6 0x3b3635782dd099d24a61c58bc509f60cbc78e89290af63b3435d8803133e19fc14b81ad028e3c7c4494ecd914e22bc76688b4925324a478d4ef991763be478b47a9978a3cc429d8f230f523c0c4564f31905a227c67e8f2f94b22b7a791c53b0f52257c1b38cfd1151250e41b88bb115e22d45bf817d0f52250c4764f179b1220da5adc00b000e2d6c2a083a70652007c62a84c896b7066c78b83cb16b6153c2ba85711e462bfc792802f021e3cb6792802f1e57042c24f4f2985fe2e9c42e4f2790ba2144255880c9e4b08b411285ac9e470cbc26484fb021e00bc4db8225028a093c12f85051e421aec401899f174e20cc5cc885c9e4320dc45c884d056a20dc47188b896b7002c1d383291e2a007c5ad4a87906e22ec4538861115e22d411d860705fa2a1a78fc4fb0a761ea44af86bb11393c7677d88b89e373bbc2c04f198f521ebc4af87e70d7619fc45c4f1780160e8400f842116b63c56087810709992d6e0038b5a9e273c3c2484f119e1a0bfc430885706ce216a787c0d901893c3617f885e9e07257c67e4a1d914a287445949d584a6275250eca1d1159066e0cd802d00563c0c228845315620d5a785c51d0ac53c2628e887a9e0f181c28e87089e0b05f44154f03833600ac01688d906ad3c061e5849c9dff14dc4494ed58a1213320cdc02d04c6066c64982e91daa14ac2a7856f1dc93b560cd800b1daa15dc1d1842112953bf65e28ef78a762df44228151105d3b562818ed49dbb22ac4518b7d116d3b560cd8ed519260b7476e82e9001613241f7845107fa0e8c2bd800b07461abc131837f1ded3bee45588a3116e33f44e38b7c9df324545bf4ef7978a00b40158007065e387424f84910ce2022c0c3806d028a3bb40a38ef71156228c29d89c719f93bde5e28ba50cfe1f843ef87ab12be14ec77acbc30d713b7628488d908a22ac276ac5031dba3b52779c70311553bb677688ba9de3091c777c6e70cc53bb645c8837114e2e1c51f884c9d0b0b047424eeb85820a02774c8a5106a212c0c8c25103213b9e45a870311512f1628a8bc49dcb061c0a24edd8a9e14ac76e4ee3828a15d40c3419b83363b86016802b06a93b7e4e385369dab0ca44a54c3b8dd61aa248cc8b3117622b462f88a48337098c2848ed5033619e448c85091daa066c33c8263000e324c17482dd0176132433b83ef08aa04e46a886d50afa30ea76aced507de39f276ac4cd05ba1aba0cdc2631daa14ac2a78edf19260e741cf82e905ba02ec2c381450046066c1024edf9daa153c29585091dbb098c0168edd0aea061c0a282e909953b7600583a10842132276dc6c50ced3b661588ed784a2238a4bbc25112ed3b5676a82dd19253b5628486ed0b0215fc6ec850904c6324c1cc82e901761324011845502b21b54102867103360512767cecf10913b4e45988ad114a3b461588d1e9d9f211c42288431d9b0a9468f4ecb817603941794ec98176132c763c507005d3b1601183f71719387e6a18e1e9d8702945a080189d83054415681929d7f27cc6c64ebd8946128422b8d6a8c2f185c2b14d078642341a672c25d19c93aee6498aff099d3ae669282869d6f139460786a90bc225fc06d80e51d6b324c2678aff09293ace331865d043a07cc2b782469d6300a401586349d5f15bc2434ead9a4a19da755c67505093aa645e806d092210b43288c8b1d4f05941444be1810e00ba5ddc0a917750aee15d8be09d4b1b843904ea3810a0132556c5b919d9103655685b708191c7e38f82d29d430c0c5954e9f89262d440384b2d82862cb274ec2210cc524a622d810f12513a6e39d870e9d330ffc0ea4e9784762be274ac39f091d3a4e4348871144621aa69fc16b1a7e1562747c13d026e06c230dc25f0019186630d86188d4f1a9c7474e9180d20a0a747c28300d226c261dc02d0056008c06383fd183e092c2fc8204983f19643278204968b124424780e51689157626584c901760fdc01141298676157428f812883d70c343b987f51006307c1af88d3141e07ac10780d318753a3633d849c965f0c745974721940e1c844734e8b8aee2bc2473c6ab0d5213b46454129861a0a6412886b91006200440387570ec225ec383828d051e283c4698cdf04e204a406a841d11cd07660fb81d89d1305742ab47038c261c0c5164e8785ee3a160ad82809d071ab439086a898970cc462541cf839e00ba461c51d11853a061798107018d39fe31a86dc9cfb1abc73dc31f1cf30c740114e778d5a1aa418f897e9ceb00ac5ba4e738dc239c4503831d0ca139c63708d2a9cdf0a0453a82869ad307c46b441e783da079a736c1c705d938be1748e2e9cd70a5c1428ba49cd31894733c627005d3996312802e9a0b0184248447785e60bb40838d0488eb11d423b88cc9cc7176c2d74e6189ce138c0114e5f80da038c2484e5d84a60ac44614d638a2e358a0b9c1ff02e5396e64586ab1cb308041434e57885e10c424a448782d2121c2ab842f1a7d395619d88b49ca7250c46f8a250cd60a42728c52b0309393e19d828e9c9b19c47154c4b854a312c33f4e4b94f6243c1474e49991a0a140ff80e90655391e1018201051133ae6758cb89c8b19d433889191c8714a40064e4191ba16b271fc02311ea0fcc2644e3d991617ac57b4e3b88aa38e6268895909922cd606e8de68f6312843adc0410115)) (q (ReplayFast.packedGroup 6 0x2d247cc8f950a823c940cd8fb3073a3e7c1ab810b0776127a7d9c9fb07963cac1ab4b499f323e542a0819b1f662d226f9cdf310953ece26086d30b553ebe15488e29a4719dc5b98d2296933e647ca85411e4a066c33e867708fa3e1c73084a1021601245a4800c88fb00241ff847c9f0f3e1c4fd4f639f5e3d8c34a4f999f3214141a84fa189f234947d54f9983363e647d04fb190f633f44414faf92463eb64238aa110893eae07380e9050d3e867ca819b1f563eb4273839d1f3e0eec7d04f9f80563e7a7d6c19b1f56139c7ca839d0a823cdc5588c37153a2b542684fab833627ec1e58ab11f5613ac7d04fab885a13e406e849f021613441ab802d15fd3ea60a2800c96930724017852f16913e6e17c8f9a9f4f013400648e190be22dc47088349f4b1d0c42b4bf38ec2267c33f885d17e620ca7d1c67d0a0a12727cacf9506a13a761168e9c9f433e7424f8aff02163e7e01683569f3b127c6f384d09f2b14147ca4f9b90be22cc5db88348f4726dc34a87eb0fea1dc43d6853710ae22843d1882c9f2b066c7ca8f9980120dcc23e4f95833610b41d18f8787962ac23f5c9b70fd53cde015810715fe134278fca5510852d766458ac4831f13ec1978b5d114a22b445d89190a2e15ec41a87031dba063c78f4b5d89f6134c19784f901ce038c77a8f1d1dba2d7414b857b014a202223ec47d09a13bd65e286950fea1fbc3d6895f1e2e14dc77a47eb8f5625ec34a8a1a88fb037408380c483371fac0cd85411e4a11f44c98f949e2b350c143419b88fa3cdc0cd835488fb14147ca419b9e2a3cdc23e87eb033608b47928f871f1219c438c83cb1a0a12447cbc75b09453e5623e87eb03363e4e6b68f9191fe00327c7c6cf0ced3c5623e87eb03360ca478a8d5509923e1c7c48f8d88b600ba7c5c5770c6d3e262d782e9099d3e1e11688c1001911f63f5847d0a823c947c3810f0a0a0d5a7c3c7eb08fa15047928f359e6a2d2e5a5802e9f0b3dbc7c283a088fb11f479b83570fd63cdc23e88db005d35767a184ca88fb066c3f58f87045a3c947c188c108fa19c400683cb1aba1242489c67f04a6244a79dc8a311723cec45b4f8786523c547c1802f09922e2c22d8d57004238c27c2c02103a93e0e1168ba11c613e0675d8f65818600327afcf191e97296467e47eb83361fac2a78f4b1eca3d7c7a48f7f91fe3d642644f65805a08941108aff1aaa133c00682dd01760e547b24f7d805e114c6aa4ea190ba22ac45b88b11d4221225b4cd0516d13d5e45c8f570cfd29de1308a769ef722747bcc6bb1eef200c52b8f689eeb22b456f88349ee7210444e86bb1006267c52a88989a9335244114f7190ba22e45cc88329edf10841b983a09edb182c42d4f6b8fc21f7c4bd895f0d72218445788b51d4221327b4c897112a3c644154f4b9e960d427b3c85d1092094c1694f65840a008a7b1c8590b72216a7b0c8af0b7222d27a5c5051e953d7e0158aff1e29294e1298a529ebb0bfc4304f5b9106207c25588b89e97132c264810715fe3d1e016834e8fd71fac7a5819b1d76030c7ac82dd0d5e0b9c79b8f4706aa33540168221001a0e3c1ba8f4d1b0a1b9c331857e9e8f0d2c7a34f5986e600326facdf510713d5e14f884c9eab12447878eba9ea7184c4564f5190b2215c42e8d1f10b53d3e15f82829e9b0f44213846c9e971fac75d81071e873c3c24847eb8fd63d0a7a4c503005d3d1e46c802e9e3305f447647eb8fd60ca40cd832f045a0d2c11084cf0992030c16e82e7001a1abc1ba8edf06fe3bfc3318f450dcd3b7678c8f170d76200c4cf867f1db93d1634086768fd71fac7a1c3291e2a252c0174f239a161aba3f5c3290fd6132479183509e83036c6f34f238d961aa23f5c329099e13243f58505065e0dfc77f4f1b91723c8c4264f0f80863c3a77fc4fb1dfd1fae01487eb044208b476f86630af615dc3658f1a9dff2f1444e86bb10061eb450d8b5d1dfd286e45288ad143622ca79fcb5d0d2d2e1e45d8b871e2e231465c4f3b86ce22c278bcb7f11753c4e42f884b0f4e20d23f5c3a5075200243f54edf87a2109c1d44e85884e198a5adc01f00420caa494c3cb06e20e920cdc19b1e6e00bc5ad898b1e2624a24c5c52b0a9e3c5a494cb5b033624a479b802f06963aec16e86af15fe132427d80bb04c60884112822d065e0dfc4c58e851abf2f1479d85791abe229445d88ad11661aec2db8ede9abf2d746af86bb100620043d6897b0a6e1a5c79ec30d1085357e453884d116a357c5bf4f3b9dd21e0435d8f3110061eb477e4781914e213441b8b870f013a160058f391e763a142c183990046057c1024f3b8aee198c21383a29e731a1c3408b6293172d6c75d82dd0d5e066c57f84c909f63cdc017834b065e0dfc78e898b158e22ea4c5c2a515963c643ef898b16fd2d6e0cd8f3716b600ba79bc10f1e6b041c2654f338dd21a32791c8a7115e3b4445a49b796ba26dc4524b5b96b63c4e2978f2496b700a449480071e263aea494c19b00162d6c494852b0a9e246c78b802f0182043c2668aff07ee074c1d085ad0ada18da78bc26304523b360e6814492532d6c0cd800b065e0dfc1d38329074a109c1c583d50992043c017834b125215f42bb8ecd1e0713ec5e289431e621aec40187ad0a6e2d744dbc8ad0b6e22ca494c10f005e08841a589b71252) (ReplayFast.packedGroup 6 0x19fc78e87e10f563e3a1abc9cf09f60d5c1bf8b6907aa15ec7e58fd9113a39ac7e38f290cfe353403682971c921f4c30d4fd986fe13ec7e589f9074e0ca444e801f099e39ac7e38b811bce19fc021829701412da61bf871907460e9444e801f085a38d45c08b691cd53f2e44e8e6b1f8e202433f4fc78fc21f7c3d5895f1f4a1aec7c7c3411f1d3c5e45388af11763c5c4628a109f4b217c78188ac9f1f215c5be88589f1b13244d483289f170cd442b49cf86ae3764796857b11c22f141bf8f010ce626a4269848d03361fd43f787ad14ae267c4af8f171a92273c5e188d69e5b1c641d1842d09913c7619a885e9e07184c46b4ef5866a2162735c85d06823c725a1c1511095274627289f891c3217c45b883505520cc447049cf96fa14ec45581471cd619fa4d4c4c91aba250e0158afe8d931964117435786ae192e1e58fa286af1c641d183a50b0a007c213842d1c6a236465f84c9018a00bc31582430cc61b0c5aa419b9f4a1a645088440831f066c2168357031e192c1b9837513523cdc4a1854f0ad615cc36489cf06aa088416c8d84939f134c19788f5004602ec07384d11e2a227427d86bb1006200452b897b1f723dd24a1c3570c9626a479b837506e20dcc0c7819b085a0dfc4a1848d09ca39841c789d10d92262c37485831686068c4e74b43865e3c547328d5f05ba13ec26849d18336250c7308357031e192c1ba89a91e6e0dc44c5857904423f2c7a2865b05b1250e1ab864b13523cdc1ba8373031e066c216837f075215dc2be86c913a2134c1978b43128626dc5e28ef50fd61ed47ba4b43863a0d543558e650cb63d124e8c32f11ea008c05d8f0309a11b2679686791fb1192e0c78357033610b4238864b13a215042a7857318c239843648fb693a3192c0cd842d031e11c41ab8c67074e0e8c73083d103962d0c7db852f13a2130474649d18b5e08b47c5845b13a200325a1c34b069a2d0c017464b831e0d5c32585411c4a36124c5cf491d191b261a5867904960b6433b464b833610b40c7847106ae134c1bf83a7074612342728e610afa26dc4c586c90c963ba41f18f738d2a2b865e287f50fee1eb43e08537113e2e0c450498b84ba350c78a828302be1a143ba46c9936e0cbc77a8ee88c970d2c33c824b0c96196c57086768cb709747e3464b85b219dc29881c71236081428482dd09a111c62b585770745063e1ab819b085a262c1b9837113523cdc0c7854f0722196c47a831d181e3994017864b08e21bac79686c908b9192e4c5835713523cdc0c7854f0336196c47a831d1cca00bc1b883730a06192a32dc98b031e0e5c2a7835713523cdc1b9819b085a196a732c2250442081232dc32f09f202ec07384d11e2a13ec7968f728c97134417482dd040a196c3254a9b89a2037427c418f86ae262c4d48e651536063a4d4c37506e616c479288c105d213440878f8c831f066c732898b06e20d5c0c78fa311ea0c7437586aa831f0d5c4c58f37033610b41d483d51dbe39941ba837106e6134c197837f136e063c7c78bc51dea1fac45989a911753e3e26882e7069600bc7c7845c831f063c796c34b0a1200ba732c98b06ea0dcc1ab819b1cca39847df8f2c9fb3134417386769fa70a7c4214f2d833639944c5837109ca3cdc7d186e71f960d52732c98b06ea0dcc1ab819b1cca23d47968fbf839616c2796ce6506ae066c47a842d075215ec76f898b06e20dcc1bf831d1e5a3efc1978225044208140a38fd31faf228c45c88ab1bfe20ca7e9cbc5113a3cc429d87af0fce3f266c4882a9ccb39946ec464b983e081474e864b1f7b11740174e6586ae262c1b983711dbe3cb40cd842d07520f541ba837f021e063c7928e6511813cb61a5834d005e1424314845c93170d5c0cd842d1e5a12347308fbd1f923f347e98541073a3edc650854f0a820d5c0cd842d005a08844c5800d05b2030c0268a9f093619da7e9c19b1e5a3ef42168fc91f9a12341ab837f18ce139473084d3065e3f447e98fb70ce23f5a54bc8a7116a2a5c45d4fd79cc23efc1168ba1098212727e9c9b71e3a3b3c77a8ed29f9b15bc2bd83a29f933f247968fcd1fa53f561aa8f37821e3cda7e9cfc90b013f4612e8d431e2a07d40af8fcf9eca0bca7e6c39d0b0d3b5e76b882e9e4321341288f209f93066c79684e51f920e747de86e71f9632867df8ca106a93f2e0168f4d1d393bf63d58efc9f93066c21683a307a2319c7de8f2d09ca1b9c74e8fbe9f8f098c0b84fc58cea14bc7d34fc387fa00ba7dfc3550216043c24f4fbd83363cb42728357069a3ef47df856f0dda3f062828fa3125e2aba7dfc35703363cb41a68fbd073a00642738119091a10b42a78f15059202945b54fbd83363eee2168f9998ce3e8a5a1c5090c5a2d0a78ac25d1e293cb60cd835713f227ec2a0854f079615d42b68f991e593ede79281cb0b5a16c41fe86369f2b3e5445b4f2d9f6e3eec7928fb31e5a0ff42d882e909a13eee1978fbb1ebf22e445588331ebe22c27ddcba70fce24347b44fb9941e3eb27dbc42d04ba3eac27c8fb58dd625027cfc8f5063a303a7cccb8b03353e564558833116221247c3c5b90c0e33b216cc2e505b208125c5c5051f0d0d5e0cd8f950a823e647928357001611f45c58b49821e00ba1abcb491f323e542a08f251f3e043c1ab4fb3898216ac22d86369f3f)))) (q (q (q (ReplayFast.packedGroup 6 0x22d462588ba9edb379c2654f41916a22e44578f07106d399e60a89b29c43216c07688469beb216407688449a1f011c0064aed9c42211a4aec95d1a91252e19888609277381c35b41cf9482216a032c94b010615040e7893b00c9252e0418541039e0e7c032856f0ada153c4a58f8d2035252e0148187188233dc1dd85a7203602fc082800d1a1e051249dccf71cce1244576802e839f020c032856d0a823dbc7c285ab0b62189462081ce899b0bfc42a4065a00e24ec041854f0a82252c2c384cd073e33dc80e83bb00ca19cc6928df50092128a6fac267005e050409e86c90446081480f8131004501967d4802f09222a5c0328aed0046169c111820499ef0ff467b4bb984ae0aa45dc494b9bea0ff44a54df5a00e020c1cd8575203a24ec2a785411e8213ec8128f5d05fe3db46fa50259a4a0a0414382cd00d2017c011802f038a351a7a0c39b203a0f2c2a7854109963c0424f8673008e3ea26aec1cf1a8d33d61fe8cf49927357478744cd9ede0e847c285ab0b622a5c00f8007099a00ac31b493b864e2d6c80380830a9e15047a083a11a4a0c9c5ad901d1276342c6498fa89e830c9c5ad900705ee020c2a78541079615d480e8f41204e349428184fb064e19dc7d4849b005e2a5c263804d01ca017c195902503ee2b4a813c85d10662edc4585025901226cc44e4f4189963d0424f501d8056357480dc50709953ea66a381cf0019351e2d68d471f51401e0418541200e1abc80e901b2046036c56a8a9ca047132c267850915fd4076282901ca0430b4407b80b0a03b236c04190070d5e1aa42a084cb0992036c2108de7004607dc72086c11e02407280fc017059606b20dfc2d505a6084c0df500f816a008a803d00f0a16132c04181050056401c1ce901d8776256280dc50b00562bfc2644cbf8a1600ac65f84cb08422bfc3118f8ca03300bc05c9017a006008a807c67d201e063c37690158a0a1b62807d007202a236c7a680830a9e150431185ad202e403c26586c31d65403e31186c92016403c5c95017a02a188c0c78b12a02b3d54803461b8c360b22809cf0b115940464768894a01f400c017500b81720032366c6cd0991401e282867d09923c047b741db9d360552041c1db13a2020c35490070dd53e5e16687c6899b03140e7845b09992bb654b83f70d9216b40e28fd8952f16ac11385b083b72bb4283808303b615fc5769007152e3cea703c60b16f2216a54bc503005e0f2c7ef839909f60dfc70384911cc213040e28ba10b62181428982a50cfe26cc3f087ab152d381e281802f1c0e3e5c27d81c50b5a1814152867f0fc21eac4d988a70a2a2a5a703cf97004601ac03780651c0d3e5e338852f1e51381e027802f1c0e19cc7cb4e0786ae00343648b91028e0a9456587e1136a09cc4258e0710853f7e4fc83a70652007c01084cf1bce2e040038fdf03a93f863178ba096eb060c0a24aed8106076c7f090071e7615fc6ec839907960dfc5ba84d3091a398424e86710ce6402c576889aa01b05640a24aed91262bb43f08acaa017059414382f703ee2b2c2d687e10fbe18144bd895f0d32402642f88d711753e3e08c809c9abb00a431b8f8c96eb13241fe84911aba2dd47c7500781064016325857e95db1eac4bd8aed10b6248c42350038c5e07142d65001817e00327fdcebf11493dce4628dbc83b7020c4db837f03b63fec269842d13f2139c78b8c67178a30543f588010d6e13ec7ce83e31ee63e927fdc9a91ff53ffe0b282809ffb0a6476741a38506068c1434ffb83b60dfc19484c91ff313ec7fbc9191feb22744498fbb86ce225a0edcfbb03b63fce4948fa2935326a475d8e4909213fc622a8afe9fdf07dc1434fe1810616020edc9a91d7612442858f0e8107020c4e881db1f9a15ec21083a51f873f2c10441db83b616141e5808313a2360c35786491fc20e641048c8b01ca0c9460581f71f8639027f0c9d11fc13fb646b834117e6200a7f5c08900993f9e18182d49f8f0aa44d94fc38ce23ca6251891580820032364c52f039e16b2041c6c903b60dfc794842d13f2123473083a31f9a0f447e180291f8e18147f384c50b46169c48a8d231fd219cc006804d0f8e020c1664fe984be057c7724fe79fca003405f84d109f604346fa826100993f9629781c90b613f1e7e186e71f1a198c0f981fb03fa16b433a8fc5050e01ec17f8fc710b93f0e3738e690cc607cc1208fc30b5d3ca67948fcd0af610841d28fe39f9612427c6c0b5017e3e32794c58507963ca462083290922141c26580d91fbb379c24f4f2983b639a40ed85850796063c7f0839909223f2c1fe8fdd0a5e16a4794802f030a008c120822e9fc30e9c194801f099e16ac6f38fdf8ce2128a6fac2ff10ba2ea4430491585fe217442b8df5174a19fc48a89549fbb16b40e78fd91fb707140174fd99bfa008a7c6cf8d00453f2e2648e49099d3f1e1ab8ba5174e1f843ef87ab11be289c42b8df512a93e3e265863100863e36605800c96d30a945b44f29803e0e9c2488dfd80ca00325b4c33111c51b2632585051e590d5e1288dfc83b70d5c4e88f8d16d23c741d380210652133c00f8b81000e076c2bd818f030a0424281802f0d5219243644f1d9d760824724c1091e1d2da61ab89d11f1a1c641d183a5099e007c5c089cf808608223e9c7d3052e0a245d247d39dba) (ReplayFast.packedGroup 6 0x194041818f1a9a1244037806712520e645b5492984ba1e8e6a180230f460bb2041c065031e020c21689f913f6350c54280c313a1020e032818f010635546d7837f19260e9c1d2801f125215dc2be800d07163be417b903f978a26dc44985370f5e1eac3fb87cd1e7e20d445988ad2073181c5224ef984ba0bb409a8a4a95f325ec79f4929992601946d783a5031e020c6aa825d06fe24a42bd800d07162be42648c4109f6140c01781cd05da0bdc77c8ff3112a3f1c519ca3316f93f1e45b88350c263f1a7f9c8a3105a2f0c7e34eff805e3b345c8821f0cc52be66498ff29253324c0328daf1252063c0418d5504ba0dfc2c0800d071626dc7d184f50992310427d8503123200bc0e68183045e0bb4118889d05ee305457c8efea053366c3865027904e37fc43d4efb86763bea77ccef911712be657c8e549927019412e85411b0a324a778c8bb116a20dc4578f611d2f181c74b4ecd9d9a00ba649c54f0a8201940c780831aaa36bc12e8c930ada15bc1d08021084e40a481a84c90a063bc431c8b9100193bc63738eb31de2198c813800ca06b355469150298ada063c80d5027843e05127e1c6231d89324e032818f010635546498d23113a305444c8fb589923e2e27d8df5854a26ca691c38b001934662d58a970c6d324e032818f010635544e8901a97172204253887091db2cac3fa8a5711d927462a7825d0736350c78a82ed150a18c43d1c1c70019020e12e84210652350c2a782ed150a3c540618631038e3d62032c37f00ca2e2c55687a313a21aa435786e505ee020c32383a30afa346417f88570322208a041c7a3155a27443578c8b08423f0c3d18aad13a2019435783231916108404186a90d0e0e942be8f451f96409c7554a299f163cc23d4c2ff1bea388442b88231072182420647a380ca1ea455687a30aee11c421687191fc51e8e3d48aad206a01942be8b8b155a3c445c580650afa1ea4556837f176e324c269848d1cc2348c80e8a29178a1e8a514c57d176e40741bf8fb51451407645288b3106a3f7e3058d869a4719cc342901d03fe0a0a514cbb713c220044bd8d230a26224c5058a2899271ea42488c9320853ed627d8f0099271ea40328491079619ec5b98f28976f40fc45d47a9955a2e2c03283a50aee15f47888065155a0e942be8577074e007c494832913f22e2c3d486710992133c7ef8b5517011ea61bf83290042007c5ad8fb5028e05bc09a85b1150e40a43d44aad971601942a0856b0ae615c400c8aad2072139475b86af073e3d1434382f71916093c248904301ca011467b8023192a00340388c930146302c265807b1a322edc30284fb208a208c0be86bf0676296c68e504591ae200c81bc7611bf12ede43088b5176e20da556c0650a9e15045c59039155a123481b856b0ae637cc7ae80ed1046217c42d860b19a227d281bcead203b19cc34282849eab29844104aad9eaa40e41cf80650ae215cc2b5854117164074556903711752ab681f8aad01da0bf44238bb71041410e7e58ebb15fe40f60158f0e955b208c430885b107221643058aaca03b33dc1dd867b0922407425186770dd2280404b868c9eab40e4032856b0a822e2c81e904118823d52820ca9719ee299a81ec0650a8240e481e8aff00563d5281fc861116a1df441b503d8cf6348a81dcb73001940e6032854f0a8231842b88f6f13f6150400f80831b093ed60418fcb050d2e2e5c58fb50c9640d26d2cda5107140d638c83a3085a3f8a816c77d1059409e09c87c69f6b01940c7857120352e2e7f980650ae219e42a089fb1ede153c630801f010619da525c28705020b0c0394083899e310456a40658106019452584e513f615d42b68b8b1f69402603d849e9f6b3ed42664c018e0e2f32525cb8b00ca134c041854f149615b42b789fb091a300442e8833116e1d0c3fa87610781380670087429803134c60090269f431f844bd90069803134c6928287050a0bdc14b867f0fc225ec34c88e094972e2c0328a4b117222c430588b710ba134c502ca050e85292e5c5806509a6020c2a785411f4227ec2468e6114962b2c3f087df12f6257c803885f180222ea525cf851a4a0a1c0fb8acb133e40b43fa88030b5a292c30290089f43153c1ce857509a63e84813cba50cfe1f844bd90071e193e862168fa09717063c032808317160e7480d43c182fa0f0230dc2610c35406e33e8fa3162611641dd50078d322f4e17e830d1071110634c8695088216e4514c74310b525765e988d680cb226480390270106019435486af14520e7c64586eb0ade25724d5c9ab11ad28a680d8f6f0dd615bc514889c85772e94710867f0fd21c1c15d903510450aee0768821066a0aea81ac33b0575409e041900700ca1aa4813856f0dd5409e35486af2036153c2a085870c922dbc2d68f6f03ee2e4c0728208a03715b43754065a00e020c032901b0ada15bc81a889d204e2f4281bcf7514b23e92813d02712bb0bfc4ae8ba6a06b020c80d856f0ada0194803889d206a2f4642e88ab1066184c5e88adea06b22747b78a29945240ce5dc8f050e052ee642c8bb9105d40c678188549deb1aec3098ef4a0370194803901aa05f115c1dd502d982a1f7c4af902b8d7240a61a08854a04f35345b54f859f0a22e2812c5b90c81406e44e8fa9982a267444c41cf96f2073c42c4f8590c2)) (q (ReplayFast.packedGroup 6 0xdfc2c28503005e090c34082ed05ee350c63c8b7f084e0e4c33186050d6e20044bd8e93185e129c43c8a331101065e09d8373099e31041ba82e309360dfc0cb857b113a13ec5918efa832f04ec1b984cf18820dd4171849b09f6065c17b837f0f49065e1bf849b113a161405d84fb031e065c01184270a0600bc12186090cc5065e27d8245089a00bc0e1819704091136226845b0cc51e965bf8c79054a0cec76e46818386089c7428022832f065c11786098c0a37d477d449b817613ec004854f07220e5c2b783950032008c281802f038609041028d4305c201dc6ae8f4d112a040c331849b013a18147ad8ba90d6e3f1c4248cd110650b8e6208cf7152e00ba09dc13b00ca020c1bf87a516ae0bdc30484c909963dfc534891f07c6108457f82e3063a07fc238802d0d023cb44db857d15c23ba2340c5410ae63b92304cb5705ee1e9409d80650106063c27d8bd91aaa133c62082e105c6288435486df0d021b947a28d5d001a04fc27a8503005e08bc118889d112a305435b88070e0e321430485b7112532164238e5505320d72510c06516ae1e945ec84cf05c60b8405d8c410276020c0c7904b190a19e4284802f1aba288409f8d471cda2d341d34e6d978a26dc17b837f1cda15f41cc802303fa08bc77486051e7e1fd43d68a570a6e29844164e6d969a0e8a6aec5410ced351e33c86e316053216032813b16ae1e945ec84cf05c20bdc27d837f190a351c50dcbc516fe305435b880310021eb44bd8f3f1435351e2a08d84990b1e94032808302762d5c5ec84cf01762d342384b578f4a01940c78b571efe29a41318e6c96af2f64620904904c63b4a3d2c06516ae1e9447f84c90996157448f80c103fe0ff4006852f1ab91e965ab8065031e3bcc3d2831f063a3bb401147a596ae063c0328ef3209232140c780651de6020c2638ad70652124482280e50f4a19da642c18f00ca3bcc09d80830a8215c46428f6f208a131c17a89d903961e940728c7c96af01940c78b1f16ae3e42175c2eb0b612d5e0c78065163e351c8244a6b8b620bac33b413b827601940c78a6b1de63bdc7788b569def063c032813b14d63bcc824813b031e01945358d471de70e2c26386849de3412456bc675098e2b5a776c42120912c7e1318b1e96af32142108c85098e1a1482282f50396074401180e5001a2d5c7be4ec99c4a0bba6a3c4c7208a0bba642c4cf05c616c25c9cd19098e2e4c342c2630d092e4e67b90470ce60bd40e581d11d92008a5abc10d00992cde28582650186334c7be4a6b827601940c784c9099615741fe81cb14d638941764a6b8396030447f891f03fe2d5c6a34919848e198a09dc9191f022e4c032818f166e2f642678c41027629ac2bd83a50d5e321417186490cb23d2465fc183045d29ae09d8b37197e2e4c04186af09f60dfc17b889d1dda2124455883314d6228a776cba70fc21eac5e28ba91fe6380c29d81511d9b184c417413b80ca2cdc5ec8c411f02098c0c78ed3123204ec7e680210106019459b8bd9209a133a5bfc8a7115e28cc45d413b997e2e4c0418065166e2f646208f8104c6063c5bf82ed02761e640a18ecc96ff2f1477684fb06fe0bdc7f98b23115628cc45b4b37923232fc0328f8104c62e4c5e28083031e0dfc7968a690af6071c17682f7063a261c7764b23974e1f843d58bc51fe63bdc591853a930f27e47748a33130d2466032818f01062e4c7c08cbf166e2f646208c3b09f6098c1bf891916fe3cfc17b8ed385da07347a44b7f8fea1fbc3d6895f16fe3b3e60a86b6966f098c1bf8a69038e0bb417b831d1e763b3c7fe8b36997f3e045c98065031e408c0608cbf1da615ec38c88d9005e18ac0e68183048608ba769cb930c96161265fcb93200931e645588b71466228a59bc9b7166e3b4a570cae11e7d2e4e03280830a82153c7c0800704c631e42b7856d003232fc77886af063a0c7c5c98a6902063dbc03b84cf05c605140ba84fb059202947ad8ef315832b045d34ef18a82153c7c08c790ade32fc0328ef117b2310413185031e9a1b9c77f504d81760cb265fc06504c619dc65f8ef10a121b0c7cacf4d1dfd3bc613184c914d22bfc0e3802d1dc931e60328f810106063c8268c3b0a82098c2a78ef113f629a45ec8c4118f23b362818ecc98f3060c7a44a698992132c21080bb004527ee13181c71df20bb40ba82f711da0a944fd867f1dce1f9c3ef890d12be29a463c49fb854a19fc3f087e70fbe267c4bd890d12be27ec60a89f493f7213445788bb13f63c2a778c54104c6153c2c3839b209e13ec5ec84cf0176008c0e382ed05ee3bc460a8ba91f29413e13184c909962bfc05d802d0046061c77c504d80ca15047c08263153923b645588b111da22da7c0cf8100c9412e5ec90499aaa0032823c677208b09940064f31804636ae18e86ae930f22ac44f88451b5620ba304ca410c12261a77cc1c70289324e453883703222132535c151055a184c1e38a6a9687065c1174b23968620d24fdc9fb0f4622d24fdc6b503d524a63de85928f470c34595468583a60bd2041c065031e09740418685085a12347308d4316463c52342c0830922353403289290d0a063c3d1871907463cb471a867b0a060eec64084a293f30cec79847a380ce01bc12e83990f451a1612e85410a9e0e7c33b86851a8927461cf8f149253) (ReplayFast.packedGroup 6 0x153c03281cf027610b42b68f6f07420dc426880dd0182008c1e3831d181e195c324891d183d0f1e032813b085a15b47b781cf1535065e0be88268107283c42240658106073c09d842d130e020c09d8e61039e063c1cb8065078e030c33d8196930f319c746465b9e2a09740fa865a810704ec2168083130e3e62523c33110bd27ee31188c0930f020c0c7839d072e406a3c0ce530fdd0f4628e8564810704ec73081cf085a063c3c0808318ce15fc2c083d1071e01944c384f5078e030c26280c1093a003422e86710ce600bc0e381832019261e73088ed0cea14bc7b2878e81071e0409d84e51cc2073c0c785410a9e0e5c032808311da27ec7b283c691db3efc2628b868f0304ec2728e6109ce073c21684d306fe1e04633849d0ce223b41b98f9d1f7e3c5c77d8acb0fbe257c50b889492db285c456491d83863ef2476c1cf027610b43c08c67093a19cc33884e51cc2134c0c7837f00ca020c7e68d39018613140068fbf038e3c5c17682f7130d1e0609d84e51cc2073c216818f0a82153c1ce856f072e019423884d1018603045f38673001a071c0a281870dce00b47ca4471898a30dc69c849c878f13444d4878f04ca3d62113c1f70b61073e113813b0986130427d842d031e0dfc1e385050a06141c23881cf0ae215f46ab802f1a321e043d487eb0f522f1460a8a2913c2200c3d68a570a6e36342db87a582fa20ba3c0c781088223d23c0c4d309f203a43c041cf88e2141c2818505044e19ec1e3813b0986130427d842d031e0ea42a08573005e34643d288f50882073a3f5c837115e218478c890f07811ea6418817d1dcd1e962b981cf113a134c76788031002295c4bd8f75141e2d0a238c13b0986063c7308471071e2e1c0324471827613941138505078e130421684d306fe1e946338d5116ae2a5c44e8bc509f611c23d2c13b1cc2089c33d84c3031e35741cb8065135241123c0c893136e2f1429b87af0fee0bbc12e903f1dd20c347d646818f523d72238cecf0fd620021e3c2270276130c260842d09a6063c1bf856b0aee15e42388c671aa20ea400c80090016139c2468e6109ca1e9433d850713162e7c33b8a97078e099c0458103148d0f1e0e1825d1dd20bc43c082f713f21a6451986810fea20bc14d8151078d1e96371896c87ab226c7008854844f30bc2828ba9044e1e941bf83d50fa713ec44e8893112e317c44a43d587220e3648f8898844f30bc1ea818f0276130c11388f516fe11043d2842d0fa60ea42bd8fd709f62274566838c8fa72264113856f185e063c09d84c311ea2dfc22084fb20660f5444e4441863a24721eac13b044e23d4284850b0dc23d34017862b1c29089e3d28c2f0276130c27d842d09a6063c27c80e9044e141444e83d5113a3b3c400897b0882226a1eaca8510820a647338898844f04ec21687a509f203a407180e7003a30bc5d483710016002426184fb09a6063c1bf85050a0e089c1d48f1707aa15ec0b787d309a634e454284a301163ba4052829711da22ac4518613150123b65d389b30fc23bf45e142278a063d34617850516fe04ec21687a509f203a426184fb031e15bc476850505e208741138eee8f4b1e9409d84e517520e5c617837109f6134c7d1889d071a20044bd819b11351e960c7813b098639842728ba9072e30bc1b884fb06fe3e8c5bf81c305e20bdc3d24c2f97520dd409d84c1152e2dfa5d4c13b031e019421684c31a722ea41d38be79c4a35725d4c4c31cc22e1e4d490450f1d26a613181c705e9065e7118d5c827704ec004837306ea065c5c089a909912e0635786a9099e31047a282e11a15073e44e81cf1006295c6a483411ef52dfe2818ec696af141c4c549a98a0a26a25a1caa3108126a609d8373135213ec1ba82e3032e0dfc7fb85731647227450dcf7713c125b633c896c935304ec1b989a9032e002450d496d8a12142c4b686d6943715dc2b58fe30752007c62a49a9832e26a437286a89353065c2b5813b06e631044d484cf06ea0b8c27d837106fe227433d84a31902286c12e8f4513dd286e19d8d5e935314246a3802e832f04ec1b984c902760dcc00481971352133c6208f22923f247c43b49a98a0a04ec1b9819706ea0b8c1bf8a1b1ff204ec0cb837306ea0b8c50d84cf00122e0400e8c411a163f2c27d800b06fe26a42bd8b2302de1f4e3e98e6a935304ec0cb837306ea0b8c26780091702286c00f89a907512c8e5c388609437286c27d889d113230546fa4a1b89f615bc476c89d206622621c6cef50d6d065e09d8373099e02ec0cb88ed1882063c50d8509005e39c42bf8581071a008c18e823f0d621b1c3044ae1907a05444134a218d5e0e4c73c4a1b913213ec564889c91db0e5479841978a0a065a24dc49b183d196e6a182ec8937196c1764197832e04ec1b9837505c6133c05d8c4109f6063c1bf88ed0afe0e3450d802305ee288412e849b05d9288679d8bc5136e28844018ecf1e3528863d6899f0a6e3c7a476c13b06e60dd4171819709ea133c05d8c4109f6063c1c883950b0e140c011802f047e18240e1822f05ee05d447682a517ce22720cbc6e7032d247e25388668d03210c4258a33108918260e18b430409126e0e18f48832f04ec1b984cf18820dd4171849b0176063c0cb825d0c120e340118d4305da070c0f9844d005d182612e84fb031e))) (q (q (ReplayFast.packedGroup 6 0x134c33f87e112f61a5444d438d88e20ea41f7854b0a7e0e342ba896114523d7a4b0c9610bfe10942188f41182a3ed24b0c25d004234fc18b81f9052e0bb41978f410cfe2584556438d88e20ea41f7854b0a7e161c56085ff0862123c1c64ac184ba008469f82bf16d52ab660a86b892db1ef42c84471875211c44b684fb155a0a9433f87df12be278445d8ed9109925b6238896d155b22c445b88ab12fa2caa4b6c2a5155a19fc45d896112d92ab6152867f0fc21f7c4cf8b8512be0cec55644718fea1fbc4cf895f1eae305435c8acb14510ea61f7854d0bb215bc2b685ed0bf611c41d48f151a8a01a416643a989f616d41d48a29174a19fc56087e1117636d44264a29867622e2238c0bb08e209747d584ca88e328a42384c799cc2132a238c0bb099602ec23884d0969314ac294856d1692246c284800d018613445e3cc371f452d26338850519dd1b3e7be88fe88cf119c69183ee88cf01942ac86cf0ade0fbc3cc8b4902da098c2338bc7074202ec76d82f4978f05b43cc8bc706960b7448d82471daa18a42248662978f098c72982f488cf098c5e38466969315bc3cc83ef03fe05846148c7912362d2263ccc7911b12d263cc8505169137d62848e168f730bbc2618cee8d9f0fbc03285590d9e1ee4691c25d15391ee62b787990f7205b47308263169e2f1e76d82ec8f7315bc3cc81ff02c2348c61486c50d960d2c1a6800d0cee00bc17383f909a11b3e03285590ade0fbc5e3816b02c61b3c6a184290f7237d41a5834d048e00bc31486629beb0fbc12e82f50986359633e8cee8d9f09745d480bb0986008c33b84291aca0d2c36789189acb0bb436d862b03ad2f1e2b783ef0f322f1c0b68e61169e119e13182f305da02ec1a5891b0046091c31484670cc52f1e2b7879907de07ec0ff816118aa30a4691834b069a0034017862907f2198c2258bc69a471e640e784c316930bb43398cee87df01945a483ef0a4e15645c98b57185e3b7447688f5187a0c7c01183f7206923b629381ff1f6e23b461e4c2f8a4e15bc32487990b592d5e7cf86a887df0fbc5a48b5718752b1e0b388f518750fbe44e83ef0a8614ac2948671169215b42b78c2f158e339467ac9151d7930be5a4856d19ea30bc6d74cf587de2d242b6856f19ea13ec5604cf58a5614a40068c2f11fd0fbe44e8b4900ca15645c9856f07de2b1e455883310921966156817d15be09444878cb287df15bc0328b490ab22e4c3cc8cf502c204cc47a86a90d5e195c3248659063e008c21983ef1a460cbc16e84cb09f62b1a691c26305ea08bc060802e99eb15bc5a480650ab22e4c2b6816d03fe1abc617c4e5123d30a61328d64972736bc0b588f496933a142938c2f185233d45c98f2516912e4e67a8d1907fe13041fb8b92985301946178e851852149c76e8df51a463b7c1fb83fd03a605842d6855d004618dc7928d149beb09940618e6711fe13447db8f2507ee0ff40118df5005d3b7e032800d1dbb0ffc1be85ab08b23462742ce8511393b6645788b50c0e14747b08ed912f61e8a76cc7b50f9a1f842b0863f0cfe0f1415a88730aea20da5c2c8af0a3a3d8445a897b0f7a2a847358b8493d727ac35c4ed79cc212525f3c25d01862f9c47f4ed3876a0df2763c91509253a4e61b849c9d0b30bc7d44e7991fe39c600684cb099202ec1f980229cdb22b453d88b29cd7134c1f184c89ccf030c47f878f05de134473080e9084613e2729c0bb07410ece1d9800c9c2b01942ac41cf8f32073c0b64c2f9c2a30bc2838527196a18940174e15985e149c65a86250ade019401780c11c2a09742ac816b02c6132c26889d91cc20fdc1ff8d3909f200346fac10b1be938562938625196a00bc2ac80c10a4e1e6447485b11c2a0fdc2ae87991c2a05b4011826301d20bca70ac1ff02c241141794e038aba3806730891e9beb039c0264cb58c4e32d2312c3fd0c4a16aa617cc2f113937b612e8007018623fc0338be709c633460b58f14985f15b46688065185e357e45e8b6a985f22642b78ba70fce24346174d578f1e398267bc1ff1cc1334644c8c858ada247a63cc3f90019317e1fc802e98ab00846f64c2f90562b7c44a47b98f723aca5f3c4d10846350c5d4ca8505e608940eb4b9f8dee1d2a556c6b91c0633f40f588ac94530cbc1d4c3a9123b20d445b8ed910950ea679083a9106622ac4248cd119f90ea679082a50cfe1f7c4af86b91c0633f476b43a183fe0cb20e7c1ff05e1063e51a88aa827700bc06084d080cb063c0e78065027610b41d08b870751126e51488a6831f0e8409d842d18ce3e8c03283a1065204ec21681cf155a13ac6338f9d00ca0e84194813b085a073c55684d111ea3b7c6ab8c67031e0c747df80c10936160427a845d005e08fc304449b80ca0e84194813b085a073c55684d1018223d418e83a91dbe319c0c7857b0d56192448e849a970f19ec7804aad80ca0e840e78dd892fb0c34424464b8682252a2a0c859142e21821e3c97d15950e861d08aad06e6073c09d837109a203747ee43a1878e192c1e38065027610b41d083711f450f1e2a7854100ca073c09d842d078e31841b88e8c930f350c12e8a4a878f0f1c09d898716af23d418e8b438dd6303a4c3c1cf027610b40c78987004602ec07482ef04c609947ac84d095370ffc0064987827601942168dec878f) (ReplayFast.packedGroup 6 0x8a6bbc52f02b2098c60581450c0a35d60ba82a51d7d35be18b8245039605941024d498396302c4748b429a7f030c1328e6713060bd42838cfb83a200ba4e5c52f04c6272a67ac2651ccd242619e89088f9f1f3c44c4b4398520032462c38b1ec9053e0a788c516853316730855c991314b41ff8ed2985f3984600c06f09212fb62ee83f708d60e6427184328e871d0c42a48e39a8609742478e6103962fb42d747cf91c61f3a5fec2ff10ad1f3e3e7882a97e710e42b04bed898a0bca5e8c5db07ee11ac274843297730fdc2358432970b322c3574b6980860a1a563cd4304ba299617782ed01762b1a471ca6510560aa433f833b11c52d0e2e88d9e82f705ec30f8d8c91c714544714ad3883a14da563c1cb00452b063f487070fc225ec1888d810d312a064bd87ab0b9e33146f14a658142224a531c3f70865296611b8d6e91c713ec47149a7862a35ea49cc37f14ca0192495c1f51b6124266be8cfa91c71f7c46f87e7121a05f42b2829307564022437c3890b9e14da3e7c33b134d1e0e35b88010f7a25ec40187ad1502358c5be8a23125610640f680d7087e1e0c660477f8fc21f9c3ef87ab12f624344af8d6316fa28445118a351b3633f40f6841901ae32223b4c25107c91d76327873f80ca123a26fc7bd12f62844735892a878b184c42c42bb80ce1252050c0a1113905e639f875c814302844b08179078a137c29385e10ab20aec458860b158e20cc42e88b11686235c19a873f100e300442442bb92c2028426f85e10a4e15640bc8ac712c2028426f85e10a4e15640bc83c505751d760b588f518790aee5a182f705761cfe0ff85e10a4e058c64583f703a91c5647a86ae89bf137c44c46b584ae294c6fc80f5007623322a0c8d710b5137e0bc83c5182a137a29fc575123d137e152899b08e3235c2a043ef948a20ba1e2c0a107de25fc18f817916850e363e0880482f302844b085eb07de05e41c685270ab205ac0b188f503aa30f41fb8c8a871b0e3405085eb07de15bc5e8438d814217ac1f7856f071a2ee430982a51fd90e366a48a590a8105e605085eb07de15bc4b0853f0bd6149c2ac8c2f0d52303c0ff88f4814305e4050838d1f09064e26f84dd0e15028644c838d02f202841de857503260f14565443b80d20a221e2c7df12be2fb470386b504ae182c7d788308327216c4118ac10c161c2433f866b0fce1f7c486895f11be064a10ac43b08861f3c52b8a34814302841c6817912c2161c0b482150a4e30242ac8c9112120f145c581690a4e156456585b50fc225ec65c43c5909e129c4284215842a11c41e244ad800a1c52238c5b50ab214ac2948671182a235c401899f0cfe0a5c67a8eaa878b085460a8471115a21c44598fa51272200c52b83c5146911c610a8c1511ae20044bd869509a61186247891e842b213c25384ad10a222f440640a1871a05e405083bd0aea38841ab8ba5174e1f9c3ef890d12be237c0c980ed183a235a0c9c8230c161c240be8d75198e1adc28f856708861dfa050c17903260e3405083570a4e0d241a087df12be1ae460e8bfd0fc225ec4cf83031b7a16d43b440a1871a0d5c0bc838d10720a7c33f87e1136a216c30589b309f6161c0c9852712c2028442882150ab230242f18e6118f20ea63188494842b051c0b382731cc20852050c38d02f2216c3058839053e19fc3ef895f11be331c6ba87e70fa226cc0c984af014216d421d8500814305e414f867f0fc226d42c38527071a258476e8d770ab2051c0ae81a504e6298c006804f101a02140504193871a05e42388575095e064c1a48c1517d90d2633f829f1081064e60a885f109e216c42c88390b720a7c33f877913663dac2308349068e14020bcc38d12c215bc2b683a90a4e17640bc8861106e21cc0c98559028e05ac0b181d507ee0ffc0118d25001a02e4031804d00f622e412b817d0552021439f8011103d064e45d88610ade17642938961109a094c1818559117220dc42682b5028e1d720bcc3a90bb2149c2b6856f071a25840bc8559028e05ac0b181d507ee0ffc0118193106621bc42e800d04c202e4031804d00f6095c0be808510360044153873e832725840bc83a90bb2149c2ac816b071a058c2b6856f03aa0fdc01189090326209c253882483270aa40ea83f700460ffc0a381930682238a484c06f1dad238e0ea83f700460ffc5f988030d7613ec8058e010995064e4278823001a2b0413080b900c605f433f804d0fce1c140428193002220320bcc38d075217642b78179116e212442e82530606149c1a0876910660a6c5f947698ed2200c16886b9036e2b4a0bcc38d075217642b7896102f11f76181825305a105e65d387df12be05e429387dd11ad05e61ab8ba5174e1f844da87df11be1f9c4868527104620e40be88e305220d1c0bc87dd8c0a1f720bcc9b30ac605e42b38c7f0a3e1bcc019890904e50ea61c6856f07522da44304115822a1c325b4c8371172095c5b443a9871a15bc5e883a91f912b06154882292c3152c032453f9ee211c65d383a98fce1f7c486895f1a923c0c5dc438d87de15341c685e319220ea405d825d1a863eac59e82f287530fbc1c685e5075216d423888b1117222dc424860b117228a44b988d288e316d4152867f0fc225ec23888bb11a62132238c5b5054a11c433f87df12be278427d855c88e3)) (q (ReplayFast.packedGroup 6 0x19c429783f70b5e07445178cf319de2c46285802e945f1b2c71784d094071414006808509411cfe7c682e9069d104e272873e8143028444e411781de045a093cfcb092902860508893024e22620f0c8dd09d6063e47986ac824f35bc0c78127140607844dc82118922123c61f8eba83c302840f0857f077a35bc0c782110b6a237406588411aea295430587e10fce1eac3e8890d127a378c31f89bf02a6104c21c8a2e940713944dcc9b91272203a4dcc4ab102524e62558876842307846b782111875117e26584a1008e342a1b6c1cb185108460f08d6f09ca1bac0f388970c16049c56587df14063c9a0f3c4e91cf61aaa093c1e103ce22c409388ab0b6e3054050857f0b02004c22f8a2919f9079e0f080a10b0215fc0c7812703ce004c1b685b504210db60f086eb06da02842c0857f031e049c6b78013182a079c4208a550fbe257c46b86a909d2084473d85b710b10db60f080a10b0215fc6b7818f024e1bac35585b503ce004c108c841127229520f3c84711520ac46584127831e35bc0f0858903ce22c458882f70dd6049c4798e66824f182c28a884910ba0cd412988d7100620043ab8a570cde1d9c4dc89bf06da3d9c168803f024e084437d874d18d629e2733ce7b1c8f13a43544b1183c235bc3758b1111ba13ac3564b118d5635ba22fc803100a1eb452b87d108bd079e6ba8b1103c21bac0f386a91add36b60ff81fd035935d60f0889699830fdc73d4b3d89f62de2588c5b5014207842bf858100262b2c49cc60b0fc21f9c3d587d1121a117e31f845f0a2a182c49c8dac8f0b0be4489447191ba1aba0f3cd6f014207842bf858111ea079c238831d03fa1e1414b867f0fbe257c5de902a8f0b004c0d68bbd1ae911c60f08d6f0dd613ac59843cb8bd21db411f8e410b62115431b41e783c235bc37588f509d607fc598418f88e20f2c40d81e1116209a40508581031612bc58888ab0b6e182c28a8a29054633f44018801100a201c3d68a570f7a1f4438385370a72063c59085910c7e104c0f3843902aa33043c2873c9623078459e8d6e879702840f0857f0b02004c15f84711162182c28a8d6f167a22ac2db83cb1c8e0c6c42e88d7100620143d68a570fa22c42723c6eb0d590f2e6b784e507952cf63758e2c8fa702ec59e8d7a88e335bc0f086eb1c5a30542388f8b12dd11c67168c1509d223d464586ab03f22b2c3ef895f155a11c41978b1a879735bc0f086eb1c5a02842bf8581057e004c73384e911ea13ac723816506fe0f2c1948d450fa63e72733ce2d12de1aa4356850714a20c6c645811912423f2c0524e4780260afc27488f519160594140867504c2097c69283b3076a11bc1ec4e2d9c5a34a23cdc79b1989110e0618265088535be6b7889c9c0f391c7304d9183a605126b7c1e10142224c7dd889a97f722cc5fd885e98ff19cc58a8d24986b00e402d47d98cc61f642d74afd82de04e409a8d9e83c3078444e4a4d84c63be24b2c26305e5231629d896514f11216128851502a20a6c56f84850f691f3e11282ee8eff070c176475d89ca281c6c186a913622bf406d8eb48a0336443f044a79666189c5d044858f5626d424283e483c3078428084a709ca1dfc3ae8f1d091d1ebe526878384ca19da3bfc1e1094e13943e7857b0142132438c83008ebb13943ae8d2a8eef0a64138474991ea130426186008d6339ec3584601863a072c7df867505e5140644c81e10a021f3a2e0c2f905620d72280c5db00ca15ec180891e841b034c10641e18a0207840508893113612bc2e0880314ae225430987831469170660b86b68a0322640508893094e1f3c2bd85c10c02200c40087ad12f6226c28a89390a02321c803460183c227822e0c5c10b2a129c0f086b70d76181419789cb1a7e003429683ff0b661e6c0e88b7f1989170625387cf0af602841228e61091e019438c8abf166516564018349933e0d22280c7ad1272357a253ce071131110e0308ea283c3078444c42458bbe35ba10bc8c509a1078605084af048a078444f8acb0fce1f7c486895f145a28d467e8217088603f428041e1848a02845e287cf0af612bc25388ad10e23d4c56587e10fce1f7c3d587bd121a257c5168a3519fa085c2218c7f075a1d243bb8595068206f42e081e10a71129e253824501421dfc3d78e61091e019421786008f5f02845e284fb0f9e15ec010801d186a01946898c6712721c642da800b0f5e1fdc34a84d31efe3e7261ac57b1abe0d225c5c31702ca097414044a781421f3c2bd8c35048a1f3c2bd8acb1716129c733477f8efe2252253c77f094e21aa733c77f10f509161228b330bbe13ec05087cf0af6247c7308c790992036438c84948753398463c84c907ee0ea2729c3850e15384e29786251c2600ba70fc00b0a5a3a62709c6270d91091644d8e0700ca123c1228e070f9e134c7098e179f420d22709c0651c0715ec6af4d8d82b207241024d778a5a0ffc3cd40f981f214025b4c26116d1091627d87cf0af609142ef8e02848b0284122889287170fdc1c542458f9e15ec70384fb198a072c6bb84fb198a35bc12281cb0042363400680c304ca399c61484d103fe0ff4373846d1d3a36d40308189203d381e3e78e018af6247a6dac2651cce384c0174d9f9af60fdc2d84d8d8a5a0ffc3128cb5027536060118d4301ce0a226bdc25d1c3e) (q (ReplayFast.packedGroup 6 0x2b4c513c089005d1b4605086d1014216743608357054a215433f87df11be128403d8a2695a73224006441988322b4a677c5151085167605087b902e215fc2ce80a115961f7c46f82a506ae33ba67dce65069d1676716867d1e0232242508b1316e637c40068261008e19dc26584d10b3a23d435281651cc933be33e84a1162601ec197828e96b72d6c2014cb780563d1a5a3c62d168d2b660238ad909a2108c2654cb188b238ea652cca510450ea648f83a91933059c60445438cea150c1404c5f876e3e8a627c6c920320032617c6ed155d2e0e28e8b82983f1cfc5f3c67d17ce1b625abc2f90ea91ee65ab87b897cf08b4361892f1c7600ba195c8f103ee0caa5f0c6950d320bf46f54bd1899604142504bb997c2128251dc4a11f46379c1da8a3a96af05c43764a4980262922327c67d1c3905c60b8889888cf1b843ae41c58cfa0d3c589417182e202840e2864f0a0a119a5a4cb510bf5193e2f58b4888cf02840b881c516ae0284366864f08cd2d5e31185d91a7a18945ab4b69869a33d40064b57920e00ba5a4c6e116ad119e5a4846695fb17bc2fd80bb18f118962938624838b028428281710ada25840508afd0bd61b840e28a371472260447a84e903fa07fc23685590cc619c4294862b19de00bc2018c9895fb028457e8d6496c303fc0174b3788461342588c17d10412c0e31185d915ad2bf60b8856d123e226c0b8896115ca134c2b68d5f1c2d2b962658495020e3c3a56bc5271e4a16b468485588be723d42f98d2c958f10bc247479b87fa1e6a0e2c6e10c46176c0e286d4958b19f45894171913202840b886cd8a0a1b320b8c0a10a0a05c2358c4c31aad05c605086490d6205c44838a9b8cfa2c4c1a58e1d005d118662a8be682e3193c032817108c1298e33e8a2f9d2613220b8c91f0c9e019432480a10dc21ac40b884e31cc2134c2c280a1120e19f4589832f145e22f40b287b11e2928be152867f0fc21f7c4bd88df112a28bc5088de4945f028433e884b04a2280e65b828e930300ac0168629069e1b6a48cc00900160dec56248e398be100a358c6b10f730284368cfa30a0a19f4367cd4b09411b3633e8cef1f821b0e282810b15291ac60b880a10dc22b2c3f0897b1136195e42a8893197216fc44a44f98696272c00641718142188c501817087171ac426541718142188c39f80a10a0a0e2c32b817100ca028431184f91ada132c53186c289f30284370889b09f20e2c2698e168d873e34358cf0f092915760218492871705c405088e31cc2157459b82e30a16384c00641c5838a0e2a171c52d07fe0b8a0b8ce0102e10c9e0618ae5185105c627c80a102e20c9c1c5c8f5146d0c9e05084f90b0a0c9c1c58ba70fc205c40328bb9004619f470f87670c461ac40068e130a5e142c2d68cef036e0cbc470835710aa0bf416846b1817224621c5c4d309f22e9c3f0897b064e401c470432789f205c42c2806501420c9c3708bd111ea1ac2193c4f902e20284311832715fa02ec33e86c30a121b3405086c30a16142431186cb19f616b433a82f4864f02843118b4f064e0e2c6fa86cd92361b5a1c5c0a1064e188c366801f07ee0e2c7e185af0cea28bc3dc46cd81420c9c01180bb0d861b2c2608a650cea2dba361c0a119de260448d43278c4619c433986250b56246c2118a6482e3028431188e302e21b840e28df50daa1b5c2858327098228da193cf83005d071600e86230ce239040fb8a3882e302844718623181605c41938c55038a1b0c6fa86d50dae142c732802e8d87188c01086710d9a18942d6900307fe1b44367802e838b028462a88e3064e188c60581710042307c0e286c3153614245884a9b9e6a33ba361c6230ce21b0c3128d6d09963e3401748e38142188c0e585ad0b5e0ff448d867115ae33ba27cc4f911c62ccc2738c0091c713e40328e0311c509e613c8b6c91c713e42c28bed11c630bc01148e3814213e42c2806517da188c4718a9b091e2b1c36a8df516052a6e3388c4f15352b1e0508623181601945638cf319de2c0e28584c11fc200ba563c0a10d9611f445f800c953719c433985ad03ea39ba27cc0a10c4613e4501c64f0e7f141455746cf8a161b6a27cc73f003a028431186cf1c3e007c27c8a031c26142c7c684ca9407402c48c473f8e7e26e248cc50509951cfe70080a10c46019427c85851772008c60589190c4a16b42d5900303ee07d41ff800d16d200bc28584ca8da31b4439f84ca92330284338852d14051b3e27c80a10c46097448c801f003a02ec5638d7b19a60d347c481d30d9e2a6a48cc4f901422bf4122891895fb01943118fc3004619c41fb8a631f12195c36b491989f2019405086230b0a2ee40118d431a9113e605084f90dc238b227cc4f9123d06960d280a48c37021400644f998aa0284311857b0c36246427c80e701d235bc2d68db1059a0a2227ccc5501423f0c27c8b030ce20fdc71949198af631540508afd12322c0c00f82cd1b012c0e62a80a10c463f0c27c86710a5e0fdc2d78a2f1625186e2bd80a11606315470f86231962039c0748b611ade16b46d8861b050d35be33a852f02de3eaa658cc551c3e3f0c19586750a5e05bc1438c3b80be0032581c0a10af6315457e8c3b123309747d58c550c463f0c27c867108d62c0c48c4c3b8af6315457e825d0142188c7d58fc309f2) (ReplayFast.packedGroup 6 0xdcc6864681840634c2312c5e118250ca630688c8834f176431240f9806a06fa04cc04b01f23504340867b013228145e8867b09421a3c51d8d371bb60ca41f04099809603e46a086810cf62f4433d84a1093a1a3c3448a3b076a376c1fb8db106520f8404c82c71902069c0d084cb11ea1a943508d8d040a00342d480490ced36c633d85270bc2318433b8049026e099a678c5270bc2154c70f8554940b149c2f081790aa91a066a08a05009636c433d8b19094212745e882c505860ed41db8cf10d0136c66d884cb1bbb19ec6ff4db181f213a433d84a1093a36c45e84d4181f21b940258d41134a2f9a6a0c6e512dd2f9e27484eb11ea26c435581fd089f199c227846c8ccb33243324a0597ce03e2332cb130bd627da07cca050cf603e402586651a6e128424e8e011bba2f4451d83e118fe0edc4ec8afe99e3350451d46658cf62f4450282970cf603e402586890942127403d83b7076a19943748a3b1a82149c33b824f0092003409b813d0aae15541e685b50bca166436e832f19e206c46f98df51be637a442d8823061a05f411d87909bd32b7465c4d4195b22bfc2018e451a81199633d804b0d121b8c44d8a050cf6128403d8665058a1332332c357113a199442a8de910251996428883d194a1992719c3c1106938be1e0882a9a8310942a94aab82c63502530c17d05422aac5304691858a1a42405c2990546202a716c7d71001387e7b78e17952e34242d84de985fa21046f4889c9c070b0c3cf4df18a52154a6b2c2c50f3d199612b82991ac918e633386650bbe18e26f4c3351abd03e644d80f91c060b0470088550efa225a07cce011c0603e44498877052e215444b83571082204c2e38de881f3380470180f90cf20b14250807b1be112b61b584ac9c07012c07c86790d1d380607c804b15e132767fa889a81f303e4502889b10ee215444e833505fa3274420835705fe357c1628812993b2274160882b078232743af4dff990212826f2c66f03d5359681b81ea9abf0abc02a87db8fb607aa502c04b16310f5602180d900e503e626984af1136215444e83d50e860bf419a8a05088e1fbc30f876504ae03e4169449b858a1a3a242c893113a20ac6ff8894849b224c43b889d108220ac24288948097012c24d824d17cf1b7c5f38aea97d320c442d88a1108e2fa42ce4d57908616dc4224b5596aa1b0a5feca4510411b0e00486c309a109360258d5704992e1e2f08d4896e3303c5898c8a849b012c33d8b8704992a1e17c8936849b012c1268b710aee2ff47ae82ff10463f7c6f2424d950e012c24d824d0cf6128451d849d06ee1144201801f09d23db2685c893113a3f7c41547918f2234723c0c17d0f01126e025867b1abe126a5b8ccfb009512b60a584ac8d6b0cc435a449b8936342c0258b710cf235942be84a100f637cc6fa8df19be215044504df59f36217a6f8cdf306ae369444b85c7197240dc3fa4deb8cf628ba6f2ce21116936c61db83b5080628ea5b8ca8716e136b611481889b0322cc30588ba9aeb10c43014b719a163c4424dc04b1aae126a5adc52b16e12b4e1518e4a827f097c5b18677027e36b224dc04b15a6126a543cad30095126e5ad849a8a8340b442b449b9a160934543849b182a40741b385409adf305430388ae849b342c1264d65809619e45e84d5f8ae22f423bec77d1055150645488311e5e15026abc57119f5352629385591dba058c55a800c96b7012c33d8b5b170f15f45e84b5b809619ec685858309422ac463f8a3b076e0ed46a586770d0e2e1c2978b5b1e712e1e48a87c695a715f467d45a3870e21ca126c583009619ec24e83b5076e31fc2508b8716e619dc51d8ad3030a24542d185a906a208bc1268d3d83f607f4143413382660032685c04b0aee33ee33d8bd197a21282658c009011532961a0885097a3127461b8a3a978f114451d461390f6184c4414b3589ca25ba589c5f51c8d28ee2648b3509a11f2e37686d88f7735b480084ca8e3f1eec3e5404b8096226229fc25705fa32e4198871e88bf17dc0b08558838b05ac2ac404b82e2012c22f80a10a7e071465285868f73216c52288228a7f05c40e2858701421ee40258a3b08bd07163dc8171009607144b0845f1d6215fc29f46c388aa100a2cec3c11061117e0b887b900960714050867d1626117c26584c9196e16745e3445f814219f458984e909d6117c2c38cb70d85117e55786a511ea059c22f457f89ca0e2a0e2c171009607142bf80a117a2329626584c908aa167633e859c97a305c402581c50afe1ee40508a3b89d213ac65886c28b3b12846f3801f093a0ed4201445f91ea19f45578b130b3a1a8467d41c582e2012c3dc80a1038a132c33e84a10b3a379c22f8a510d5d07163dc84eb09d205c4025857f0142071401686c38cfa28ea0e2c0a1038a00bc2cec67d0d862c4a0e2c0a1005607121fcc02b00120fe406284d080971ee40b8804b0b02178429389610ab205e43cc85b107ee1674368cc3d099607fc06d80228b3b1ee40b8804b0b02028429385e1168e25842ac81790f3216b4317858711ea07fc0b08c0f0d822b4a1d4c85b104608ec652404b809625842ba83a8809702842ce87b90da225bc26584c90d82168c2cc86770d5e012c5e88d0a8da302842ce862f0c5a05c42bf87b911ea17a403286d11c5a1b045b98ad38942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b3c40184418ec2069619d8608828719d444e84f50a6204e40a181a509f6140c2838ecf005e35ac40184a30ec201ec220871511ea130c35286a11cca1e3a38ac4cf164e02ec08c80a5035232fc197860985b22102220c4fb1d9e200c3b08bc507c6131c35f82f508820cbc16c44419aae211a16cc2991431069624e84a1145e0eec04386a5005a0d541764077982a0b1458c857d0cf6329c5e2867704c6003430484fb0a0e2dfc76788010f7a06942da8a510d421afc44a8077192a0f8c2c980a5099e06dc0d4819d05ce08ba0d2c2c5170213ac47a84c300ee0464220823f034a0b6235fcc151d9e20043de859111291826131800d093a128451783770772021c01784e911ea2d7435084d1047e0b9c30440eb82ce156a03ac0750a5614a40f3867b001a030c07584fb164619ec0f380750a5214ac00680c301d6140c283802f09f619d4480857316821a2414b82c50e2a355468886be8e2b23d435281c318511afe06186af063e01e4026807b113a3b3c401861304a22102309c7611c9d03ae24e84a115b2114426840759202079c33d8677049e03ac41e88830c260cec14c8a5d00ea065a075cccd0cf619dc1328263049e24040f38c0f09f62dfc07584eb11ea130c4bf84410d7e0cbc11082d9058e051c3cf8f79109a20dc439881f02fa1d0235fc1e7199a240433d867704c6099460784fb1a6a03ae33d867704ca098c006824f120214cc54c85b512fe02ec2678377094601ec35f88b5106e03ac38a8ede8d7f305435f88471062196445446bf8d7e0cec40188050ec21f441478a450532208269acccd0cf619dc13282631202303c5bf824f03ce13a427588f516ba130c03b810303860bc4700832f052e225c44e8b651e0a297254cca9917032e0435783f31cf5303e33d800d093a1284492837106ee021c5f284c909a213a42758b5d164e046460786871c01333648080749533154c35783951cf501d62b9867b0cee09941318b410d1200341628075124a141c08d808b09460dc42a9897f0d461a8469a4925893a12841bb88ed990213420f3c67b03ce09745b989d90cee2db41b6800d1a7e030c77989830a0e00bc66a81d11852350c18b83f7124a16ba10bc67b194d079e10b81e719390c9e2be868883cf0c9c0f0c1e103cd0c9e47686750a5a14bc00680c3153230a419382ef03a2141c1aa4a998d4a39ec1fb8d5491db19ec33b874984c6099400683ff0e9223743508abe8e930b8c3a48a98842f085c374867b1dfe333433d89d904ca098c2938c0d00321a24006896107fe0df476e88ed1922038c05d80e709a2126404e4eff842e1ba433d8b0d199923b629390411dfe133a10bc2170a4e178473d88ed0d5d297652e86b89e070ff42674eff8176324277ec1691dd53bd645d8f531de932ae4568cab10693a5e41688a51d2e227a77dc25b0ded320e6b78c829df3342c44b4ef793f2229a4c3c25d17520bcc010801d1256261a779c0c3064e3bcc2684d938582364a77ac8a51176361c41a47d39d6e00ba1b6c31b0fa60db400647d391ea36bc2f387d29de70fdc6a149258c0635d44924ef18bda2bda777c01d02d624ca776cd43004602ec5d44ee78bda0e6c5834ee5917622d445788371ec235bc76fcf191db71ecc5224d1985862e4a10bc5270bc60fdc54b8d1920823ecc1f682169af715cc1608486972709746a18d45050605ac034802296e3178c6bd490184ba2dc418d8b131db2240435084e909d623d45c98a4b1a8a030c61486871312070c7ea855a92030c6c6d7897f0bea17dc05d8d7b13121bfc0e6890106a93b6629385e117263b5e2ac80650aa923b647a81cb1f7e3edc26282f08e2b18143328b1311da22d460a85270bc21c52476cb130cca181429986070c1635bc07585270e2b1c542d585ad1ede072c0e988f68e2b17842938b130ae218942a98391073623b473d87149dab1e3c0eb4ed397ce34aa735c56b18a1379612882991cd63792285c50b069a1b62761c827055a065c1288cb296271b7c6078b131cf5079e0f386a89d6f0d3475a44f989f209940618cd29d6b03043428ea98052142c7518b68893715f424d4ea387fe04ea27cc62f03a213e42968e9987fe16ca46cc50919e60ff431688d909a231546ba82e90b5d17ce37285f31a5529e63ab8a789bcb094419d82991bc92ebe12b8bae843f05a4555821e9c2b17840bc8e151409087e0da81b3043e0622628c52718a13a4e1608b409d0b16dc64140eb914e178445740b9817203aa735c12919651a462bc86909783120c1384b0d858a2c3253cc29914f209c40a58bc09ccf181c43d4e5b8a4e176479246658dca15ac332442b885611ba199c33314a5054e2e481531279357e1868d5e860f0c141834e4780263e3a5a3c0bf168d38f62b68e3c8c0317a43004e3b8a5a3f1271cc2bf1d5135be31d8d6e968b1a045a24dd38cfa374a4a6ceb712992d7673d8b5c8fa71f4c0114db5818636d270fc6711fd11e4614c8790968f2d1c80c474185661d025d4c25d175138063cf8ec29bff008472d46ff84ba1bfa5ccc2691731260637089808cb7008432d4df9891a410a6e0c5051c7136c61298dc09b1b09446fc4bd7929a2f5a6a0c4e70261129e00e84a689f318bc27c4d3184a63f9a23ec47d1ad92d161018b449a1b19c475e4b8f8a5e2e3a325c2cf0c95117e295845e9827) (ReplayFast.packedGroup 6 0x9f2266c04d0a0a19ec2b98db90ef9129e45a85c7114d1266426884b1c0a210a1d0c565146a1e9213ec67b0f1219dc12e816d0aaa258447b4075886217fa026c04d013213ec03a889d13c2200c126c76103c338bc42a40db9c66217a03ac07501b619ec6c940db809a026428184fb00ea19ec12686650dca07844d280db09d213ac47a8be708da26c42bc86ab03fa198c3028f5d05fe1ea206dc6ad0d52191c4d880db099e2464201424d849a09ec7868f5d05fe382c6bc882284f715e46dc424d899a22720f0c04d0132141c28180750dca360c47a84c1094e00ba026c07503c215dc3dc867b0be61a3c126825d1a6e0b0c33b827b02860edc1da804d0c661ebc77a853109f6141c017813904fa0bdc6a1846b07c20dfc4c388af1466229a13ec25d149602ec32e404d84ba19dc3f5800d01863bcc2838499005e013413e865c84f70b0c12e867b0a4e2d6c2948633001a140c28380c3005e19746a1827b1dcd09360f080750cf615dc34787b9058e17541d0824c8f9f409c43c43a18be615dc33d86270a06141c1d08789001a14a41c88be48f1314ac6e343a184ca030c042802f009a01742fd865d169e0e846aa8aff160d19763e782f28c4f128424e8085076a39146e3800c8bab078433d80750aee1a3c3dc82c70be60a5c31d87890fd6197427d8627001a099406180850cee128c02685130756013c2ea8837109a251445345d58b1229ac2ea46278a5a0ffc5bf862719ad19766ec84a11912186a2eac881109620d477488a504a205f41c48cb30ebe1eac4da8a6f00ae2f742ea42238cce197411182468f8f0de474644618a5614a4230800c83c3078435fc8770cb3219c254881283c31ee40f0867b00ea0b0c347856b090a09743f58b6d18761f1a0f0c89d03c21ee432c87b900ea17cc0f086bf0cf6210444a851d11d91d3e27589b083c301d43a781e109991d3e03a81e10e9e19ec3f587b91432286c27d8a6a94e3003404284a294d720ac6bc8840943719ec6f5849d0942315461b8085010e39a400684d10a5a02ec7624a199102229443883871dd1078637281e08f73227433d80750af21ee44b38db9134a1b94266498f801a022c58e47b9913a01d42bc867b12ce1ee24c3ce090d2e249644a85bf11251ee63dc807491db0944186833b053225d44bd89b507ca2f0434c47b98af236e43dc84cc8fd7098c62347b98dca3b4a041c695141e020c2df88428c6712742508925076e18ca3c4c67b1cd627641c88e248efb12742508c3711d91d3e33d85271cd617647b78cb514d62dfc26844cd90ee226c4098841067609446af44758bf6154a03ac4751df211d403a84cd176e3d7445a87890fd5133623a8075013213ec49d88030ec21334480442787be0f74213846e899b01d404c84fb1276200c23a88050fa2133452b867b0c16261c4b0874f0efa16d46a48f688efb1ee43be889a930f19ec34486e9140a3da23a7c9610cf61d3a480c59d10b51ea64118d8710ad1e262938e148e9f2e1c7b4447580ea11d433d89950e2a227404c84fb06ae24ec40187570e83215443b881310820be450647158afa36e223ac4750cf6327437485730d1117262b982c1043d11d62e480750132141c27d867b08ea1c541ba83ab0946022c5008a708e2b2d041608855113a204c4208b79066a2a1a23ac5c900ea026427d867b0e2a215443b8893112e2274409886716f20cd428a82a304ae25d462e83e51006365423a876100fd1c562b98cf08b9301d404c84fb0cf60b145a0818b0e2a09a444e885510ee224c44b886716f20cd428a8d95070e200c5d7817f0f5a14ec29b85c9131d1c5644e88551126225c433884116f20cd428a8d95157a200c4008c5d075a1d843b386b488c311846f5465990f6209c32c883c8d7f22b44258659106901de44b889b112a1e8c420407580ea01dc64e463399020a562688dfb0995079e33d832680ef079c03a86e90cf61a242b9889d00ee13ec50d40778cf61a244b08571093a12845178c3718aa134405d80c31902008c72289ef086219dc13188f680eb079c33d80750f5e079c03a867b00ee0a5427d85070116128c1d5837487d7305476788030763295c4de4375913a3b3c4018a57182a2f142b0429589422494640808b09a2132c0158dfa82870f741ba8d4e825b3d2c51a407790ee079c03a8bc500ee3bdc0a1812d052a22d441b88af1ade3a1214ac4fb0cf60ec414a825d063618cc140898702de130c1008dae852b10dc14a43b1852e0b0c14acef7182a2f147678801052a339c40287d110061d5c3d687a90b6e2ff429c8b7b04a2015c1d842959b0e20ba096c67b093a0ed400683eb0c6604b414a463386362d8a096c12d086f0a64150882087d719ec14b82c3025a0a5642688b5106e22bc0efcd6f0819050e5e2867b0b0622743478c15052e0b0c19d812d09f63b3c401876114ae3d542b0895105b104b619d84a100f604b416c8b11052504b660a8ada80ef079c03a8bc5059e19ec25782c5113a305403b825d06362d8c7a786771dd600343198069028e05941b2807b11ea3bb471f8daf081613ec2da8ecf0d7e200c40088050f5a1d843de87d1112a164c19d812d127a2282096c6410c7e08e421b83eb0f121d3c0de81df025a0a5203bc1e700ea0b1458c857d113a19ec65384f500ee050c00583790c66127403d84fb0c13)) (q (ReplayFast.packedGroup 6 0x25ec34a8a1c83f72e146458e58834f191c35740838a0a020c03b84cd0c4605c423e81fb0716149c2ec81a718a23bbc59c89fb189e31e20fdc02b0f36139c73084e31666302c236866103e607f40fd88e914ee00321c5c47d099a1cfc03b81710106188c282838b09ce398459985bf07f3302c01683fd07f200342d78b8900ce34247f7447d899a1cfc03b81710106188c282877d158a11f453183bb0b7e042c4ac4a638c46236c1fe84e71cc23704599844b095916fe04185050c462b142df802e8f3735b426484cb07ee02d45998f8c8efb149c2ec81a717c615542d686611a12090c3cc438b9ada3cb41c545bf88fa08847968ae509ce138c59985be8e7f020c2828623198a142454c867112361b72368c16b18111b0e29384de8a1318b41fe892d0a11133628284cd0cfa2f42266c0830a0a33142bf84cd0d8618b43e946c380ee020c2828cc50afe1bb457a86db0ce21e6c48d457f89ca17a46d544cd8a0a020c27c804b0c5e00a403b873f0dda13942bf8d6d1e5a0e7c3688624895b16bc0f9866088c30bdc51f40838cfa14145e8867d00ee020c53c88ab0a0a11fc257846102e2298c2698e6109c61b0c4518541095a09743be8a9c895b22dc28e884912fa283c3fa82990f5a1d5c12884cd04de37dc5be8039095929e628284e514c5020e282867d17a2020c12e8a9d14f2138c33e84e51cc2141403b846102e21b0c3becd51117a1df2041c67d0a0a2f4403b8a7909ca19f42718e6109a614142308171163a0a943618a7d01051b0e57e87890d860034294839709bd2c7653c84e51135118633e80770dda11847e086d88d87030c51a86c309a2112433081f303fa30a257cc52b02c2155253cc50514c5142e158850a947f098c01781cd12360bb2243c2bf090d28be57c87e0931722944258a3f10691e065d28754833726d44bd819b1e2622922dfc46d0cc1150645588a30b7e22da285c30d0ea9110e63287a6876328ec2018295003e379a16ec2dd10810dae12e8f15062e07d417942dd84a20c342a040778a161b7c44d836b0a161b8c36f86790a0a3a3423083ab163a0b74319864f0c4e0ed4032849b088600bc4db800d00ee0d2c0e68263158a0bb430282f7150e100c26484d307621a7a16ec36b0a0a26b428586df0dc6118458e8e8d075601ec33c877d145e019422184d313161e2404c8e45001a19dc1cb824f0926013c3c0830d05b91e064108fad086e1e024c5ce8d1316124c0278a78963b19e427c87eb0a1200ba53cc9b714f12b7618684cc94f321044e0c30d19fe094414c89c093170dc479640779e7a01da284c5090c5a0ff43cd84d10a5a3d922a0c9c119fd0dae28586e30dbe19e423f85050096150404680650d1e0b146f98df5135a33ec04b8493073a0daa2a0c5050096142c37186df0cf226b467d8c810c66132c26987f10a82226a3f8c5271c55150633c868f052e26b403d885504ae0cc456e8be08a7f31e47308c4484cf0024005826716d90dae14c835717d2369419885410a2a171c46a853f1bd21fd401d87ad0cde1fc41b585369233018424947f185320bf46de87ed0a7e1fd40668a7880cb353403682c31c0e0b0c45e80650d1d1b5617e87f10ebd1b3664f88408a1719e4366891909f2142c36a8cf3005d1b5649785050da924be316891a9233141460f45458e3215142d74839997233fc41c45458e3215142d946cd8cf21b34015802d0a122ecc36a892f13151b4e1608b8a8d9b2c7436686350e7d1b363668a6c869f0d3c369810709a2246414a4b1d8e7e19e4116901496270ffc6f743f989a2132406e83f885b31d8416c4b1186aa2a7a571c029001a099454f4adb92560bca54fced505e92a660e585df0b5928d60618a3511fd2a1e00f8b4c94d7071c1794a35966e2a7a50dc65d1b690e362c8838d0d7128664058986941b094442149df982a22724c3c33b14b9207622883d68acb159440e4945915223d628e85928f2322d44268837061a08ec0be879091df22ec42588351b0210dc12888d982fa2972436c65d1852388a435c25117590ec61d887f48f73182c52e47a9836e08ba3d2cb250d75199669c84ca8cc723fc0e681c31ce10d9e42b886110b60d9c42f45ff8a4e072c64885b08be7137c47785528bab0944506456590320d9c40a44df8aae08042a944cd84a20b7614c8cca84fb00a40158ea281330b145a040758cf60134282809900ea3e8c25083ab076e0ed46a586df0dc61184017834b09f22b1467a8605001a098c3c48745136e2f1417b808b0e2a01dc4de87b504fa137c44a427d995622ca03bc9b71d2e228203ac67b009a01d437186cd0d1101d603a804d0a0a026413e867b00ee236444989b71bd6134c7d1877d0baa133461b83b905862d8c26882dd203513362828fa309420eac1dc807b20360cbc266888115c620f2266c841099a306c4ef44cd84a221b443582991c9501de0268505013209f423080750cf600bc1a584f9158a2f143028e8d075635ac2b086770f6a09744bd807688c300ac483834d1d6a3ac213ec5050cf61b7c57586d90a1624bc7464075809a141404c867b16261e246f58c55099a159403a85f31d5200ba03ac04d0a0a02645898deb18aa159403a81d704fa39142308b4f185117ce4ec8cf305ce260a2eac5051f461df425083b90c3515965898505069613e467a80751c8a) (ReplayFast.packedGroup 6 0x34f433040bf8a0a02e42df8e6109c6020c062838f091a3f4403b804b02e20a5408c80291e6e02fc07f800d0dba2cfc12f815f1c3e07641434119871e0ec414a848d1cc2139c08c8ad5005e0274362824107a61982062c0b9117a0b2205cc2c9069e031427384d3027637e4041838f073a141403b804b02e2119c08d8013059600ac23480b9178e0f7a165c295076202e407f809c82770314282804b05963fc4315862902750b2e04180c5073214141a782cb1536020a1a7c50501061334062c0c5059314140b040c5891e39842738077009605c406285fb15f2137c0d9c9191c850316041848f09a60b24062850500ee012c0b88467036618a408d801307c2193433e834f0db106ce041848f09a60b24062850500ee012c0b884670366046c63d8ac5020e070e0e184d08367020c025802f036624646f742c9818a141403b8083009605c416484e306f603041a682cb09a234e436c81c30c9a0f5a1bdc5050106031433142cb81820d3469c86dc8593132426580c1005e06ce234881c818b01dc2828083005a00a424784e7036603140048ad9052a3c3c05c8161810619f431940b9823202e2062c1b3091e138c2738029005a141403b804b02e237bc201837b0be601dc041804b02e2123c0148505036637bc27380c50386134c233811b18f6022c4ac411b823605820d9c04b0c560d2c56241618a8205820cdc01303610586424885d11463044419413d869626a208dcba703361f8205cce470592027a025c161010611f41ce83990096141409e826100ce02e40d9811b05960fe405f8fea87f300bc5a5862d07f23982165c08308fa0e741cc804b027a058428280b9023601dc31782cb0ce22bd208dc11b0c0502e600384e50f7602e209ec08308fa012c1c78161001a19f45b9411b8406080453b40b980ce13945c28c8b1a0a046c05c88dc809714140258161010601dc09e867d0c9e1284044857e85972d1c8018c78836713e42ae413d8a0a012c27289cf0995012e0b085050096142431a404b80ee020c23e839d0a0a0e641c7837f02c214fc39f8eb7001a012c297877d003a0b2c2628071156230bc54e849107560f34302813d09a606cc2fc8ba6898b1cfc282869e859722c445188b70b8e13120d9c159059606ca3bed00f18f11cfe29f850502c201dc33e857f805e18bc57a453f810611f42828399071e05842728b35099614fc05a810511ba3e3436084a08a7f141427284cb08fa020c1cc81610afe00746a0853e8aff008c2bf80c4898b212442e88a3116e3dcc6f1447d88fa22fc26246c58d023962262c47d02c2020c33e8c89207511f6282848f098a020c23e867d0c9e289c250447d88fa3a7a2fcc7e10fce25ec48685610a2a228442b87f3114911f6282848f098a058427284e30bf218d4237847c8d3f19f46eb463580560ff46f745f982c2157628487d2898b058427280770c5e30ba0d7c2cb035d11f6025808309260f8404a8a9487b30a641528848849715d47444199808a00320b0c24b02c214140cc867d01060e741cc847d07b23fc47588b551bdd11f66fc84e5099613244a1847c87b301dc57a438b915a2e0c459424b82c2020c03b819906fe0e741c588ab1162228c28b85b70496256c750438b810606641ce837f02c2092c1ec84d3178a0e2c3f0867f136e1cfc7e9895b1ec50f6604181990a0a1332125c19902c208166fc82088333123c0b085050106012c0cc8ddb098a0f5c0e1c45106ee0a520ccc50509a215740b0850500ee123c2728def1d6230ba0b0c505038606646f6820504ba398418b863508c2058401742058a0a06640e18083073a37b412e84c909961254060820500420c5c230816111c5081631884251cf2058c699419983861414041869f071e0e6436285f9033239842468fd08333020c1cc8d43071e097403b84c91efe29a41ec840308aa071c0af8af5040a3514338819904951b16041869f07320e3c28284e50992193c201469f838609742478e61062e118431a85050106198e327802e88c30d2c3bf4199833240321ecc66319c1070e282808300ee11841ce848f09a6398427281c3115622c445b85b91542147430387f50fee295c3e08f190b2220cc1f1857509a2137c0618e44838714142308083073a123c730849303860584061806109a2376c22883d707b215d400a41c3810611841ce8493009e141424786c5146a070c2da8aed053e094472283b38ab2051c4b541c388c2020c1ce848f0d8a398426983b30ce6393431a8575174e246c3f0897b0d3e0bdc17681c3005d0ece2828a3508c2020c1ce848f0d8a39842698789001a14a426f8575118e2e9a0b0c02d01060e7472283b309be05840e382631dc51b162728e6101060e7445688b30a3a181c362870910691b160b3857509be156c29585290d0207e45a1446180ee118444c44cd899a132231ac34d01821e3a230c5bf09ca26dc269850501061b141bf838f0e7e18d401680290fc628d43fa800d08c21a7a39fc8ad11662294768884a8d8b1cfc2df84e50a0a3a7c003800919ea1ebc5b486c51f811cfe39f80830a0a18d632780770b7e13942828635185d1cfe04185bf09a6138c272802d08de26dc39f87e313c91cfe425873f053e27ca39fcbc5136e262c5248e6c8b7f14142648083091e13363278afe88fb2e1452885fd15aa07ea1c5c9b70f56))) (q (q (ReplayFast.packedGroup 6 0x26b403d80eb200e134c248804f034e25e404240eb81d61fd2044c089009e12442698468827f278444e408993c2200c3ab889b010b0d5c36640718ede257c3b9876113c22fe472740458cf60214347829712ce36e419386df0bf20114038839d072e18d404484910c561d6a044cc8100f6194435286a102ce2be42aa8625001a19d404483750cba2c42075c761034d01c60428327091e194435080ea808b19ec04289671b720c9c36f85f900e2123c24983011d3e13b4328804f187e001c0048041008a3ca44d686770756389c27d85310c0204fa038c0851b7219ec4b383270dbe17e403884a3135a0eac27d8351178a0f2c1bf88b5114e22bc6b78d6686a304b433d84a3076e1b7c4d683ab06a21444014863702120d4c1cc8e27071e104c02786030c1339ec7644603935a13ec33d84a3075604fa209c4911c761a842d5435189f604b41cc86df0412198c283804f187e2f641a8813f913a24ec4018a570826192c09f8843157a211a209c85b137e215a09fc13f1276200c3ab83570d3d0d463a48e7b14ca092632e835480e319ec04289671b7201c410484e518a6022e086875a80e302146dc867b12ce1a3c096838f052e0c9c2fc808b1d1a0f34038801d09de12446dd8d1b122a1d6c01482491d1e13bc35786770a5e2942038c12d0732022c7468e270cf63874640838f0dbe008c0388dbb0112012401784130d4a19741a84071990201ec36f800d00e2124435286a11fca1c041bac89d182a0dd2209c67b1c3a01ec36f80071b760224024802f0d421e3c33b889d0a622e843028375834e1d84401902a834f0d5c727408b80f61b7c27d810d0eb6022c2888491005a1a941aa8acf06ae227449d8613100504b630185de810b0c9c2fc85730afa04b471c86df0cf60214328848f092218d4035806100f6008c2178393001a069c1ba889c834f1fac0d34375834a30543b08ad0810b1b7c33d86db0946127403d8085010e13ec1ba860911390dd600e88dd0826007446e8b950a22114c30083748db7008436f83ab186e319c48c848f0d421b6c3a7873f11391d3e7f28fbf06f2003239fcbc5182a2aa44fa470184c629aa36dc02118ce123c3508c3707561b7c33d889d06ea30545e2874e86eb099c7f2800c825b0c9c343857d0ae61b7c2fc867b0db6123c2ef83010ca21a943508fff0cea04b44d684a309f62ddc1d58c370b560dd21e5cc150e7d04fe40f8815103220343258abc825b1b6c24786510afa177c19386870d4a3ffc127867502ca19ec00b813f0da62d442b986df0bf201ec5008029021a062474681ad07560f2c5e28701103e203440b864b02591c063808c150e9f2f6c42a473f95522782380c8b5115e252c56946db8afa15cc301c6030c691b163d68de28d3f0abc5f546638412139462146358cf618d2193c67b064e29b43468ca70ae60b042ef86030c6b31d44d646038c0618ae015810d139a3a32301c75b0116124400484ed074517e62bc85f38dca29b22efc67b09263a7c0208009135a40bc25143af875a0ebc46545c59bc2226a2dfc30d0fb5168e34088e68aff323c03686a5191615761cc84968467291454488d6822b0d741af823302291506011897f15ed14fe33a837c8a2f10c427945098a1a2ac2050c04b014114163d58d63029628f44bd85171422288c20c826b062a0f943878bf709c113e60748490899b15c472644c580de0b0c72f80a4895b11cc448447d84ba0a0c6a2806f1c5111a64f089e9200d119e186823b0e020d720c6c30d0676283c0f5818d0ff50fe63b081ea87932ac4251850d0a1e0124006802f0c5e2d621d8c62d07750dee2938c910ab205ac0b181d50846008a10fc0130aea087a077c0f101de0a3a1a7c8830b46229a151c2a310350c1e2ef89a10cbd0c160b58554859708e40f786408593170c2e2870e817f15b4236404b809601d405f42959f56292a02ccbcb00b102fe05f88988483030414a40bf817e317c12040bf8a0a02fc017804b0d3e26e2120c04b123d08c608d828e83270c140c9830683b31b7466e86d882e302c416a416183ea075a09dc2390b7a190208cc877119e224a05fc04b00ea226428280bf023218bc562832f02c219f40b8813b09561284042881282e314143178ac5065e19f42978677054a19fc3ef88df049e280a0b0c67d0096214412b82a515961f7c46f8a02827700a4589800c823302fc01685050231046e1988854823319f4025891f1f4612841da83b0817f0d2c05f862b158902fe1a58505017e19f43e540bf8a0a02fc152850509f2225c44a8b650cfa19fc28e8ac2818b24cc0b38022817f18ac0b886e1017e088432f874f12dd02fe31586e10db502e6187870c81070bec42a407784621ea2025c0c51cc2012c05c862309ce2ccc6058d770a0a01dc006867d0112128203bc0b900ee020c0258171017e03143118e6109ce2ccc017846907fa12b2062c0b911b602fc282804b0c461e6c01740bf8a0a01dc041804b02e202e45f68623005203142738e61166602fc6bb82411c2619c43308ab109420f2476340c58a0a132c05c84f900523d0a05fcb33202d02e628281610a0a02e42df8e6109c6020c062838f091a3f4402580bf1fe218ac31484d114762d8404e83cd1b8102fe28280b90b7e39842718083018a0e3c2468fd100ee012c0b880bf08d232dc36e86730d8a) (ReplayFast.packedGroup 6 0x5f451281511d820f0c4aa475d90d220ec412887304a2054414d817d067632cc406875f0b6a26d452186aa8cd321a441d884f0cd22092345c6e50eba01d214ec6e5053a281a254c865102212a443a4667907e11cc41e44ad895a220a1d3c3a707ad01ce372856b0bd6199c03986710d161aa435580e903fa008c2168429160e067c11140738bd615ac37280728ccf17ac2b586e50cce24cc4ff89f6926715ac3728cc88bcf15b4778426184be098228bc6ad0a2e1aaa113c5e7044d246633c86df181910ee21d8c9091ff01a4618486ba05622722e1c5c309391f2e2b88e030ce219cc45f886b06461f2a471c6a917aa1aaa46dc52b02d9233e4878f0a918f091c330437b8a9a1784694894f128203a41bd406380c6003245fc5f70609224633886731af521b633d8aa284c309741308f5903a91f2e1618e90844f149c2f0894f0d5203a401181ff044e31822f3c5e70d52248421687ca90d715c42a0485d90da19740a0904484cb149c3f589d917ca09941cb800c903b1a3c34685770dd120663068bf30c7d066e2bd819a901b094453789e311f51fee12e82f28fe7095c50f47db8b5a11542d847c78b5a16cc21284008e6b21ac4f0469f934a1962337c42d092513e603584f8853b39ec37284ed1a5509b603a84f10082210403a84f10d3e1b7c37284d3031621dc442889d08e609b440982af0e6a200c40387570ec21c1c55c825106760a7403e866f19be1bba3cbcb0b002d1cd603a84f10d3e1b9436f871f913a1bfe55b889684db227444b867b058a1c544338b4111260464305851515a21eb43cb866f127e09b424546d585e60bb408383548d3f1a7c43b46d38c5e2e7234fc1e70cf6329c32c468389ce01d214ec2510539151e41b83c110c1125e33d863b0316295c3b081e1154a3da223ec1d312c906ee28f81ba84970e741254477871e0f5a217c5550aa605ac4c2442782161b721f7c9b911310dd636a837487d702d426741af90fe1354446419b833606ba1b6c42d01d213da15dc7350fdd087e15f821e824f398409341398aea270a039c6a90aa610b44fb405f8c7a0d8a023ce6710f90106023836d008e04e437f80730dbe017c12e831b07d60f54020865d0cf60d541ac84a0808f017c18d825d1dfa005415d81c700e6001c37f867b0cee27641f780b7008e010c4bf828319ca36bc343854909e610a41f08d0c87df097418d82f31752007401081f909e636ba1f5c1c700e6001c12e831b1a02008400e84f303f50db609c80730cf6071c37f86df04ba0c6c53b804506a624ac1aa82f3005a011c6ac42bb80e60c6c0338a7702d6194424841c780e600240038075101a23fc6aa82bb06da2f6209cc073000e097418d89890086196c68040738dfe1b7c02f825d0636071c039828307aa1974542835506b2042c4d640738dfe0fac0e3807500e636bc37286df04ba0c6c16086830272292c00f801d0d3e19da09cc25d06360804495816f16360bcc20987d3001604e4083801f14a20d542d9802d08010fae1f580731b5e178418d825d1dfa071c2da86ff0dca1b7c02f83d505e62a140db832f07de22d445788371ade23d438f903887df305435c8801100a1ef43e888f507de25121f5c31b04ba01cc6d786ff0506339434185470ced071e0398daf038e25fc0378ce50aa2125a0e3c1c700e61bfc6d786e507d62b1c2fe43eb9802237214ac48f092210bc31841c780e636bc2da86ff0dca1b7c02f825d0636008400e85e903f217dc369847d16360bcc3e980150d0e1a0c0608c8106020d5433b8d51005a144c2138ef7135a0eac27d83eb116a320c41b40738dfe1b7c02f825d06361a84406847700e6194427781f5038e0a0400686830fb619dc1ac87c680e70a5409a81f5001a01cc07387fb050614a4341867680e7003403980230506340421686871be11bfe18d86ad0dfe1fcc406c4e500e91bfe18d86ab0d5a10c42a6825d000e1fec59880230dfe010c6ff47fb803a039c68047f386361aac35684310a9a097423b81f90ca2008c14a80e7026a340202fc25d06360b0c6978281050601d4034805f0fa607d401187f30d5610c435647f384ba0c6c161828300d234bc03a805f0fa60a0409a81f50dbe1f6c01481d711ba0034296802300561b941fa8a668fb70974063865d06aa2a123e9c25d06363a0458d45c39736109a2a6c25d06361aac356894f12fe17dc06e8fab02c62ea221dc54d0875137626e85c30d290aa61548bf48f9717842938c4c897f12fc20886948f770ac40f547af89aa2a3a3cdc17d0d722974401866b1aa51dfe52787ef141d16fe19d829904a216fa3bec4cd0f3d1d3e2f58a368e9300740e58e408e7f1a344ee868e8e03124c2168490840f081c12b885e8db719ec4f744c585861314080c06d020115a6401876114ae0a4c4a885688d9b33ac5cb469f8cea350c78a863105e619742cf8b2c8b2319cc0378d2687cf0f9c30a8590844f1a04074852d0ab210b41b9822700451a6e1cb84950d021562331c49109260e7c27b464b956a2d6c551800d072e0dec60346138a0e1272301c42d09ed17e600e84f688d309743728d2b06361aac4d88fab01ba2b6a209c2f305da041c66a43cb8676252a1bac64b17450d460168246864f0bf434d42d98c6a2734015875a834f1e3c6ea82ee81d7278419d808985b2200a042c08909f6)) (q (ReplayFast.packedGroup 6 0x17642da85c51be637d441c824d0fe905262f0804d046619e406d85d90b6a149c33b824f1c4a0d942e2889711362104415887706920a6c18689c108ce183430785c900a60ce40a488ca80ab2104409805505b910e65ce849c876319e45804349912e2104676882a846708cc2b887f0846719e40268c910bc6149c54e8b510c6a0e5c024800d0792050471383b10b65036e06d86791d26036c33c82331c0600641618c9100d22c6405280e1087508ce2f0823304ba17642da889716be20ac44d823b0d9a2152119c0db0cf22762093c1630289036e293886d01b632442f085d90dd229b42a58b5081b719ec2f0804d0bb216d41e582330ae62edc06d85c5024d08ce749868f052e0f2c5db80db024e0d2426a82328693065c1a44233911620a4429860b0465049e34a89eb0fea1d84305890081b7036c52d8bfa809b32440258439024e01343418c0087db32e442a41278872030c2f28c910a4e16840508899024e2b2c2da87e112f61a5c34a82f7090d049e2938677024e34941f6891e890f134c3ef88df0ce616441f7848703c10fb61c88c88824f149c0938ab507d910e602585e10bb2030c44b889d113616d43058bd30d2e1fbc4af886a87db2d6c00640639556018c14143598872159a1a4c85110fa220c2a382570f71049e1ff8397024d030e06183ed00e9030e44c85a10096030c27d8c910b6a149c1a483590f4a22721acc0bb05ee0d64087868b1e0600bc4c6885c8d17043c17b868d0cba1a2a346c4c105ca16cc1168b7e8693324406180bb065e0d241acc2f705e207445bf434986b216842da869706921fd21f6cc91017617941f645a18bc2226a1f6ce61099e0ffc2d08e2505e63b2c63e40c3992202ec061847d01d2132a061cc91017625c471285e50bc23e4c061800d0d02039c50d4359992202ec2f283ed0b42134464880bb0bc6350c12e865d06b21a2e4c1802e87db149c5b88d9e81873e4c1fe84d101ba030c01183ed001907d6073865109ca019c0fa87d28cdb006426246698e321ffc68985aa8ccf094428a829b17dd191e0be8ec087f30fe468e45f780521b5221ac5f3063a23cc21a45f38d5a13bc59845c9938a09ba2dbc1eb061a2cea102c04504091596347819100961a342b586e88603398424784911d760e643184211982e2272032c2c100ca01b46a686731e9e33dc14242098096064464e42058dd229b20efc33b1099071e64d84a0832301d40c882050601064627281c70096064442288af0422123c104804f00d6159444f867b008a20bc1568151067609444b489748323077c03985b71142071c42384e5008a20c4247837f032116de2728211091e082403585648423071c272821083bf077c27280730096123c1bf8ebb017615940228ef70b6e0cec6f189c71559077e0e384e5009621342478ebb01761594453804503be20da2b2c39f12fe39f227ac2f30cba075a254ce770ca217dc69642298452061a22ec60b130d101e410884d183a101a220c821109a307421b840786761e6a1e1c251031b0ab40c643878aca207a1a7c50d0c522aba159c62d0c5e00ba14ec893112a16dc44b415d912e22544208977105504ce2b98db9026605740dcc00b001219ec1da849d094604344c7415d808a21dc2b98db90cb104ce33d8573008a01cc0ae81751b72079c4208251053a09b40dc8e770f061b7c099889d0c4a305450c429d90820944405874112f2020a0aec04500e601d42b98db902ba079c1ab88970e8221dc442875308e61ff452781b70a3a33c444a41e78ae636e42e482c10f2d05760ae81b9808a09b473b86df0a26010403a884110ee221444e81b908e61cd20dcc89d00e613ec38f89ad100601ec22041b783ce1b7c44e415d808a01cc03a867b0ae61e0c006826302ba051452686250aae24c42aa81b70eda07340f38541073616d435181b10dbe227420383cd07a613d460a81b9005e117427d8ecf10021ef447a8894837302cc1ac8f2b05dd04b617f882280e70d3c09683870be615dc2bc80730dca21e4431882703721b6c441883d07863b0a096c12d0dca1c840968041070e12a42f9857900e621e4413880f10a2065c28a82a70fe606e42a3412d870e12a42f985770af2191c096829d10c6209c407883d15c2065c28a82b3002209443ea412d86ae191c1c384a90be615dc2bc8515025a218c413880f107a2b840cb82b30ccd04b62f9857700e604b2333c0110fa9191e1c385f30aee01cc0968878895b1aac32388e288d30cc43f9438783721b9434f85f30aee0e1c039857909521b9425684690eb912b636d8668870f0e1c372869e870f0e1c37286da870f01cc44988410be615e41c380731056094421b817d078632cc64944a98d1617cc2bb857900e61b94336834f037212b44068811104a05f425486db0cce0a841e18cb28953213c23985f30aee1a2c1a784a8909f0d3c43b482590ca11cc4314811910e11cc43c480d905211cc413434f901a17cc03986e50cf61b6c346834f09f626b424e80970922124c2768c66901b1b942f9857700e61c840964547994a220a1a7c0731126203442085150be615e414c81b90aee01cc4088547053a0d3c649481184a206e419d88fb0d1617cc2bc882905fe1cd44118473053a209a406c8410dca01cc2f985790aee06e43ae85f30af220ac1e1c763121a1c143af87ab0a2a) (q (ReplayFast.packedGroup 6 0x36f420e831316561d9c4da825315e609d415b80d50dfa1c4c38787270e9a03e4241805319f20f92097c343068a04bc0b844b38fba2754259812e835f25ec18186110eee1a646de841d06262cac3b389b504a612bc67184db035e220c37e87130e1e1c9c3a68b990ede2bcc13a82b701f11dbe4bd83030d32136c6de841d0ece094c3b7880e908b31ac3ee48198606094c1698d31042631aa407c2af07c91e9e3eb801a8d3b249434e47a38a4e188c2d64777809618444da897b06061a4c129869909a6171444c829f18051dbe25a8bf7024234c235ec8970b8e224a157c1ef1d3620da096c12d12f61a4c157412d825a2062308c12d136a25ec181825310321ddc34c869318b21712259c02501610abe2e28922825b1d9c4bd8253066a283c4ea84b30c2204b403a8515108a21d2096c4b3136a1e9c3598269059e04b415782cf010918464bd830308fe338c03a8884896725ec46982530ece0cd45ff8a0f083a275406789b505321c4c4a387dd0e7a04845cc8156855f25ec5078767066a275406788d3083a1f741298bff136a0c0c40780350e261c3c385873d0e9a1c94395889711aa12cc57982af00b6386c24180b1004a04bc1f244b38242055c50780cf066a09a4167818b1c421e8c5e68c6b0ede0094308895f016212cc35e480f84e209d41568121112e1c4c46a880e908b12d41f2483f93f60e8a41cc04f04ea051c76b855b0a4e37e241bc53518d120c626d8a8e905f134c53f48299cc21ac46ee878e904b0e3c6cb8492903f3894179481980962272408c61b1f4d203e39e81568fe719d4127890a831f063c35443eb81d203941f583ff1f4d1fc603084928f6f002c2978454867b3d942678cc10eb905ee0bd861f067a1eda3e5c5cf141221ba3ccc571009a149c3cc458b8b861ba42c540558b8615c402a85270f96052403a85550aa60e6c1c88d1908aa385c684802d18251f561e6809c8f97170c02a85270ae2052403a87998aaa154c3cc839b072211522e1c89d0b86110441584dd112d170e2b880410b8628140c845c380821f2c2b886470faa144c338889d182a00544fa880314ae25242e147d58faa15c43e580150cf60ed42e147d59a4a3612323c5270c4a178470b855318260e6c1c8802d1a121152007c30d114e145441b81511b9223143ac837f0e0a24343238a8d001e0eac1ee47d39c4a19da3ddc491091e01ac46e8a20851301b4144438d8cf63a34251810d07191ece030849088ab16b42d8845508011c7e5c8863680ab1ecc23f871f0f76227444b87b308fe1c7c60d87d300ea01523e9cd65112201d441f87b911111eee03a888e8f730cec4b987a28f671e6c43b471f913a1ecc26a867b112e126c38f47b39b9622743d984731836212c128824d1c5a1ae23d9c897183622b426a833b15060c344228e0311221c7a3cdc6e90999026e2b8839d1632026c2494797801a0a0a345c4910d16124a3c8c7a311291e0e4d781948f03227c30388a08edb22cc30388ac8ebb1d7432e84cb099e114c017475d8182240a2a8cc3f034d0a26142816b18fa124c14183971a490a161428551051103e602d800101f110ae1ce857107c20f74225842a8d370bdc54945518cea1a6c69243238646117e328832108bd0c8e3ae897f00de0c8c24a8551072e3ae23aec75d091d159e29585668ebb0e7c5c2445f89de19444bf816b08be0a1c33a8d250e830e5c2ac445f8ca205ac277897f091a156422f85668beb00842fa8dd08e4319f455786d706962e72381c90f11f511063598440871b1d6c65883a30925065e366880080ab3b9460a871f00aa08ec39084d51e12065c43d833b0e0616e4258838c8e43222481287b315bd1c7e19d8c15155a27ac40185b90ec2295c530882e8dcb144c551460f84a20cec62d88d283f307e4178445d904210dc0be845c8653183c19446cf8b8e32e2113c37b044d1b363d5897b0a6e1a541bf8c868d3f19f45ce864f1771040615f810088ef0ed423b468d8d9e2ac2345c42d1aa10b6616c8a0e8d07356c34c42d989a6022e248848f05b218d40458e8c87631b8c6a3834f0761086e26d821a8cf319e408280068cf3343c08280088c33272430e8cd88be70a7c1288cc68bc70cec3dd45c989fe363a135c5150f5625ec1f2899104d61a5a2d1c30d19c516860278c328b232dcc006442b873a10ac23789c30ab6008446d44dd8c161372266c4cd1819159e294800c8a9718d424945478be6168c69440858cf601cc13d808485270a4c5fc89e0810b364c405808489bb0ab4128833b11b1121e6be84dd0e16242430c86b888cf2a04814443d97a62a3a21dc491180e018208ac2b90229101e0258ca087f30a641fc43c980960f221f3c51510310d261348780824f0d5c3a040db8a3a0f9a063c0bd15c5019e12f8126801b019c00640b7816e003205ec0bd0019017602e800c80c30184006404980920032021c043001900c6018800c801300240634007800e031a02ac82909aa209a026c5e11136178402682050b8a05242b98db901b616d44058055040a21da16ece2513b108160a4857301b601342f185d90a4e0a6c33d8db90bbe0e5c31a8205153a328c1e4429b8ae61fc20a4c149113a17840a485b50bb2036c19d88ef0f2210dc203843d061a01ec3d284fb1359093619d88ba846700cc6d0414982921784026823301b6) (ReplayFast.packedGroup 6 0x3f60a2851d0c16043c0c48a4101fa1efc3de8a570f9a32ea0c4c803100a295c3e88cba828b147430582150d6e200c4008a570f7a158421f8b82821f182c0c4819b148203f43e087bd0fee1f3434a84150c7d03f6087814501fa23243058b8311ea070c3fa8a57133e28b4145867e83871a5c34a80d703c6103c37a419b900220144bd87bd0fa21a545c1863f081e11920c4c145021e1e2c19f8716828b182c35c8963100220144bd87d10d2e0d6c320410f8a3a182c0878805179e309c10983032049043e30587d1121a19041058a2c818f14a42958c3a818717b42ad40a181ae1382015cb7f03863a32007c00f018200a45bf84cb0386138c3098f2b0cc9003e007827d07fe14b46208e6103963efc1018cae801f030408784cb09ca030c63c804b1c4a1e3c06381cb0bee07f40ff868105ee042c19784e309a600a401581d70dce07e433885ad0c0a003c0a2817501421c7c1148639089e127c1e781b5052e06245418ffb116d062645c8ebf114d003e06380c1021e31e40e584cb009638943c785f70d0207e433885ad0c0a075c27280c3062e07f40ff82f7065e134c01484070142062473a819b10822474541800e83f303040878e2518f22c243c741d78182043c63c8e2506a61e3a087c0c71c4a043c08686b103ae3102063ce250056090408786b101823aec24740c3818200ac0fc8305018638941a1878f05ea19c47308c79188204340eb8403018e109409a8ed683af0304177878f07ee1a141f580228187075c06188e905c6072c73041d7872e14a400581f9060a03040148a9f04ba0cac0eb8c788657028426f41d7801600a473081d71882125465783f31cf637520fcc0c1005219ec3c481f91cc231e4620810f065612541a183f307fe008c0eb80e5195d0d0e3c482dd018d0cae1cb82dd1d7507e633d80c103f20e5c71282dd1e6e1e3a0fcc67b0f1203041a9878f0cea097426f8573039e156410181f8860b03040878c7906560c14060810f18f2042c4b08f37072e030c7128af91f4d0cae060810f099631e42468305814200ac26f86c30a520902181c9290f990b5e333875e85ab23ec377422797ae15cc11342b7853207ac3b08de4856b1ed4486897b100a35f42e4870c853f210c506882d031a229213ac8df03c1095618d88e50a2d08662bd83d683df16cc22987c683cb19e4251409f9876186c04f403d8ece095c46b8b7906822f2410c8cc7088e2ec4013803d00761d341f28a8b05ae078c2c740919a4a01b404840639a4a018a0dfc6d7155e3c945ce41b391e2074c19541af984a059c32841958a5606ca0c9c2591df505e644b882b1e0a0652059c34d05de0bb40bc8b1f017a14b405988dd0b561aac3608b6c82f3074c0e580bd01660fd401141719c4e1f92097c6070ef104861ce8b5081f3159c2ab40f78aea3932067c52d154502c631280b1117e17842a98e170c8e10847b78651170902c676c817881230e3c24940658a4e0c1202dc00d0921014602884db09b21c4a028c6990d2a0c442e78712807f0b140368c8d1a9a019424984f90c0500961ff8e2480031ddc44e897b1b7a0c0c34c841d00a207bc000876704a60cd43ee89d50242033c38987c3007e0f9425a8b99004900fe0f785350b1a174a012c05112f636f40f783030d321074389874d0e1e1cec37e87310ece094c0ab8a23037e00fc058802501ee2112028c25300b600044bd83030d3236f420e89b504ea014429980d50f4e26d41818af3053e25ec30882530ece2ffc3bb83411171016e4da8253060609d44bd869901aa134c6de804f15e618443b38483007202440f28bff05aa03dc25a80b10e5e1c9402d40918072120c06a84d3083a013c37e872700b7016c15b8c2280a326d4129830304ea25ec34c80d515e60144241803901f2024402d40f992f60c0c34c8dbd083a1ddc3b382530e461c9c39586fd070a07945ff88a705aa0d1425a80b080a326d4129830304ea25ec34c80d51b7a1074579861107ca03e415b8051114632b472940f984a60f944bd8dbd124a16244da830304ea1a6406a841d00021ddc3b380f9114e006c0f28bff05aa00d4290851f0df21bec39887270e9a04bc671805a81f325ec181869901aa36f420e876704a60e1412a86fd0e261cc4393874d01f206fc26a834280031d9c4da897b0606094c6de869916560c4c20e800108fe05c426d819315e609d437e87130e4e1d3404880f8832705c43b3897b06061ddc59583130d3236f420e84db0e261d3440c84b50e7a094c1f28837173222720b8c77704d205c40c582fe82e3064c0b8897b1b7a171c181869906262cac3b384b283270b3c4bd86111b7a16d42e383030d32134c000847f136a094c44688a3014220e4611400192f61844000877710fe064c3a3872b134e22e40d783030d3236f43b389b504a62e6415a82750906014c1a183e5025e0b4a000c1af12f61ddc6de85c706260c0c59586990ece05c40008883173212ce15a80cf1a6220640908cdb0e950ad64bd8dbd0b8e0c0c34c841d06262cac3b382530dfa1c4c15787310e7a1d341f28157103200fc259400182e225ec6de85c706061a6420e831316561d9c4da8253134e064c389872b0e8e1cf440c834304e20ad40ab800109670484810434392f6269c18186991b7a1d9c129848300a60f9405880f7096505c64bd83030d32))))) (q (q (q (ReplayFast.packedGroup 6 0x1b521a7c30b04e10cf62ec85270b5a2acc2d58e111d6500de2978da8806700dc019403d807a362219cc5670a922742102c6e104090c66294874085f71bc439b870b02ae0c2c68142d9886a1a8416c42e38d5e0b664e981cb0ca10ad636b892111f108a631186e10bb628e411486d71cf60c7c338892117190a6e58a861a85132ef435c41178512045a147c33b12c505066d18140836715d40d9405b9b46016a03bc7e90e0e1f7c46f87e10ece0cc403b428d8f76018203bc25705fa0bec5cb82d102ea01da03fcbc900fe01f446642898dfa1cca13fc5150c32119a131c339119109866ce82590519096e443804b114d09561318d90849714ac1254141891e12441cc8fd8804b10d427280251c4a0cf2024ca9d0cfa1b742d682e50b5a16ac56b8141186e0e5c02484a483cf13640f340f98cf61a3c2ef849304fe03e2121c0150cf615c43cf839d07ba0b1c1da8ead0473159c619402589ca009435182e2845711344c04229869a0d2c01786290bb608ac48b8453045216ba115c5db0ce216b4114c2db0d55084e33e834f16090816741804b0a9a0c6c12e8a390a2e1a9c12a8fab057e24aa0f3c79d0fea12fa0dcc181066e0a32077c7e90e0e1f7c46f833901de0d7a078c63d06520d740788362830b17342b1870f023e336a0bbc0c71d5505b60b68c24807b1f7c46f895f0fc237340bb803c829315442488149092504fe44e80cf0cf621dc0c2813f09f61284045807b09a62ba209fc0cf10ee04fc400897b05b10616349867b0afa1a24374889d061a09a40428173113a1a4c33d857d0d121ba404281b91c4a06141978ee106a6061c180863309f61e942da89250367059c6124187805e1444250875b19021244249836d0cb905ce0dc8e250cf615f434486e905361fac0c28dad1dc20d4c0178e69048607440c3857d0cf605cc5a281b10cc20f3c1e98f290925061e7e7865d0426343c25041858aa212442498829029310b427b80dd1209050e1cf8397073a012c33d82050a4e19dc1ad83c882530cec1fc41198b9231dc38b403380660a3a06cc185030e08a411589ca819b00d406680ae819f19ec06780d9023204a44208143113a162c6b289110b7d050e09488410232033c23f867b009637840a18d6512222b720a1c04b110a11cc09480cf023203640ae804b0f3104a609480d9019e04642b8867b025a013429380650aa6098433b412d912e225460d85b906f104a60f38119912611fc03a88851bc211cc06c88970a2a171c06783bd0d2a282c6fb87f50fee0e0c1c4825904b6064c3d68a570fa21bc43c683e70e6e1194577864504721e1a06cc0cf0aee2c6414b8af1113a11fc33d833b01b2210469b82c100ea20ac78288851bc204643358129025a224c60c85690d7104b623f853302f6361c0a781430f9618741d582b5137504a608c825710aa03644368840823311fc067857715e203644208075110a11cc6f08b19058220ac6df8813113a0cec33d82890ebe25ec1f286e50e850366067857715e2227419d867b04d216fc1fc891109363c12067c47f0d7e11fc06788410292225c06c86e30d220ec442a81e1025a1d7a06cc89d019e210433d833b11da04a41fc40cf819e11fc03a88850232225c2b58dbf0d7d033e23f867b0d26224c03a88851bc214542398119112e0f0c44e865905861b6c13d8dbf105619242428f0506760a84234885501b20bdc18c81b30d06044406743c3912e11fc37186db0d7d05264208149112623543fa87ad08510526420830d0c7611fc33d8075110a11cc1e186590b4622743fa87570ec202640ae8299029220ac12888fb0a4e210433d8677023638943f98f6f06e22a5c21c442990ce23ac449411989aa11fc21488930232145450544298cb213540f3882b058636fc24b87f50d321d0c17b854310d90f0e23f86bf0852210434986b30c76135464e86930d6618ec374867b161a0f0c41544298d261acc31d86e90db6196211ac23506b902f605e82ee85af094416b88fa884b24544d64415880216ba207c4f70921033e067809e880f012c1a581d11a2a16bc21184f6850b0a14345852d0a5e0182142c4070cd20a14159440780962d4c2478021084635d42d58a970c5a2e7401780871359100e33d878887e714a469143eb8a520dcc2a9425f84be35ca1ebcc39064d0de644b882b1db63da2012c4e508e202ec55f80250eb90d6e71383bb08b216aa1a8c3b915f50d16280867e86870e740ca8ab2865713b432884e503921eda18bcd1f112d040600982bf1a9a23fc08043058e261d42082c0ff020a028a0d9c52f0365036612e8283050224ac3fd85f707aa0364003800918750c0e71b86b8854f0c3434c879111a6134c29385b5091e12446038a9d073e11540a08198844f2534113428b8a7e3892144c2a711f50a16315863484fb0904030852911ed0906161828884471c0c78c42158cf627bc048857e842732bc288409b808a01cc215809b002906be2ba8c21024225fc0d7420b86f211dc0d58b6683f3143432741e3805a18a446341d7804217e20e2c2bf1d4d04c6350813111b9070e7068fa680232d7c44b886705f6204c41580110f05026e04d842a834301b415f81690509066e111844f06a211b2061c39f018506261ce843108520684612409d8c3602720a2c06f0ace0714011410f8ada3092086c10d1401) (ReplayFast.packedGroup 6 0x38940078061122a124400b801d01d213d200bc061122a1c040118cd100c224543808023002e124c30d8e250cf600ac6ae867b15cd00ae0228662802f018430d89151866005c24884930e0201e4712800f0cf625842b28829005619dc1b58dad044215240d882c680c301e4712800f0cf626b42518fa708ae00346fe806107761df42b8809b015e012c180879b048617bc0d940af9842075c27b8189049205b203cc4030086343c619854a804b1c0424983a306e20e32007c025001e015e44d803b819e21da012c00f019a2274057810700ae0094357826d13c2200c03a807300821d8444e82cf0882221401d84731d85009602b800f019a22740578025020e010433d831f01d603d43e9810b00f22782085c61b021501e6400876b100601d44428079014e31c443b410b8cf61c5475e40798ec2389403c8fa700f6069207ace7b0cf614b41fa82df0ced03ae17b8057001e033444e80af008201cc4f08075059e201c3838897110a0cec21b835d04762084406803a819b1b7c390892f0da62eca02bc67b09f6015c085889c80af041c0208073001e225c42080570d5e09b426e882a80af003c03a888506760104420829904a213fc27e8073112e21dc17b8e7b0816033435c8803100e1d5c3838057046903360398bbc815f041c0208073001e01d444284d30d5e063c17b8e7b0dbe102c44e833b05120cec40188070eae1d843838877108206942ea84d704a20a6466f811706bd00ee128829913c203ac39a8a5f1006200409587570ed612ec25c803b01ea0dbc37b872f019a0d3c057410b95d61b7c49786d8820f009447988dd0282361446e8107031e037447980730216166c178822d125e079431b410b820e1c84039800f0bc201d4085410782e2093c00780750dbe1784039810683cb116c22c8e8c82e3009447988dd1b0a050633a83888217093c083c885113a2ef443b889308e60cec28a8c62801f041c007867b0fd605040858171016e0a2a0b8cb51003e19ec296838f072e0dcc1b8838d152e128c24e8d410872021c22d85108217050433d87eb020e003c08580230e0205c40f2828b9c4a16943e941e58cf61fac0a0810b00461c040b881070c0a2db4296839307ea0974247828b06a223dc54b8e351b2e134c32883ab005e021c4d684fb0da622745bb86b704f6200c52b89bd053d05c60218b6d0a5a0fd4175410b828219ec3f5800f0396042c247849102e219d471283731f7d042e33d800f0282069c18e81cb0042042c3c78e2511d213da085c67b001e05040d3831d039600843f582e1021613da0d3c1cb05da0bc433a8e251f7e23a41bb81e4828319ec083800f0b2e09242cd8599168a19dc55187d305e2050401188dd1666324444d81a709a60a541458493076a013c61f828515ba126214ac67b06e2127426181d6834f19ec247849106e230fc251849d012e1b4c7994141803a345414a41078cf6041c0e581d1028219d412e8e25034e16d4124802316a20e3c1cb837108720e3444e806b0922134c328837f113619a413d83c30fea1b1414f424988622b1a0d3c5ab11820fd45a8802282e7123c5a98431084616aa0a0c67b001e272c08381cb16da05cc3d98141011505ce007817305de041c0e580e9004610b424981070cf6003c0e5865102e62db42c881a682e7041c33d800f13962db40e580b70086008c337867b001e272c5b680430921041e00789cb0cf6041c08586751d323892085cb6d1eca0bd2083c00f139619ec083810b02e32db402182f48217042c33a8e250b660dcc247410b820e003c33d8d150216008c0b9820311ba2ccc64882ed05e219d433c8171094505ce4e589d30b5a350c73d86750a5a010c0d341078922041c085c431084616ba083c00f0922345433d8023020e1f4c7208a990ffe124a083c00f004619d4597840e801f19ec00782e705d2041c5b680251eca010c05b81730922042c12488dd09da3b8420a410b801e0ba4012867b05ce2db4021810702e6124405b8f65021613dc1f88e570b5d042e00782e90cf60b9c5b680251eca010c05b810702e6042c4ec891b1939042e59985af0216061e2008c1308461252085cee108a6249a007c00f004b19ec3f5400f801e19ec0128b6d0a5a0b941a981730b660ddc1fd8e8d12361442012ce250cf61f4c08585a905e6009421a8e7b0d4a108424740259c4a19ec3e9810b0b520bcc012800f030e2a1c1a58b9d1c4e2ac2085c67b0fa60b74085834d069600bc16d86cb084a07e434542db82160d5439042498dbe10d2085c3550cf61f4c7128ee1030e18043288249005e042c71d8dfd11ba11c416d85ae8493089432e88f30b5d061e770867b1c4a0094007824906a6061a124ce2500c21ecc7d381d702160cb4124435586a605ca012c67b04ba2db43f58aa3154a16447d3810b004a05cc1aa81cb05b634021aac7fb0b5e395c6a1417385663352012c5a90ff6350c21184210929003e025800f06aa009411287fb1a860fdc71a40258cf61fac007804b06aa33541e484cf07fe1ecc33d87eb004a012c0b9808a8793012c33d87eb004a39846bb885d0d022e8426089ad093a186c61b817382e60b1c40e432d81d20cb212ac52f04a90f0e34b830d10810e26296859f016e0bca1bcc8971126210444a840d10550db60db82170d7d0d8e3288140851b0a34248435b9a76)) (q (ReplayFast.packedGroup 6 0x3142042c00b16d501d6005889880e715b40258073083e11241f5840080e7198410e81f3048e004c1ef83e1076e304a038c3fb08a2186c25240618bb21e8a02bc38f06f9013600583ee808b012c44288810b8a31c2020c37f1b3100ee71280bc805701747d34025809e01ac4bf86af091a06541d9401780962212008cd2518fe0ed408684a28017002c08d80111056005c44b823b004a0ae40f087630ec21c143b9817901260d8200bc025002220ac15c808d00162154039889b019e0bf443b802b113a0cd400b82431e0a095c3c980711126297411b835f06ea187408985cf022900ae745801680230094046802b002200ec58586be807719ec022873e8023009401d802b1136033c43b8b0b002100ee359808d008a0102015c025011a00ac44d804500761acc020c1b70d7d00ee012808d0582002c015889b008a049c3a98073112e1ff444e402b8016033c43b802b0af22bc4042889c8057002c42a82c1108200043b8875f052e00ec4498025112e171c50a802b1b6100ee012800b10aa19ec09985731136033c17e88771632259c14b811b06ae2104000875f0ee225d450a889d00962bc444b82a70fea1d5c138802b811e3632012c025007601cc409800b10aa011410b813300ea21dc36f8893110a227428a8473177a2efc46b4025807601cc00588551056010443b804d06ae210417c82ad004a012c44286df005611cc2da815d11fa089c4494025809a2104415803b00e6225c0058855004a227202ac773100603441b0872d0b921c42026c03b1026013436f86da809b00ec026882b00e6225c0058855113a182c46b84971005013601d8073112e204c33d89ef0dbe342a020c03b1026010410a866c808320ac01d8073112e002c42a8841055a009444e86df02360b5c00884cd112500960128c56807700ec409889b019e21dc00588550cf60b1404c827b0e7e224c44b86cf0b8e1fd43d68de306fe22f433d849b10ce026444985c70016215436787f50f5a378c1c08515145626443f7876500962214420815302962eec08d8a528077226c005803b007f1d7c0f0403b9026033c43b800b10aa19ec4bd800110820b0c26282410d1e006444985770d9e225a015c00b0959005e039889b019e21dc0088016804b182c4ae40178016215400b802516bd005e0058855113a005c012c66d05fd005e005885504ae0d0433d897512f6022c26980731136002c3a140118022012c005867b002e00ac022803b0116075c01f80251aea039c24684f70bbe108c5b985910a5a075201fc573028603e201dc0450cf6026414240118022219c01d8045105500ee01d8c1b0096221400588550cf6226c17e88951056225c01f84d3091e022c1bf80991466224a01fc5b905fa0cc412b83d7064e118c3fa87f70fde295c3e88765164229ec09d82d3075a2eea01dcaf10af220aa008c18b002200ae005867b0056149c0268143153a2d442498559026e192c13381988057005c33d85831b8a1a3c1428025058e09e42c840178cf6279c37186231ba60cf436b8b9d044a08842a287d916a22cca008c0111136062c0398c1b02fa002c42a80170b3a233c45440178dbe19ec4f6800b10aa095c44a811b044500460c5800b10aa0044409866d03c22104000875e802305f40c5800b10aa023404584d307820bf4008875f1b8625ec34e400f826a0582005c00f0016005c01583b1113a27e400b800f00560ec444e803f1d9a00ec0058073113624945e2817d06761b34150875f10020a4a01fc02b00e6226c01d800f001624941d8889d178a0cec0cb86b88077003c005802b00e6226c06783b1113a005c3e7402b8016003c60d80170056226c02083788057005c007812c802f003c0158c1b0076002c00b8045113624945e2867b112e224c42086cd04ba26543da87cd007e022c433863f09a632a4505402b8016005c00780451136249433d827b1b260ec4405802a8077005c022889b007609ec1d8813e8077002c00782091836005c022889b04a209a44928bc50cf60f0c14c830d0fee00ac3f687c1009e1c04249849109ee038c01d8025074636e465382c506e2029444a849d087206740d485930d8e1b2c3d4403b802e011433d81f909360e3c48d8e250291005e43b800f112a033c44d800b002e1acc36f836c802f003c03a888508e62f1444e801704a20f944008a16802f033c44d80411081002e01d801700161afa01dc00b007604cc02b403b926a005c00582c70082015a00bc055002e19ec01d889b00c20e5471287890cee01e630d8d0c80ab002c33d809900ea003c701807911361714067887b104e20f4128818d1f0e22741d8887c802f005c00f805500c3346433d8099001601cc007807500c2221203cc0731232170a030c15d08e621da00bc01700ab226c01dc00b0075005e33d8099001601cc3c480170a52186c686891900a9005e4bf804100ea23dc2fa831d09e61aba005c00f0cf6005c0058529072e301c5a88493009e01e4120809917ca15c42b58019013601840c884a912fe19dc36f86870ab2093c44e8089020a0d4c0e74089801e225c22e800b0012037c0e7807b065e0224556409b89260084124827c80c319ec04c824109a6226c27b804b00c2227203cc017072e124c5a885290cf62a8c6cb40178cf61e2400b406195ba1102015c89d0cf6183c420401780f2) (ReplayFast.packedGroup 6 0x194424880e50d5d08662878b9d03f23f8436986c906c5085e0a18186842b19d4297852d0f2d082609b85b083f702ec0f98b8f02e507ce09f852d0b5506061a3861f03020c0a0f7c6750a5a05cc17941b383a218bc2d641af9642158c2b08181075d04862d58a99026e008a086c5370a7a146c0f681da81ef04dc0c3402181ee092c61985751c5614a448a84a109f606bc2b3839d091e134c0108c150d6e20044bd8fb9013604344d94021835e03dc1258c330aea38ac2948f290756010c1ce81950ace19d4247804f024206cc2ba889d002e21040ce802108622a1c03084f50ab60d5c0a382731b661d6445688b3121a29ea0d9c1af049630cc2ba8e2b0a52159c0218675009e0e7424785b500ea06cc2ad832d028e002c42084f506ae25aa0e6c17302f1066e48a84a082c722f41cb8d25117a3534216819d1f5603740b1802a831b0a0c143816901a100060008e0e82d714ac58741038ade040a014c4d30051040e0b489db0672156a05bc39f1e2a153c0b5819a813f01b454e83390925019e54a83f30cfa005c3658b9d0a1a063404f81cd00cd027e5388c3b0cb63e9c05b80231bbe071a00fcaab1726027c0f2801f0205079614d84a083c719f47288aa2829316f42dd870a805301346108084801f00a400785f6828305240a0802e8213042406441d98922078c0ec848e83c7061c724818883b32f6457f903d02f1075e5fb870e80af19d471283b500ad075633e81f9022e1fac48d8e7b06c617a417141cf8a3a33a430b41bf8a3a18544ab41b788e6325c67141b1854a0a8406741a98c82105c32141a3804207ea07ec5b901f9067e00e85fe833b12bc27b4007895e001a004c4af0011065e25784f0832312bc202418f895e10020c6c4af0811032625780c88313133c4424187899222120bcc4cb110905ce7b2888482e3402c442416f89c622120b6c4e711090586275888482bb131c44240b5816a221205dc0bb11090306060888482b71394442415389d222120a4c5071109050e1fe88848283140c442413f87fe221209bc3f7110904d619d82b6826719ac16a401181220042062c56f018904b6010836a825714b41a840b18a4e02c2093c2991afd045e27689a280cb179403240678a56019a08ac4d11109044e1a1839d1691043642582b1013500ae30d802a8017002c1ec410b80163e5a083c00b03b104160058a2881f3002c4be40f580163cea075c00b1ea103a60058e6e81b3002c53a40d180160b32067c00b1065033600586ea817b002c45540af801622c2052c00b0dcd026e00588b68133002c3764089801621fa03bc00b109101c6005881a80a3002c2c3404b8016228a024c00b0b0101160ad8b74805b002c04480710c46026c028802d013202945b5402d80a2188c044809b042601d40388045005a14b44fd8350808b012c2e2825d120e19f448d802f0dba334c27d80a700ee01143f1879c805b1434016844b156100b6311808901360144016804b00e213c428680370cfa012428484a1076e114448a83a50866350c12e8f150506068c0cf8660814b241c01b81f900b6101c01740518016188c04d821300ea00b40c58071009218ec1ec889b13e2002c1ec804b110a25ec1e189b50d661624057869909b6136444988410ba2348412880510e1e1f2405240af92f61eac33e804b110a1acc2c482f7061a3cf4188830f19de173c028870f0f9202941278259032601cc0ed86dd0a32246c0fc883a814b19fc3ef88df0fce24341f281b917ee05fc59085f1088a188204dc63b009200b403a818b009622144498acb0fc21f7c3f4897b11be1c1c04d83ed0ba2215408d805105fa095c152875106ba06e411e409b80e2226a04cc02d011201246a68101117a10b441f4077809622145ce807303a2334c17b85af014e1a641f182bb097900b6005867d011201c402486230096221404c802d00521b2404d86dd09f601dc0e889d30b5a16bc17b86750a5a0f8c2008cd300422a1c053804302de061c75585c5052e12f43ce871d133e1fe433f8699116d01de311809b013201c400588e111320a9433f807710a9026e0058099005a022431180290d9219f4025834b1e4a3e0c2968c130802108c20f8e9d0d961284247861b07dd026633e8623173a1b740498099161200ba04cc00b0112012431183b708a2112c2c285af0cc207cc0f14093973a2ac2044c00b011216d4038889911360f1c1f640899666188c03a8907042619543298093123600bc04489cb03a219d429680b705e9024e005867d0a1a387424e84a116d630dc1dc892d0c35022e48f83b7162a0e9a044c623120e19f4038804b123600bc36e81d1045e07bc2d980d906ee0dcc10c808880e72e743658b2880e3176c51c86e11b0601c42ed82290c46012c074832503fa07dc1158e410a5a27f473140718bb61b8411486231a0e1aac6948c8b056a108c718406180160a94151404980ea149c31185d90b560184025867d037e1b84024807300e200b4609808982e6247a038c6230bb2018429385ab00e219f40258b9d0dba02246098b02811319f431186dd0bb2018429385ab196e01c633e8907006e07440178b9d00e1012631185270cfa018404486dd00920b9454e40498cfa188c04486dd1cb6176429385ab00c234242aa85590ada01247b740898bb2188c29385ab0096143460980850ada))) (q (q (ReplayFast.packedGroup 6 0xec31d80070016227433f87e10fbe1fa44cf89b512be237c3838c770b9235c401387510012094419d8faf00aa337c11e4043801a00ec2f5815b007b1abc74a8e7a8077001c005800d113a03344a684a91336070200cc0071081003e0558332801b01d40068892800b049437780050de608ec3e283290c8206a42eb400d801e001c1ab800b001a210400b80190b1219fc3f087df136a1d9c46f88550236020c17c8a13037214541688e5d02fe31ac5fb874a8033003c003835700160034420801708fe2f1442a889502360be43aa8d030cfe052c3f087df0fd21d9c1f2852311be1c1c529847b0de208c450a80a90e46023c61a4011997a2252007c075001a19f4007811703f239ec48d8011086a07543f586c705662ac41da803a8023045c73d81f90cfa39cc00b80950322015c0cd400f800e002c0068e730cfe1f9c4868085007a19f421a87eb02620a3432884ef09da1a940e581a70022246c09587f0801b227403a80070016266c003800d001e02b44f0400f801e001c0058998801f003c0ad848f071e124400681d9022e001c0bc80a71e1e010c31880b50a5e072400c83570796390417b860513562152006c89d00ea001c0058999001e045c73d800d02ca10d406685db01ca072c03e8e690c9219342fb84771c4901f60e581170e92398c338852d1c3a063a006c00f000e056c03e8091091e003424840919346124473d806b003101f60ad8435019a176c357805b1cf5003e44e8075000e01f4007800b012202b600583571126215442083cb05f219fc3f087df0fd21d9c4af870705a617041af80ad096e083c2928bb481232fc442a407d913a01d40498435019a176c00780070016021403e84350cfe26cc3ef860512be00dc35d828d065e1a9416c407d89fa13fc44988410cfe094428a81810fc21f7c5398a4f0e36052c5fb40099082069403e8251001236da007c89d00ea001c005815b1332003a03fcc3f1b2e182202dc1370312012e0fd80c11cd1004638c8d510b61003e3d08186801b30fc0674007800e322c2768d4d00b6001a004c1bb1199001e00780070a8e00340368009002e012c32884ed0d42124c1c781f90d3e063c7f04009801a003c048800700da0a1c2a3804b02b6194427784ed019a057c2498009071e186c7d381090192127c07f87d4801b012c22f8651001e04b4003804b0a8e1a84195800f001a14b403f867d00222a72085c25d01660acc3a4407f800e012c2a386a1065600341b2845f00ea056406681ab0cfe1f7c4af88df00fd012e0d68007801e024c7528323000e01b40488da7009619440af8493071e14c454e404b812201b40d886af034617f2003c00701260c8c752800f025e1abc24a8399071e042c2fe400781260c8c7528017001e0ef403a815904d211fc02584d30ca213b40ee8bc503f219f4003846f002219dc34688e709f616d410080e9050219fc0c5820b0fc200343d5876b023a224c29c853702aa1cf43bd8369097211ec23c86fa8097024c191804b001d04f6450882d0f022912097c651025b124c1c7810b9a4a042a067c18917b205e2049c16500e9021e818889480331ab40c186ae801f06d432884ed08be003c2f480190126021200cc1b50ca2003c2f4854708be13b4277815b019a0214036813d0032002445e8d510e320e8c70b80cf1b4e021c33981c68013097459781cb025a17dc7708009031e066203fc3cb113a204c42a80830e5a095c03f40cf8a5a39a45c68e4107f63f6a007c1b508be01d40ac800f1d4a021445e837f019d00f614e812e801f06d422f84ed09de19440ad807502b20214046806d027a22f41d1800f113a20ac01e8854801f097478a800f0259042e143815f0215059644e82111339042e1438165021504be067889510ce225c53d83bf025d070642a89df11ad06d66a68084836301b42ae41ad980211c2049c8bd0e320e8c1b88fe1012506ae2ed832b0a8e1a94328825d048a03a40fa810a833707e4230891b173a39fa02dc19b1915012e356867d00b6012c0688b6280973a94025419b822e02120ccce691cc5060e4d880cc801f003c004415980c238e40d8413d86420712075c559028e0d1206cc33704c5033e44a83171125012e33e8117002202546458165050e001e0258006812b17f4072404b83f2045c237867d012a012406c8477019e066407582030d4a012a075c00b1082013c28781f9147e01d45d387850fc2215c3338822819f00346458b62812b045c33e8159019e322c0b2801108ee0ed45b381ab0501001e08b81f90dc211bc33e84a1000e056408087b11d62109a003c0750dc219f4250849d076a245408b81f908de001c63f8c8b02be03a2003c0490cfa128424e83b5122a007402780171082002c6378785010e025434f800707c204f41bf80ea82b3007433e819b019e1284637891500261a7c04b8159030608fc0d6419b876a20940098b66819f2e7433e823f044207040cc404b822e03940fc80171842123c51b84910d5e2e141bf838f009e0bdc73d8841031e033c025800b122603aa025c11701ca1244247838f002e07e40c780cf0d5e07f40ff81f71cf62e1451b86a918420074057804b10a9033e33e8fe50432066a025c04b10820e3c33e80bd0886033c11084a1093a3c0463783cd012e06d2110c67d173a1b2c3638cbf033306643ba40e58046) (ReplayFast.packedGroup 6 0x1c07a408b800e081a043c0071159020e00380a48103001c04d407f800e026203ec007110101ee00388b280e7001c44d405d800e22ea02dc00710e100fe0038834807b001c42f4025804a224a013c67f136629fc3f084b112d90096003889b004a210401e847f004e225a012c007004a00b4420803d08fe19fc3f0889b0a0a2252012c007193a22744208007113618ec012867f0fc226d418a8a8f0012054401f40258cfe1f844bd85150f5601543ef88df12be1f9c486802480af05bc2ee805a804f145433f87e112f60e143d585c7152209ac4c886970832052c06b81d70141002633f87df12be1f9c4868d9b0fc22a0428a87ab12f601543f48707004e03cc19f8ac1060a0022013c5150c32366c13f802706221d441068a8e80ab174434b81ed0a71012e33f87df12be04643858311106101262e584d914fd011e2d683070cbe0874123404382da003201fc0d501ae09da01ec075001621dc44980071082226c186803d113a1ebc00b403d800e226c28a82510b7e1224240877e80770c546158a8e806f1da43f0402f81762ccc025402b8cfe267c2f140258be609fa009c187027e0732008c1a1123d00360a0821702f20304017400780ea0044005800d1082005c003801306ae215417c833110ee2b2c23987551a061f843ef87e91cba014c4da88df0e0e0092009c0110016004c0068841000e013448f867d0056178429381b3173a189a015c251002e225443b84731185004e03a8011001600344208017000e094443b8473180a224a008c075001a001c008804d123e004c10f85271a462b2c00cc2750fbd004e003800d054a247c0268acb0fbe1fa446f8707003221541988a3100f6078433e82bf0026037c051850f0222079463f8e8706bd00660068007002219f448f804d005a0c6c12e80b305661c84039874503ca00bc297847d125a0fc408586311bb63d3c024808a8023003400b80070022013448f821f005621541988257006e11cc00c803e806f3ebc413402b800e247c026821f112a00ac41588970a3a2d943844031904e3c2402387088023003400b82a50062215412b803708e600444494037800e21da018c007009a0c6c12e802b15961f843f387ab121a224c7b4829d127a0afc6c5402b801a001c1024019912a373c42a400d80ea227401580930062149c00c85db000e013448f88410ada179c19d82510aa60e447d7882b02d6031402e800d01c2038c61e402b80ea00ac00c80930062001c1678c85016100ae04980310a4e00642ed8007009a247c42a856d1c7a00ec6d7835b00ca154c2a081d30722037401540318062001c01b807510ee224c420847304a22eac565403780ea2274564889d04d200c400384fd09fe21dc4498473054a0cec28a867f03021f843ef87e911921c6c3d58ce707ca237c38387390e52064c1c189391bc614ec0408d691c32345a018c093006e149c00c85db000e010c01e805500ee002c44e885505f203b42b7816b19e218942a985e7028e059c1c880c515e605c43a9803112be2cf202ac0070032024c2ed8037008600f442a82ff0ade18940b5816719e2149c2a983910bce03140b8803109f622742ca8b78807b149c2ed837b016215b45b781371ede2e14368803c8087006404985db0086024c00c85db009639ec23e805500ae264c0e881ef1e49015e73d82f1039600f435740558bb6012c73d8031022a072c09f881e806f00dc03a404382a6016a018c03102f200f60b08022806f2274152833b006e215412b88931596060401e87de806f227419d80930032227456685db0d721aec30284fb03e600dc0e6816102a6008c0908e7b039607ba01ec95f11be331c667403b8cea2c5c7124019803201d2018c15301ed00861478896803322745de899c801f094c17c8c6d14250036009809c80130d840f4835e800f01d400380091082002c0068019001e0e7401880210bc2149c6168139028e19fc3f087e7136a1c1450983a880430034004800f0062006400388410016008401d8c33009e0d5c5ab88591e0e208a01dc02110b6094c17c85a1069100c63a78aa70bd619440ff810e804b337c099400f804a00240168019000e210400b800b06ae2154433889705f219fc3aa87e10fce1f7c3f489b50ece243446f870704de003c0dd811b0106337c35a80330c1a04cc0d740258032001c0048841002e002c1ab885510ce225417c867f0a3a1f843f387df0fd20f944da87670376243446f870708f6284c00781bf039e2324379811f0105006600380090016003400c8025073a30b40a388410cfe12a401886c10fc226d44ec824f0b4209ca012c00d001200642548007001600ec32884ef09da1a9473988410cfa30cc0fc819b1236093c012807e8077308400640318a4e1d24328803a80330024003800b001a006429384a91ce6210401d865100621d2402886c104c900ee29385e10d5e0bdc73d839f092a013c07540318a4e178400b865109da072c0cf8c990fb60e5c0c74019800e003400580091082219c73988970cfe1f9c48687d10fc21ef41678b65112a404409d8c490a3a29ec1d680191ed219f43c48533031600f43288167063200c40bf82fa803316d44bf8593019606f43a3870a8013002400c803b113a001c006800b06ae215417c80ed0cfe15bc3f087df136a257c1378087028e1892004c0430032)) (q (ReplayFast.packedGroup 6 0x1f610a800080f706340004007800e0002022c045000101e64eb800080ef0ce400040718b220002037c1a10001018e031800080cb0194000406d8ace0002034c42f0001019e3fd800080bf00140ed405d848a000202dcf1500010166074800080a7350c000404f80de0002024c06d000100de12e8000806b05a4000401f800200dc00b800b0092097404f806b054a29fc54785b505ee0004005825d009200d401b802d03c6005c04f80a907e6084c33e891f0ada007c033809704be186a024c073006e00b44928017007a011e000806d09220a94417403d924a00e61e38078806f00dc03940298002020c12e8527005e32d4014835b0282169c08a4037806e011c01e8039000100de01e80470106247c000800b04ba00d403688bd1a9a02dc0b685fa806b000415f816902ee00da00dc00509aa11cc00582cf0fc21f7c4cf879512f61dac4af8d6119c635f42e481f10e5a121c00d81e70836104424588d1006a0162023c89d000200f400e800b009201ac041821f054a15b433f8a8f14fe1f843ef81f10b6a25ec4af887713c2172419d84fd090e1ae444a86051832011a024c0010106087c12e804f0bb2149c024802f003200a461d81c31cd1013e000825d009e14a429580c702e62042027c0010ada179c7778d43004602ec034825f175100f601e80728097053c0bd804a807b2274152867f0fc21fa438387df11be257c3f3890d06762784560872d007a2964449817d1a2e03ec2334049800200bc0e9847d0a5e350c2ee8208807b18ec15280098012224a019c2ab0141002e152800a80570af440a40298b5616b40238137028602fc75940198ada2c5a008ca2f0cfd002e0398011001621540148aba801701cc0058018803b00040368c328023007433f87e112f600aa005c001003a002c33f87e112f60044015c855112e1b3c449400b8002007400580170202087c33f87e112f601ac5f0401d80e600cc00e80850ada00ac0264033800200cc00e800b002e00e6003891e806f3abc00040338002007410f8019803219fa00ec00b005a19fc3f0897b0cad002e03980330016218462588b4801700cc1e5800b0a66258c00e885a806700cc48f80330cfe1f7c46f81e10002002c10f804c806722741e58083001614cc33f87df12be1ae4302833d003a0f12015c001047238aa012c56d0736179c2358c510a260f6c1d583a0801f0214000839d184230cc00780b5028900764b1867f15761f843ef87e9003a25ec4af8707197233f46b4841d0035007619a8ac0801701cc0058855113a19fc3ef88df055220aa005c18b00160bf41e5867f15761f843ef87e9158225ec4af870719720d741af8d69083a1bd4107889c801f05bc4d1400b814e218442b863b00110016134800180ea000400580250056007403d8017001e01f4239884114aa00dc299825111861f840dd83e5000a0be402e803c800b148452a87e70fa2094468180ef0eaa014c379800506520b2a015c00110820c3400580250a66005c0158a5500922a3c3f087e70fbe1fa426d897b136a1f4448688df0e0e0c4c4698dc9024e094402f8077037605340be82328057003c0008841061a002c015400f803a01c403d8001108229543f3890d04a2005c3f081bb0f7a003c17c8309061600f402e80a3010e00dc590847b07d21bc40a48094801f002c038884104a2007452a87df11be06e43f3890d004a1d54077804f1866016c00780a3013600dc5908039075d003e0058071000221041288a550fbe237c0dc80170fc206ec3b389b50b12017401e80a50116003c019817f173d01de157818480e32104128830d00162a3c62c850a80bb007401dc07f012500de3f3890d10820074051809b0132157c01b402b802e00743d7887c80030074015808100ee03e4057889d011e182c005810504a204d42df81290f72000435c8a830b6e120c0ba80bd10aa24dc2698147011201c412a843a8057007400580250a6600ac02e884d116a295418682510fc21f9c3ef87e901de2a3c681803b12f61f4448688df0e0e0c4c46981b90b96017c38786f516421cec464815702fa0d645ef402b8056002c147402b801600ac05689970155017e02f80f101a61bd2015c01d013a00aa056c01d03be258c42340ab803a39540f5408d912a16e444b40798d2a01ae26a88768057258c03d401d801601d4039801d0056013201fc0850ada30cc1ce8c2101ce0f8423580aa8057007404280ad10820c3412880b0803b00ac33e8841005a00740358087007e09440be8d890fce1f7c48688df018a0f42035c02b108200b400b8079112a0944186851d00d501e600e808d00562104016801708fe22545d387e112f626d41e1821b04a20b243eb8725186a049a00ec073005600b400e88950a3a00ac4208251002e0c34035c1b710ed0076056856f005619f4016811301660e7c1cb8079003a01ac27c849109a6037421e8e250f1213d2062c951052100ae0158074818305b4011402b908201cc015889c80f315bc2fd80c502d601e205ac4d3198502ce0ca8b5108e902c66198c21009e134c66540ad804a01d2049c67d1ba61c8448d86d30125001e00381628157001c0ce40a9800e065a053c00706cd02960038a468147001c3b640a1800e0e1a04ec0070499026e0038e6c8133001c8094095800e0e2a049c007020d02460038c9c811f) (q (ReplayFast.packedGroup 5 0x1840058001000600dc54e807700da125434d807a800301cc01c889d0042000433f8003000a227433f87df12be12ac0038a17102d001623f863b0fc225ec2998007001600dc0028ce305ee01ec1ea82ef09560cbc00d889c800b17642938cb500f200bc014800d0282045421180528003001433f87df12be000c003800b00220004007801500110046441833b1f61003e0018007001d000601a856f0002030c2fd804f00b50026003803e800b19fc3f3890d000e000c03c80150a4e176400580d1000a220c35f856d004a0064032805300c6008a002c5270bb22acc042400380e6001400b8003000e002c01b8009002624945e28809002219fc53f82f70fc21f9c26a87ab0fa200c402c81470a7204f2009c03b0009002600280170006001c0168925101229fc0358005005a004a002c0050012004e5e289250006001c4048041112500260488007009a002c0048003000e202400984d9112620ac025889c8027000c00380d11012002c01b8a7f151e16d417b807d1a761b544958058801300dc02b802f00a61974033800d03960302001c003000b001c02640038012062c0018005000e002c0308037153a144c00b8acb14fe1f843ef84d909b61eac4bd87bd11be1a5c4498895061e14e406d801c800b19f40058037153a001c296806100e2254c53f40038012001c00f8003178a00cc02088a1114e03f444f4003803e001c019800311420a3c45340038012001c00f803314fe134c33f87e112f61a5c06b87ab08fe062c00184d90009000e4bd869705ee134c005818b006e0034001865d03a2144c20985b3008a0574009401f8012001c00f8bc5007a009c0308040804f2f1400388a7113e2f0c0158026808329fc33f84d30fc20104247403d978a002423f818b000e2b2c03087e10fbe29fc4af800304b6285c44f400392f61a5c06b87ab0a72015420c805f0dfa000c09183e4803f00240c580070016007c56580610fc21f7c53f87ab12f6257c26c84db0d2e00f44538c770b9235c405c403d94fe136c26c84d3000b31cc0024009801218ec4928007007600cc14784a680132494004803b801600b401d4009801200e600380608013062c004889c803f00dc02e8057005e014c011865d0085001e0038072803b1bd402f80d904c1001e00f807f0016001c01e801d113a024c00f808d00710076152801c807b0a9400b889d003b19fc3ef895f003e1bfa003c03d003e002c0378049003a001c2488493054a01440b684d300ee29fc2da8068807b007c03f800b008e020404180930079020e00f80908103007c00b8090808f007c35e8046803f007c0394005800a0432000c1030001) (ReplayFast.packedGroup 0 0xea01cc003804d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448682 : (runProg 6 (evenMask 217) (s2448682,get4 s2448682 0) p2448682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h96 h105 h107 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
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
  have good : Claims4 f s2448682 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2804⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4121,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1317 u122 122),(R u44 Z2121 44),Z3083⟩,⟨(R u71 Z717 71),Z1487,(R (R Z2404 u43 43) u48 48),Z3331⟩,⟨(R u51 (R u27 Z916 27) 51),Z1696,(R Z2695 u115 115),Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4032,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2830⟩,⟨⟨(R Z577 u108 108),Z4149,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u32 (R u27 Z1380 27) 32),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z3198⟩,⟨(R u1 Z798 1),Z1525,(R u57 (R u51 Z2503 51) 57),Z3390⟩,⟨Z991,(R Z1741 u66 66),Z2736,Z3746⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4055 u48 48) u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,(R u7 Z1974 7),(R (R Z2881 u52 52) u64 64)⟩,⟨Z622,Z1416,Z2304,Z3242⟩,⟨(R u65 Z835 65),(R u27 Z1547 27),Z2570,Z3509⟩,⟨Z1031,(R u44 Z1801 44),Z2760,Z3806⟩⟩,⟨⟨⟨Z451,Z4089,Z451,Z451⟩,(R u121 Z1252 121),Z2017,Z2908⟩,⟨(R u70 Z673 70),Z1460,(R Z2351 u48 48),Z3292⟩,⟨Z878,(R (R u32 Z1612 32) u64 64),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3575⟩,⟨(R u6 Z1063 6),(R Z1851 u108 108),Z2784,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),(R Z1904 u69 69),Z2808⟩,⟨⟨(R u107 Z513 107),Z4135,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1321 u122 122),(R u44 Z2130 44),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u71 Z727 71),(R u32 Z1492 32),Z2422,Z3341⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1710,Z2700,Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4039,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2840⟩,⟨⟨Z590,Z4158,Z590,Z590⟩,(R u27 Z1384 27),(R u44 Z2238 44),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z806 1),(R Z1530 u96 96),(R u121 Z2522 121),Z3425⟩,⟨Z996,(R Z1745 u66 66),Z2745,Z3775⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4060,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z1988 71),Z2890⟩,⟨(R Z630 u69 69),(R (R Z1423 u91 91) u96 96),(R (R Z2323 u105 105) u125 125),Z3246⟩,⟨Z847,(R u27 Z1553 27),Z2577,Z3519⟩,⟨Z1037,Z1826,Z2766,Z3824⟩⟩,⟨⟨⟨Z459,Z4106,Z459,Z459⟩,Z1269,Z2043,(R u57 Z2926 57)⟩,⟨(R u70 Z679 70),Z1468,Z2363,(R (R Z3314 u96 96) u112 112)⟩,⟨Z886,(R u1 Z1647 1),(R (R u51 Z2620 51) u59 59),Z3593⟩,⟨(R u6 Z1071 6),Z1869,Z2788,Z3864⟩⟩⟩,⟨⟨⟨⟨Z161,Z4023,Z161,Z161⟩,(R u7 Z1122 7),(R u6 Z1915 6),Z2815⟩,⟨⟨(R u44 Z543 44),Z4139,(R u44 Z543 44),(R u44 Z543 44)⟩,(R (R u27 Z1346 27) u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨Z739,(R u32 Z1497 32),(R Z2432 u112 112),Z3376⟩,⟨(R Z973 u52 52),Z1722,(R Z2721 u61 61),Z3703⟩⟩,⟨⟨⟨Z368,Z4044,Z368,Z368⟩,Z1163,(R u70 Z1951 70),(R Z2853 u115 115)⟩,⟨⟨(R Z602 u5 5),Z4162,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1388 32),Z2278,(R Z3210 u122 122)⟩,⟨Z814,(R u32 (R u27 Z1535 27) 32),(R Z2537 u115 115),Z3446⟩,⟨Z1000,(R (R Z1768 u3 3) u43 43),(R Z2751 u125 125),Z3783⟩⟩,⟨⟨⟨Z424,Z4079,Z424,Z424⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1997 71),Z2897⟩,⟨(R u6 Z647 6),(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),Z3256⟩,⟨Z860,(R (R Z1582 u91 91) u96 96),Z2586,Z3550⟩,⟨Z1045,Z1837,Z2771,Z3829⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4111,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1292 u58 58),(R (R Z2063 u72 72) u112 112),(R u121 Z2936 121)⟩,⟨(R u7 Z694 7),(R Z1478 u125 125),(R Z2376 u112 112),Z3318⟩,⟨(R Z895 u66 66),(R u65 Z1670 65),Z2687,Z3615⟩,⟨(R u6 Z1077 6),Z1881,Z2793,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4028,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2820⟩,⟨⟨Z561,(R (R Z4144 u48 48) u112 112),Z561,Z561⟩,(R u32 (R u27 Z1376 27) 32),(R u107 Z2214 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1513,(R u57 Z2496 57),Z3384⟩,⟨Z982,Z1730,Z2729,Z3733⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4049,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1178 32),(R u7 Z1965 7),(R Z2858 u115 115)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,(R u32 Z1392 32),(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),(R u32 (R u27 Z1540 27) 32),(R (R Z2563 u52 52) u58 58),Z3489⟩,⟨Z1013,(R u107 Z1783 107),Z2755,Z3789⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4085,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),Z2903⟩,⟨(R u70 Z664 70),Z1455,Z2337,(R Z3260 u125 125)⟩,⟨Z872,(R u32 Z1589 32),(R Z2592 u122 122),Z3568⟩,⟨(R Z1054 u69 69),(R Z1847 u108 108),Z2780,Z3837⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4116,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1298,(R u57 Z2081 57),(R u121 Z3026 121)⟩,⟨(R u7 Z701 7),(R u32 Z1482 32),(R Z2381 u112 112),Z3323⟩,⟨(R u51 Z902 51),(R u65 Z1682 65),Z2691,Z3633⟩,⟨(R u70 Z1093 70),Z1889,Z2800,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2805⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,(R Z1318 u122 122),Z2124,Z3085⟩,⟨(R u71 Z721 71),Z1488,(R u107 Z2419 107),Z3333⟩,⟨Z925,Z1701,(R Z2696 u115 115),Z3661⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4034,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2834⟩,⟨⟨(R Z578 u108 108),Z4150,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u32 (R u27 Z1381 27) 32),(R (R u107 (R Z2220 u105 105) 107) u108 108),Z3199⟩,⟨(R u1 Z800 1),Z1526,(R u57 Z2505 57),Z3412⟩,⟨Z992,(R Z1742 u66 66),Z2738,Z3756⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4056,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64)⟩,⟨Z625,Z1417,Z2306,Z3243⟩,⟨(R u65 Z837 65),Z1549,Z2571,Z3512⟩,⟨Z1032,Z1803,Z2761,Z3816⟩⟩,⟨⟨⟨Z453,Z4102,Z453,Z453⟩,(R u121 Z1260 121),Z2023,Z2909⟩,⟨(R u70 Z674 70),Z1462,Z2360,Z3295⟩,⟨Z880,(R (R u32 Z1613 32) u64 64),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3577⟩,⟨(R u6 Z1065 6),Z1852,Z2785,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4016,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z1905,(R u51 Z2811 51)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4136,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u27 Z1327 27),(R Z2142 u58 58),(R Z3100 u122 122)⟩,⟨(R u71 Z729 71),(R u32 Z1493 32),Z2424,Z3372⟩,⟨Z951,(R Z1715 u2 2),Z2704,Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4040 u48 48) u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u70 Z1947 70),Z2841⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,(R u27 Z1385 27),(R u44 Z2239 44),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z808 1),(R Z1531 u96 96),(R u121 Z2523 121),Z3441⟩,⟨Z997,Z1746,(R Z2747 u125 125),Z3776⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4061,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z1991 71),Z2892⟩,⟨Z633,(R (R Z1424 u91 91) u96 96),(R (R Z2325 u105 105) u125 125),Z3247⟩,⟨Z854,Z1575,Z2579,Z3521⟩,⟨Z1039,Z1828,Z2767,Z3826⟩⟩,⟨⟨⟨Z460,Z4108,Z460,Z460⟩,Z1274,Z2049,(R u57 Z2927 57)⟩,⟨Z682,Z1471,Z2365,(R (R Z3315 u96 96) u112 112)⟩,⟨Z889,(R u1 Z1649 1),Z2684,Z3596⟩,⟨(R u6 Z1073 6),(R Z1874 u5 5),Z2790,Z3866⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4024 u48 48) u112 112),Z187,Z187⟩,(R u7 Z1124 7),(R u6 Z1918 6),(R u51 Z2817 51)⟩,⟨⟨(R u44 Z545 44),(R (R Z4140 u48 48) u112 112),(R u44 Z545 44),(R u44 Z545 44)⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3158⟩,⟨(R u32 Z745 32),Z1499,Z2488,Z3378⟩,⟨(R Z975 u52 52),Z1724,(R Z2722 u61 61),Z3706⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4045,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1168 32),Z1952,(R Z2854 u115 115)⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,Z1389,Z2280,Z3211⟩,⟨(R u65 Z821 65),(R u32 Z1537 32),Z2541,Z3472⟩,⟨Z1001,Z1773,(R Z2752 u125 125),Z3784⟩⟩,⟨⟨⟨Z431,Z4081,Z431,Z431⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2899⟩,⟨(R u6 Z648 6),(R Z1451 u61 61),Z2329,Z3257⟩,⟨Z863,(R (R Z1583 u91 91) u96 96),(R Z2588 u122 122),Z3563⟩,⟨Z1048,Z1838,Z2776,Z3830⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4112,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1293 u58 58),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨(R u7 Z695 7),(R Z1479 u125 125),(R Z2377 u112 112),Z3319⟩,⟨(R Z896 u66 66),(R u65 Z1673 65),Z2688,Z3616⟩,⟨(R u70 Z1086 70),Z1883,Z2794,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4029,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2821⟩,⟨⟨Z567,(R (R Z4145 u48 48) u112 112),Z567,Z567⟩,(R u27 Z1377 27),(R u107 Z2215 107),(R (R Z3182 u61 61) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1514,(R u57 Z2497 57),Z3385⟩,⟨Z984,Z1731,Z2730,Z3735⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4051,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1181 32),(R u7 Z1967 7),Z2859⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,(R u32 Z1393 32),(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R u32 (R u27 Z1541 27) 32),(R (R Z2565 u52 52) u58 58),Z3491⟩,⟨Z1022,(R (R Z1795 u67 67) u115 115),Z2756,Z3801⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4086,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2004 71),Z2904⟩,⟨(R u70 Z667 70),Z1456,Z2339,(R Z3261 u125 125)⟩,⟨Z873,(R u32 Z1598 32),(R Z2593 u122 122),Z3570⟩,⟨(R Z1055 u69 69),Z1848,Z2781,Z3839⟩⟩,⟨⟨⟨Z474,Z4118,Z474,Z474⟩,Z1306,(R u57 Z2083 57),(R u121 (R u107 Z3028 107) 121)⟩,⟨(R u7 Z704 7),(R u32 Z1483 32),Z2382,Z3325⟩,⟨(R u51 Z905 51),(R u65 Z1685 65),Z2692,Z3639⟩,⟨(R u70 Z1095 70),Z1890,Z2801,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3884,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1105,(R Z1902 u69 69),Z2806⟩,⟨⟨(R u107 Z504 107),(R (R Z4132 u48 48) u112 112),(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1319 u122 122),Z2126,Z3087⟩,⟨(R u71 Z723 71),Z1490,(R u107 Z2420 107),Z3335⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1705,(R Z2697 u115 115),Z3663⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4036,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2835⟩,⟨⟨(R Z579 u108 108),Z4151,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u32 (R u27 Z1382 27) 32),(R u107 (R Z2222 u105 105) 107),Z3200⟩,⟨(R u1 Z802 1),(R Z1528 u96 96),(R u57 Z2506 57),Z3415⟩,⟨Z993,(R Z1743 u66 66),Z2739,Z3757⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4058,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1202,(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64)⟩,⟨(R Z627 u69 69),Z1421,Z2311,Z3244⟩,⟨Z840,Z1550,Z2573,Z3515⟩,⟨Z1034,(R u44 Z1804 44),Z2762,Z3817⟩⟩,⟨⟨⟨Z454,Z4104,Z454,Z454⟩,(R u121 Z1261 121),(R (R Z2033 u8 8) u48 48),Z2910⟩,⟨(R u70 Z676 70),Z1465,Z2361,Z3301⟩,⟨Z882,Z1640,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3589⟩,⟨(R u6 Z1067 6),Z1860,Z2786,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4018,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1118 7),(R u6 Z1912 6),(R u51 Z2812 51)⟩,⟨⟨Z527,Z4137,Z527,Z527⟩,(R (R u27 Z1344 27) u59 59),Z2161,(R (R Z3101 u108 108) u122 122)⟩,⟨(R u71 Z730 71),(R u32 Z1494 32),(R u107 Z2425 107),Z3373⟩,⟨Z952,Z1720,Z2707,Z3691⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4041,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2846⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,(R u32 Z1386 32),(R u44 Z2243 44),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z809 1),(R Z1533 u96 96),(R u121 Z2531 121),Z3443⟩,⟨Z998,(R u51 Z1749 51),(R Z2748 u125 125),Z3778⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4062,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1215 u72 72) u96 96),(R u71 Z1993 71),Z2893⟩,⟨(R u6 Z638 6),(R (R Z1426 u91 91) u96 96),(R Z2326 u125 125),Z3254⟩,⟨Z856,Z1576,Z2580,Z3524⟩,⟨Z1041,Z1829,Z2768,Z3827⟩⟩,⟨⟨⟨Z463,Z4109,Z463,Z463⟩,Z1277,(R (R Z2059 u72 72) u112 112),(R u57 Z2928 57)⟩,⟨(R u7 Z688 7),(R Z1476 u125 125),Z2372,(R (R Z3316 u96 96) u112 112)⟩,⟨(R Z892 u66 66),(R u1 Z1655 1),Z2685,Z3613⟩,⟨(R u6 Z1074 6),Z1879,Z2791,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4025,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u6 Z1920 6),(R u51 Z2818 51)⟩,⟨⟨Z555,(R (R Z4142 u48 48) u112 112),Z555,Z555⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u32 Z751 32),Z1500,(R u57 (R u51 Z2490 51) 57),Z3380⟩,⟨(R Z976 u52 52),Z1725,(R Z2726 u61 61),Z3708⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4046,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1172 32),Z1958,(R Z2855 u115 115)⟩,⟨⟨Z610,Z4164,Z610,Z610⟩,Z1390,Z2283,Z3231⟩,⟨(R u65 Z824 65),(R u32 Z1538 32),Z2548,Z3483⟩,⟨Z1003,(R u107 Z1774 107),Z2753,Z3786⟩⟩,⟨⟨⟨Z437,(R (R Z4082 u48 48) u112 112),Z437,Z437⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2900⟩,⟨(R u6 Z651 6),(R Z1453 u61 61),Z2335,(R Z3258 u125 125)⟩,⟨(R Z866 u2 2),(R (R Z1585 u91 91) u96 96),(R Z2589 u122 122),Z3564⟩,⟨(R Z1051 u69 69),Z1841,Z2777,Z3833⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4114,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1294 u58 58),(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨(R u7 Z697 7),(R Z1480 u125 125),(R Z2378 u112 112),Z3320⟩,⟨Z898,(R u65 Z1676 65),Z2689,Z3619⟩,⟨(R u70 Z1089 70),Z1884,Z2796,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4030,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u6 Z1925 6),(R u51 Z2823 51)⟩,⟨⟨(R Z575 u108 108),(R (R Z4146 u48 48) u112 112),(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1378 27),(R (R u107 (R Z2217 u105 105) 107) u108 108),(R (R Z3183 u58 58) u61 61)⟩,⟨Z792,Z1516,(R u57 (R u51 Z2499 51) 57),Z3386⟩,⟨Z987,Z1733,Z2732,Z3737⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4052,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1186 u8 8),(R u7 Z1968 7),Z2863⟩,⟨Z618,(R u32 Z1394 32),(R Z2300 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u65 Z832 65),(R u32 Z1543 32),(R (R Z2567 u52 52) u58 58),Z3495⟩,⟨(R Z1025 u5 5),Z1799,Z2757,Z3803⟩⟩,⟨⟨⟨Z448,Z4087,Z448,Z448⟩,(R u121 Z1249 121),Z2005,Z2906⟩,⟨(R u70 Z668 70),Z1457,Z2346,(R Z3263 u125 125)⟩,⟨Z875,(R (R u32 Z1609 32) u64 64),(R u51 Z2607 51),Z3572⟩,⟨Z1057,(R Z1849 u108 108),Z2782,Z3854⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4119,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1307,(R Z2086 u43 43),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R u7 Z706 7),(R u32 Z1485 32),Z2396,Z3327⟩,⟨(R u51 (R u27 Z907 27) 51),(R Z1687 u105 105),Z2693,Z3644⟩,⟨(R u70 Z1097 70),Z1892,Z2802,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R Z1903 u69 69),(R u51 Z2807 51)⟩,⟨⟨(R u107 Z507 107),Z4133,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1320 u122 122),(R u44 Z2128 44),Z3096⟩,⟨(R u71 Z726 71),Z1491,(R u107 Z2421 107),Z3339⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1707,(R Z2698 u115 115),Z3668⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4037,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2836⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,(R u27 Z1383 27),(R u44 Z2237 44),Z3204⟩,⟨(R u1 Z804 1),(R Z1529 u96 96),(R u121 Z2519 121),Z3417⟩,⟨Z994,(R Z1744 u66 66),Z2742,Z3763⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4059,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1978 7),Z2886⟩,⟨(R Z628 u69 69),(R (R Z1422 u91 91) u96 96),Z2317,Z3245⟩,⟨Z845,(R u27 Z1552 27),Z2574,Z3517⟩,⟨Z1035,(R u44 Z1810 44),Z2764,Z3823⟩⟩,⟨⟨⟨Z457,(R (R Z4105 u48 48) u112 112),Z457,Z457⟩,(R Z1263 u91 91),Z2040,Z2911⟩,⟨(R u70 Z677 70),Z1466,Z2362,(R (R Z3313 u96 96) u112 112)⟩,⟨Z884,(R u1 Z1644 1),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3591⟩,⟨(R u6 Z1069 6),Z1866,Z2787,Z3862⟩⟩⟩,⟨⟨⟨⟨Z141,Z4021,Z141,Z141⟩,(R u7 Z1120 7),(R u6 Z1914 6),(R u51 Z2813 51)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,(R (R u27 Z1345 27) u59 59),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u71 Z732 71),(R u32 Z1496 32),(R u107 Z2427 107),Z3375⟩,⟨Z953,Z1721,Z2713,Z3696⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4043,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1158,(R u70 Z1950 70),Z2847⟩,⟨⟨(R Z601 u5 5),Z4161,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1387 32),Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z811 1),Z1534,(R u121 Z2532 121),Z3445⟩,⟨Z999,(R u51 Z1752 51),(R Z2750 u125 125),Z3780⟩⟩,⟨⟨⟨Z421,Z4078,Z421,Z421⟩,Z1216,(R u71 Z1994 71),Z2896⟩,⟨(R u6 Z642 6),Z1428,(R (R Z2327 u105 105) u125 125),Z3255⟩,⟨Z858,(R (R Z1581 u91 91) u96 96),Z2583,Z3525⟩,⟨Z1043,Z1832,Z2770,Z3828⟩⟩,⟨⟨⟨Z466,Z4110,Z466,Z466⟩,(R Z1291 u58 58),(R (R Z2061 u72 72) u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z691 7),(R Z1477 u125 125),Z2374,Z3317⟩,⟨(R Z894 u66 66),(R u1 Z1659 1),Z2686,Z3614⟩,⟨(R u6 Z1076 6),Z1880,Z2792,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4027,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u6 Z1921 6),(R u51 Z2819 51)⟩,⟨⟨Z556,(R (R Z4143 u48 48) u112 112),Z556,Z556⟩,Z1375,(R (R Z2169 u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R Z761 u8 8) u48 48),Z1512,(R u57 Z2493 57),Z3382⟩,⟨Z981,Z1727,Z2727,Z3710⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4047,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1174 32),(R u7 Z1962 7),(R Z2857 u115 115)⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1391,Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R u32 (R u27 Z1539 27) 32),(R (R Z2562 u52 52) u58 58),Z3488⟩,⟨Z1004,(R u107 Z1777 107),Z2754,Z3787⟩⟩,⟨⟨⟨Z440,Z4083,Z440,Z440⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2002 71),Z2902⟩,⟨(R u6 Z653 6),(R Z1454 u61 61),Z2336,(R Z3259 u125 125)⟩,⟨(R Z868 u2 2),(R Z1586 u91 91),(R Z2591 u122 122),Z3566⟩,⟨(R Z1053 u69 69),(R Z1846 u108 108),Z2778,Z3835⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4115 u48 48) u112 112),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1295 u58 58),(R u57 Z2074 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1481,(R Z2379 u112 112),Z3321⟩,⟨(R u27 Z900 27),(R u65 Z1679 65),Z2690,Z3620⟩,⟨(R u70 Z1091 70),Z1886,Z2797,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4031,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u70 Z1935 70),(R u51 Z2824 51)⟩,⟨⟨(R Z576 u108 108),Z4148,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1379 27),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u1 Z795 1),Z1517,(R u57 (R u51 Z2502 51) 57),Z3388⟩,⟨Z988,Z1736,Z2733,Z3739⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4054,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,(R u7 Z1971 7),(R (R Z2880 u52 52) u64 64)⟩,⟨Z619,Z1415,(R Z2301 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z834 65),(R u32 Z1544 32),Z2568,Z3508⟩,⟨(R Z1027 u5 5),Z1800,Z2758,Z3805⟩⟩,⟨⟨⟨Z450,Z4088,Z450,Z450⟩,(R u121 Z1251 121),Z2011,Z2907⟩,⟨(R u70 Z670 70),Z1459,Z2348,Z3291⟩,⟨Z876,(R (R u32 Z1610 32) u64 64),(R u51 Z2610 51),Z3574⟩,⟨(R u6 Z1060 6),(R Z1850 u108 108),Z2783,Z3858⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4120,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1309,Z2117,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z714 71),Z1486,Z2398,Z3328⟩,⟨(R u51 (R u27 Z913 27) 51),Z1693,(R Z2694 u115 115),Z3645⟩,⟨(R u70 Z1100 70),Z1895,Z2803,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448682 ok2448682)
