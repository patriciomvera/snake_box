import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2314680 : Store4 := (node (node (node (node (node (lf 286739) (lf 132503030849705) (lf 14564384921) (lf 8523833435)) (node (lf 14429642899) (lf 139100906021037) (lf 69825364418639) (lf 3244303)) (node (lf 6375858207) (lf 1468220762757849154) (lf 132506789404901) (lf 3391835)) (node (lf 10920724719606218145800) (lf 5436465223) (lf 69826438291503) (lf 1376296))) (node (node (lf 147339658756124) (lf 12819259543) (lf 121510733373595) (lf 2089087)) (node (lf 1269787) (lf 12819325087) (lf 6376005665) (lf 3277083)) (node (lf 270361) (lf 15638077639) (lf 16175145129) (lf 3342701)) (node (lf 12550758563) (lf 14966972615) (lf 140203773452495) (lf 2031736))) (node (node (lf 1812127763) (lf 136351858360472) (lf 6241820701) (lf 141304359002361)) (node (lf 120409073868947) (lf 1441184869865881632) (lf 1892579) (lf 3350935)) (node (lf 12013887651) (lf 1663051) (lf 1941613) (lf 3408249)) (node (lf 12685025453) (lf 6107619411) (lf 141303419314353) (lf 131955623329876))) (node (node (lf 117108525670547) (lf 105015911276715) (lf 1135028616360984732) (lf 3482023)) (node (lf 12684861595) (lf 55531042021443) (lf 1062977070778040484) (lf 3244363)) (node (lf 56628003282983) (lf 6241755205) (lf 16980484301) (lf 3359103)) (node (lf 12819226795) (lf 118761551593620) (lf 3080313) (lf 126459138850916)))) (node (node (node (lf 1335443) (lf 1466419) (lf 136903762026649) (lf 2072701)) (node (lf 18143619768341) (lf 138551150198940) (lf 122610245099679) (lf 3178773)) (node (lf 10671579287) (lf 14430101703) (lf 16175145191) (lf 3375457)) (node (lf 6789194545579406164104) (lf 6375989323) (lf 17114734831) (lf 125355600674856))) (node (node (lf 13691617436) (lf 101167016493206) (lf 999920078253801626) (lf 1720444884832075870)) (node (lf 50031738740763) (lf 17114325167) (lf 1585318752055590944) (lf 3178789)) (node (lf 1335331) (lf 14564335813) (lf 15906660555) (lf 3342703)) (node (lf 3288703013) (lf 1712209) (lf 62129856946257) (lf 117660227125306))) (node (node (lf 10403094675) (lf 34638576115739) (lf 68725718556701) (lf 141304291885304)) (node (lf 1286173) (lf 5033746499) (lf 1859747) (lf 3506497)) (node (lf 55528357404707) (lf 13758980291) (lf 68727060930637) (lf 3506553)) (node (lf 8707709976289488486564) (lf 6107586579) (lf 9445818464107209818288) (lf 119861129461846))) (node (node (lf 116558702772373) (lf 855787295844155546) (lf 8523604059) (lf 3178761)) (node (lf 12684861589) (lf 14295802051) (lf 1892455) (lf 3211601)) (node (lf 11745435815) (lf 13758980293) (lf 139104396091597) (lf 3473791)) (node (lf 16040583343) (lf 1540282755446358086) (lf 25233924152) (lf 139653278580836)))) (node (node (node (lf 1122313) (lf 1466531) (lf 104576584825608357357961290) (lf 1711436585126035516)) (node (lf 101715094462601) (lf 4228341791) (lf 140202699579551) (lf 3326229)) (node (lf 14966579351) (lf 127008023044291) (lf 15638257833) (lf 3514795)) (node (lf 1400875) (lf 7449862223) (lf 132507192058063) (lf 138549740404776))) (node (node (lf 1433759) (lf 3825541145) (lf 6241869909) (lf 141304358887647)) (node (lf 102815008792731) (lf 4228358177) (lf 6913040483) (lf 3457321)) (node (lf 3422871587) (lf 15637979273) (lf 16040878251) (lf 3457393)) (node (lf 7315234853) (lf 14027448525) (lf 1657386792662171728) (lf 131953878499386))) (node (node (lf 1220629) (lf 94905178124558541550665754) (lf 139103053766861) (lf 3162371)) (node (lf 4093911069) (lf 13624713411) (lf 1603340847750594628) (lf 3195205)) (node (lf 125905692565667) (lf 14698504387) (lf 13429788193594314162220) (lf 3277179)) (node (lf 7449485359) (lf 1531274456545771540) (lf 1007667) (lf 136353804124246))) (node (node (lf 47830836371475) (lf 4094124077) (lf 6376054815) (lf 3178765)) (node (lf 1302559) (lf 14295867589) (lf 1612345298024710182) (lf 3424597)) (node (lf 15503515811) (lf 14832771277) (lf 9298240007367613317292) (lf 1245208)) (node (lf 7583703087) (lf 122060287959238) (lf 136904835801273) (lf 139653412798566)))) (node (node (node (lf 11275534473) (lf 12416606375) (lf 104576584816600607743361050) (lf 140754468831420)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 1144036915530023070) (lf 3326231)) (node (lf 270367) (lf 14564253893) (lf 136904835899561) (lf 3457381)) (node (lf 11611234467) (lf 16040730831) (lf 16040911055) (lf 1785946))) (node (node (lf 1204243) (lf 12416524441) (lf 51133398294605) (lf 140754603065566)) (node (lf 120409073885339) (lf 1441185969646010416) (lf 6913024035) (lf 3391803)) (node (lf 12013838499) (lf 1044949476048404616) (lf 130857723248810) (lf 3424627)) (node (lf 11611234469) (lf 5839167571) (lf 141303419363561) (lf 117661971955796))) (node (node (lf 1243008891927830546) (lf 105016045559963) (lf 1135028616763703500) (lf 3227907)) (node (lf 6241624093) (lf 15235375299) (lf 128108474425541) (lf 3227975)) (node (lf 125355869642914) (lf 5167996997) (lf 16175177901) (lf 3441021)) (node (lf 7449600047) (lf 121510330671253) (lf 1666398938913718322) (lf 131956025983066))) (node (node (lf 118207768879251) (lf 68723570860061) (lf 69825364451415) (lf 3293453)) (node (lf 6375612447) (lf 1630279) (lf 1071984270166999206) (lf 3424599)) (node (lf 26940786663461) (lf 15906611405) (lf 62129856897071) (lf 126454038577176)) (node (lf 7583703081) (lf 14564384981) (lf 136904768684216) (lf 138555109113976))))) (node (node (node (node (lf 548883) (lf 97318457409704) (lf 136903762043033) (lf 8523833403)) (node (lf 14429708439) (lf 139100906021021) (lf 69825364418591) (lf 3260687)) (node (lf 86441664369572614550798358) (lf 1468229558850871362) (lf 136904835916005) (lf 3440987)) (node (lf 10920724719606218129416) (lf 6376005711) (lf 13503521126143398363182) (lf 102265856147496))) (node (node (lf 1417373) (lf 12819161239) (lf 122610245001371) (lf 69827243663455)) (node (lf 32437539397651) (lf 17114325179) (lf 6241787937) (lf 3391773)) (node (lf 10805821596) (lf 15638143175) (lf 16712016041) (lf 3211631)) (node (lf 837765199746654370) (lf 16040714439) (lf 140203773452463) (lf 2064508))) (node (node (lf 3422740499) (lf 1531963) (lf 8389369933) (lf 141304359002353)) (node (lf 837756402579759250) (lf 1597507) (lf 15504007363) (lf 3375425)) (node (lf 8338730055520019054755) (lf 1486230763086635074) (lf 68727060930661) (lf 3424633)) (node (lf 12684992677) (lf 5839151171) (lf 9445818464107210014928) (lf 136353669906516))) (node (node (lf 117108525703317) (lf 105015911211163) (lf 1826911) (lf 3514795)) (node (lf 14832345243) (lf 55531042086981) (lf 1044961022799544484) (lf 3260747)) (node (lf 56628003266595) (lf 7315497029) (lf 16980484269) (lf 3383707)) (node (lf 16040452267) (lf 120960574849172) (lf 25233924152) (lf 131956697071716)))) (node (node (node (lf 1597587) (lf 3959840803) (lf 16711884953) (lf 1711436586065690716)) (node (lf 10330428900450345598996) (lf 138551150084252) (lf 140202699612367) (lf 3195157)) (node (lf 12819095707) (lf 15503843527) (lf 132506789404841) (lf 3408225)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 16175194319) (lf 126455112319016))) (node (node (lf 647199) (lf 104465954029718) (lf 120960977551514) (lf 1720444884832075838)) (node (lf 50031738707987) (lf 17114325151) (lf 193520355377184) (lf 3309861)) (node (lf 2617548835) (lf 15638077637) (lf 15906660523) (lf 3375473)) (node (lf 4094042157) (lf 7583965263) (lf 62129856946225) (lf 119859250413626))) (node (node (lf 12013707411) (lf 32439015923739) (lf 121510733455565) (lf 141304291885296)) (node (lf 1946378261) (lf 5570617411) (lf 1876069) (lf 3522881)) (node (lf 55528357437477) (lf 14698520779) (lf 68727060930605) (lf 3539321)) (node (lf 1433647) (lf 1744981) (lf 9445818463007429755056) (lf 125358687682646))) (node (node (lf 1237015) (lf 846779546229620890) (lf 6376087583) (lf 3211529)) (node (lf 14832345237) (lf 15369543875) (lf 61029808136231) (lf 3342673)) (node (lf 15503532199) (lf 14832738507) (lf 139104396091565) (lf 3506559)) (node (lf 8781505959783715651750) (lf 1540282755446358038) (lf 141303956185305) (lf 131956831289446)))) (node (node (node (lf 17716936713) (lf 1466515) (lf 104575551798932480008470554) (lf 141304224653533)) (node (lf 101715094446217) (lf 8523341883) (lf 1144036915530088654) (lf 3162391)) (node (lf 14966841503) (lf 127008023109831) (lf 136905372803301) (lf 3539297)) (node (lf 102816082665643) (lf 14027448523) (lf 140203907735759) (lf 1523770))) (node (node (lf 1695903) (lf 8120639529) (lf 6241869901) (lf 141304358887615)) (node (lf 120407194837147) (lf 4228325409) (lf 6778806339) (lf 3457325)) (node (lf 6644129827) (lf 14564335753) (lf 16040681643) (lf 3482023)) (node (lf 7315365933) (lf 16174948559) (lf 1657386792662171696) (lf 136351925076026))) (node (node (lf 46730922074131) (lf 94905178124558541550600218) (lf 139103053766813) (lf 3187075)) (node (lf 6241394717) (lf 15235326147) (lf 1603340847750594596) (lf 3342661)) (node (lf 125905692598437) (lf 981897982156300482) (lf 16175177957) (lf 3375485)) (node (lf 7449468971) (lf 1531270608053633044) (lf 811091) (lf 138552827412566))) (node (node (lf 1252017190694215698) (lf 4094124061) (lf 8523604047) (lf 3195149)) (node (lf 2214846491) (lf 15369609413) (lf 1612349146650951718) (lf 3490133)) (node (lf 15503581351) (lf 15906513101) (lf 1957999) (lf 116558433779736)) (node (lf 3288703017) (lf 122060287959190) (lf 140754200363224) (lf 136355548954736)))) (node (node (node (lf 368669) (lf 12416606359) (lf 104576584825607806998102042) (lf 140754468700348)) (node (lf 7969822186296669536392) (lf 69823216705567) (lf 1144036915261587614) (lf 3490073)) (node (lf 2214830105) (lf 15637995717) (lf 15638241449) (lf 3359079)) (node (lf 12550774955) (lf 13893198023) (lf 16040911023) (lf 1867876))) (node (node (lf 1543675923) (lf 16711622825) (lf 68725718605909) (lf 140754603065534)) (node (lf 102815008776339) (lf 1441185969646010400) (lf 15504023779) (lf 3277117)) (node (lf 11476983971) (lf 1044953874094915720) (lf 130857723052202) (lf 3506547)) (node (lf 12684992683) (lf 6107603027) (lf 141303419347177) (lf 119860995244116))) (node (node (lf 1243039678521843730) (lf 103916399648939) (lf 995415378645057692) (lf 3326211)) (node (lf 85837127663781805736280084) (lf 1017924579749298371) (lf 130307766132933) (lf 3342663)) (node (lf 125355869667493) (lf 5436448837) (lf 16980484325) (lf 3473789)) (node (lf 12819243183) (lf 120960776315076) (lf 1859763) (lf 136354072559706))) (node (node (lf 10671562903) (lf 8389107757) (lf 52232909938719) (lf 3326221)) (node (lf 2080595991) (lf 56630151012419) (lf 1044962122311188646) (lf 3473751)) (node (lf 31338833174565) (lf 8707854109071898132676) (lf 69826572574799) (lf 131951596797976)) (node (lf 11216124826914795126824) (lf 136903762043093) (lf 8523849851) (lf 139654620758136))))) (node (node (node (node (lf 548899) (lf 131953275027628) (lf 16711885013) (lf 8255135803)) (node (lf 963857191877664914) (lf 103916332482716) (lf 122610245099727) (lf 3293455)) (node (lf 10805829787) (lf 14430036163) (lf 15638257893) (lf 3490139)) (node (lf 92919941079177) (lf 7449747535) (lf 13503584177088541343790) (lf 116559507521576))) (node (node (lf 1679517) (lf 104465954128038) (lf 122060556427466) (lf 69827243663423)) (node (lf 50031738724379) (lf 140200551866543) (lf 193520355475536) (lf 3490079)) (node (lf 10805821592) (lf 14564253833) (lf 9150666052579048063144) (lf 3285391)) (node (lf 1417261) (lf 16040845519) (lf 9372026984762097385646) (lf 2080894))) (node (node (lf 3422773267) (lf 34638710399027) (lf 8389369885) (lf 141304358969585)) (node (lf 981871590655615122) (lf 4765294659) (lf 15504007331) (lf 3408193)) (node (lf 1351717) (lf 113813212455107) (lf 62129722662989) (lf 3449251)) (node (lf 15906218149) (lf 5839151123) (lf 9445818464107210014896) (lf 138552693194836))) (node (node (lf 85772108734610) (lf 855787295844221098) (lf 6376087639) (lf 3547567)) (node (lf 10805813397) (lf 1459212463857246274) (lf 1062975421309026468) (lf 3342667)) (node (lf 1324083581899038754) (lf 7315628109) (lf 132507057823949) (lf 3408255)) (node (lf 12819226791) (lf 1761367) (lf 25233924152) (lf 136354743648356)))) (node (node (node (lf 1597603) (lf 3959840787) (lf 1117012018962530456) (lf 1711436586065690684)) (node (lf 10330428900450345598984) (lf 1564735) (lf 140202699612319) (lf 3227925)) (node (lf 14966579355) (lf 15503909063) (lf 16712016103) (lf 3440993)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 16175194287) (lf 131952670539816))) (node (node (lf 647215) (lf 104465551376534) (lf 122060489179290) (lf 1720444884831944766)) (node (lf 10404224882845128286226) (lf 1144019321196232862) (lf 193520221159456) (lf 3309863)) (node (lf 3422855203) (lf 15638143173) (lf 15906463915) (lf 3408241)) (node (lf 7315267629) (lf 7583965261) (lf 62129856716849) (lf 125356808634426))) (node (node (lf 10403111059) (lf 94902964506261946789871642) (lf 139103053766869) (lf 141304291852528)) (node (lf 6241361947) (lf 6644359235) (lf 59930162520133) (lf 3547567)) (node (lf 1315075283132653602) (lf 13893198019) (lf 68726792429645) (lf 3187075)) (node (lf 3288719399) (lf 46734814781461) (lf 1007715) (lf 126458199326806))) (node (node (lf 47830433718291) (lf 855786745484361882) (lf 6376054863) (lf 3227913)) (node (lf 14832607389) (lf 125907840311491) (lf 1612349146651181126) (lf 3375445)) (node (lf 11745419427) (lf 15906480331) (lf 139104127590605) (lf 3539327)) (node (lf 1450033) (lf 122610110881943) (lf 141303956185273) (lf 136354877866086)))) (node (node (node (lf 17717067785) (lf 12550824099) (lf 104576584825608357357961242) (lf 141304224522429)) (node (lf 119309428007061) (lf 8523341871) (lf 1004422578034032798) (lf 3227927)) (node (lf 8191210140627843104918) (lf 1035945575865442498) (lf 16175145189) (lf 3391845)) (node (lf 11745468587) (lf 14027448519) (lf 140203907735727) (lf 1736788))) (node (node (lf 1695919) (lf 8120639513) (lf 8389369947) (lf 141304358756543)) (node (lf 102814874558611) (lf 4228259873) (lf 6778806307) (lf 3178801)) (node (lf 11208532131) (lf 1044953874766020804) (lf 15235375275) (lf 3359091)) (node (lf 90673421238059478307651620) (lf 16174948557) (lf 1657386792661942320) (lf 138550948364346))) (node (node (lf 46731190509587) (lf 94905178124557991190806554) (lf 139103053717709) (lf 3195139)) (node (lf 4093878293) (lf 13624729795) (lf 1603336999258325028) (lf 3162439)) (node (lf 94569275629730) (lf 1679437) (lf 16980517101) (lf 3391869)) (node (lf 4228243495) (lf 1531274456545656852) (lf 811059) (lf 139652339056726))) (node (node (lf 10256777031044749778962) (lf 8389107771) (lf 8523603999) (lf 3244301)) (node (lf 2214846487) (lf 15369674949) (lf 131407143297191) (lf 3359063)) (node (lf 1035923583082487970) (lf 14832738501) (lf 69826572574823) (lf 117657945423896)) (node (lf 62125695672361) (lf 118761685827734) (lf 140754200363192) (lf 138554572243056)))) (node (node (node (lf 630813) (lf 12819308695) (lf 122610379350219) (lf 139104060407996)) (node (lf 7969822190145161576584) (lf 11732696719070832476190) (lf 6376104017) (lf 3162395)) (node (lf 2214830105) (lf 13356277897) (lf 16712081641) (lf 3424615)) (node (lf 11745452195) (lf 14966972619) (lf 17114718415) (lf 1884262))) (node (node (lf 1812111379) (lf 16711622809) (lf 6241820749) (lf 140754602934462)) (node (lf 120407194820755) (lf 1441185969645944864) (lf 1876195) (lf 3309885)) (node (lf 12013854883) (lf 1044953874766020744) (lf 129757540335786) (lf 3252619)) (node (lf 15906218155) (lf 5704933443) (lf 141303419347121) (lf 125358553464916))) (node (node (lf 86321931657363) (lf 103916399648923) (lf 1135028616763703452) (lf 3350935)) (node (lf 10805813403) (lf 1613893) (lf 128108474179749) (lf 3162443)) (node (lf 1368103) (lf 6241787981) (lf 15906676941) (lf 3506557)) (node (lf 16040468655) (lf 990910679573102740) (lf 1851570) (lf 138553095848026))) (node (node (lf 14429659287) (lf 8389107741) (lf 69825364451407) (lf 3162383)) (node (lf 4228112411) (lf 56630687883331) (lf 1071984270166769830) (lf 3490135)) (node (lf 31339370061861) (lf 1695823) (lf 69826572574767) (lf 136349643374616)) (node (lf 97318524526761) (lf 119311441764505) (lf 8389615707) (lf 139654889193596))))) (node (node (node (node (lf 141841429446674) (lf 131953275027624) (lf 14564368537) (lf 13946306041455445753914)) (node (lf 1253401) (lf 138551150198956) (lf 140202699612375) (lf 3326223)) (node (lf 14966595743) (lf 15503777987) (lf 136905372803303) (lf 3318163)) (node (lf 128105521160359) (lf 5302214727) (lf 16175194343) (lf 117659019165736))) (node (node (lf 1679533) (lf 104465954128022) (lf 122060556427418) (lf 69826438225983)) (node (lf 32437673615379) (lf 140200551866527) (lf 193520355475488) (lf 3522847)) (node (lf 10805805208) (lf 15637995657) (lf 16040960227) (lf 3309935)) (node (lf 7315234859) (lf 8781650092566125297862) (lf 1974385) (lf 116560715481146))) (node (node (lf 10134659219) (lf 33539064487963) (lf 68725718556749) (lf 141304224751857)) (node (lf 981886983818403986) (lf 5033730115) (lf 1859779) (lf 3440961)) (node (lf 55528088969251) (lf 13893214411) (lf 62129722662957) (lf 3473785)) (node (lf 15906349229) (lf 6107586627) (lf 8892402629997261095088) (lf 139652204838996))) (node (node (lf 116558702747794) (lf 855787295844221082) (lf 6376087631) (lf 3383707)) (node (lf 14832378013) (lf 1459221259950268482) (lf 1062977070777794724) (lf 3178833)) (node (lf 11342766243) (lf 14027432139) (lf 132507057823917) (lf 3441023)) (node (lf 16040452263) (lf 52232641470535) (lf 25233924152) (lf 138553766936676)))) (node (node (node (lf 13020446866) (lf 1532083) (lf 1794139) (lf 1711436586065559612)) (node (lf 10330428900450345582600) (lf 4228341807) (lf 140202699579599) (lf 3277077)) (node (lf 12819095703) (lf 118211393151171) (lf 136904835915945) (lf 3490145)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 140203907735783) (lf 136350717116456))) (node (node (lf 148439304618014) (lf 1515577) (lf 1810525) (lf 1720444884026638398)) (node (lf 10404368998033204142098) (lf 4228358201) (lf 1859683) (lf 3424553)) (node (lf 2886000675) (lf 14564237449) (lf 16040878283) (lf 3441009)) (node (lf 4094009381) (lf 1513271052884099148) (lf 62129722499121) (lf 126456320278586))) (node (node (lf 801725406134829203) (lf 94905178124558541550665770) (lf 121510733455517) (lf 141304157634800)) (node (lf 2214830101) (lf 13356277955) (lf 59930162274341) (lf 3178821)) (node (lf 125905424130211) (lf 14698537163) (lf 68726792429613) (lf 3219847)) (node (lf 4228259887) (lf 1531274456545771588) (lf 1007699) (lf 131955757547606))) (node (node (lf 47830836387863) (lf 1548349) (lf 8523604055) (lf 3326217)) (node (lf 8117414157133615939732) (lf 125908377182403) (lf 1612349146651181094) (lf 3391829)) (node (lf 127005338427555) (lf 14027432133) (lf 139104127590573) (lf 92369177608216)) (node (lf 3288719401) (lf 122609976533143) (lf 141303956054201) (lf 138553901154406)))) (node (node (node (lf 11342651529) (lf 12550824083) (lf 104576584825608357357895706) (lf 140754468831452)) (node (lf 6789122479188201341064) (lf 8523341855) (lf 1144036915530088606) (lf 3277079)) (node (lf 1318945) (lf 14027382981) (lf 16712016101) (lf 3424613)) (node (lf 102815948431523) (lf 14966989007) (lf 17114718439) (lf 1753174))) (node (node (lf 13825851550) (lf 66524279021593) (lf 6241869853) (lf 140203773386943)) (node (lf 120407060603027) (lf 4094107681) (lf 6913024067) (lf 3309873)) (node (lf 11476967587) (lf 972891882010476680) (lf 130857723248842) (lf 3391859)) (node (lf 11879686315) (lf 131955422773452) (lf 1657386792527724592) (lf 139650460008506))) (node (node (lf 46731190542357) (lf 105016045559979) (lf 139103053717661) (lf 3219847)) (node (lf 6241361941) (lf 15235342531) (lf 130307766132963) (lf 3211591)) (node (lf 125355601207458) (lf 5436448843) (lf 16175177933) (lf 3416479)) (node (lf 7449468967) (lf 119311307415701) (lf 679987) (lf 125358956118106))) (node (node (lf 10268893331) (lf 68723570860077) (lf 52232909938767) (lf 3260685)) (node (lf 4228128799) (lf 1026937276964839618) (lf 1071984270166999238) (lf 3408215)) (node (lf 1384489) (lf 15906480325) (lf 62129856897103) (lf 125354526933016)) (node (lf 7583703085) (lf 122060220711062) (lf 140754200232120) (lf 139654083887216)))) (node (node (node (lf 630829) (lf 12416508055) (lf 122610379350171) (lf 1153060608667254972)) (node (lf 7969822190145161560200) (lf 12819325103) (lf 6376103969) (lf 3195163)) (node (lf 270365) (lf 14564335815) (lf 136905372803241) (lf 3457383)) (node (lf 12550791339) (lf 16040714443) (lf 17114718383) (lf 1966192))) (node (node (lf 3422724115) (lf 136901614182553) (lf 8389369941) (lf 140203706269886)) (node (lf 120409073901723) (lf 1441185969377509408) (lf 15369789603) (lf 3277119)) (node (lf 15235080355) (lf 1044953874766004360) (lf 130857051963562) (lf 3375481)) (node (lf 11879686309) (lf 5704933395) (lf 141303419314385) (lf 126458065109076))) (node (node (lf 117108257235091) (lf 103916399583387) (lf 1135028616763637916) (lf 3449251)) (node (lf 10537361557) (lf 46734412128323) (lf 1062977070778040516) (lf 3195211)) (node (lf 56627600613411) (lf 7315529805) (lf 15906676909) (lf 3539325)) (node (lf 11745452199) (lf 120960776315028) (lf 2039929) (lf 139652607492186))) (node (node (lf 10671546515) (lf 11658900734477227884572) (lf 69825364451359) (lf 3211535)) (node (lf 4228112407) (lf 56630687948871) (lf 1071983720075411622) (lf 3359067)) (node (lf 10920724719606218145828) (lf 5436465227) (lf 69826438291535) (lf 138548666662936)) (node (lf 132503030849709) (lf 16711885015) (lf 8389615675) (lf 132503030849709))))))
set_option maxRecDepth 524288 in
private def p2314680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c617984de904f09b413280e1104d1b563a686d4935f05ac11249ad82e208b24d5c44d0c3626a62138425038e03844d3c36d00512696217844d094e11943cc49758eb21c3422289750c1d268e241862c93430a84426499f88ae1154014495588622552236c46d09560e041f4499d804a009c14248e3847a01f4471809d13370c9c1fa499982260ab239bc7370bb125f6151897c932f1654152863a932b147c4c9c23b0be9264630b85cb01da0704142487b8a3a21ea4c7c3fb07bd263615584910c79262e08783f68cfb1d3433e49898c9e18e24c3c54709a526163208638930719142f949018bf624024c0c5fb0c1525fe0fc85b692fb083c11646f18e8a1bc238bc7450e2d25ee29a842c92f3175c1e849418bf6150c45d89410c1525de1fc881292eb034425349738a6a09b24b8c5ad057d25be10980c292db165c31c496b841e177237dc3e909da1c7c37d486390c61c6a4b4c50d0be5259e45d88f70c59259628685f88ca7150c329489991321ac24b1c2330bd11cc6399873092c30b744afc5e111b20f3a4aec515113d256e234860112752566149862a926724cc15c46818d0200ba329c6530bc121fe43f85e08dbb1d3436e83428d2f00bc34187250d2e01ca4abc121095925564ab87450e1a25524abc7430bc12556234891c92a7129c4588951856617a24a7c6f50ec61c2448e494d9152129a387c7110e1d252e2c4863e9293150c26849478b9e0faa358c5ff0d612516151863a9287178c2a186529283214c3a9472b8ec61caa49fc5a50a6d226644c8758927b15d449dc8af0c5124e62fc85f70a3a192a49bc4a70c1e1d543854935847a0272425c4c9109524ce13785410c31239e03e88e685630ac4253493182f216ca497c54109a124b61ff85f891ef1d9c38ec7450e39179e47b85e69257130429b492980fa0272493c2350bc9249625d85dc924708d432fc1210bca129c32f8742924309bc307491f83f2060248ec121094d246e04c821d013d0b6616c8352923307e42d9491787720f3a48ac2f90671244e11d822892230ee41e8490f91ca134a486c84109a5242e0b884fe92130a4c43c49078c861862482c2931207048415d46cb8c86185a332c6650d95240623786289017202c38b48ff877a0efc40d46558e9e1952417c1210581195e32b82e1105d23f608f867f8cfe00ba47dc1af03520b0247cc121095520360ae84ee8ce319c40104653901a1d0a328c6530ca123de3a4866307a11c9e01785830d0a1c1c39348f58e9a1b72144c2d106d20bda143c28900460a1a479c61b0c32115c2b448f182d60632477c16f09f123b61b6835291d70dd417b482b88a620aa474c30b09ed239e1fe83f491cb21042f048e381ca1d841f948e18e82178246fc8970bc123762a084de91b7119425348d990e21d0246bc1c300510c7604d83e1063a0fd246ac23d0bed234e30588d190da1d4a467c4030bf1233611e88cb881617da464c589108d1d8608381228ccf199c3b088b08df31d1437c48c78ec61bd2462c40b0bf11afe34187250d7d1a1e25e85dc870b0e0c1c2465d805e197434348c3857e16b425548c18bb614e245fc0c108591bbe37787570e1522f62bf86288d5f1d14357489f85ea137a2b4c569113d22ee2ba88b9896213b245bc4b109e122d629185f4916712c42ba84ee9073083c41c48b188de18b2457c7610cce1cfc2f048ad891e168431c48ab861a13da454c86d0e11229e1bf8342914b079401b465f8cbe1c32451c2f909d90e161c2862891431bcc31447158eae1c5244fc56b00511a6e388869a913b22542f1489b85e20f6a44cc5e3112f197c3a1469d8e9a1a7244ac7430e8a1b1a449c62d072218aa448c2bb085e09bc30d469f8e9e1a7a447c54310a121be2f2886f0c5922361f4838f0c511ac613a860e8cc31984358488b890a22261a7842c910f15bc01448858b1e18ea441c5e71103183c43fc7410eab1d5c3aa487d87f617e243dc3ff0be521e6234862c90ef118c1f9487586a210b2439c6670ec218aa379c86f0bc9198e33186f290e31d5c377486f8e7e21b63b1876090d71d0c3a2872e90d3121c1fb4867886a183a432c4b109a9218e333873f0bcd218635886610e8e179a42fc55b0c31217620285f290b70bfc1f4839109d9216637c87450ecd215e18684fa8db31cf436c4477878211dc17f83e890ab0fe41fa48538ec61c6a428c4b109a5213e076845f06d60de429e436d86d60db21bbc4e309c20ddc2b38028909b0e8c424484b834214fa424c1e9006d211e322863886db0db430b425d84ba109a422c4bf0bb9210e2c986430c71210638a87570e811c7e399871e907f03b4133483d84ce044c213483b8182109a41cc2a304cd20de17084d08e33198438c4835854618fa419c20f04cd20c626085dc905f1954003482d8cce1bd41f4482b88a200a2414c2830ac1209e29c853f038e0db4014482585460992411c20f04c92086320863c903f0d2c014467f8cfe19ce01086570ce519463288006903b131c1a8853c9037001c01086510e9a19c240cc67d0e9a1b9a2b0c5630ac200a240bc34f102b122c21248018bb62002409c30d07e12046003802f0caa1d3c33f480f8cfe00ba406c60b1017197c3ac48098bb2178c39a87630e7d201e16982d10a6d201611c809c900701f41fa480182d613ea3ffc0df0051) (ReplayFast.packedGroup 6 0xfec2fb88f31483048439948f387f617dc11782bf057607e413788f30f3d21be1e486588e430a4c119886e8aa315440108720947f283c2f14a3d87f617ca51dc3fd147301f41f94a37878e1b3251ac16102be2042519c3a90b9128c627184df145f07140aa4a2d80fa089a515c1f90dfd27164cf86168bab07e42da4007800e17543d187a5138a28aa416c82d0e7d28ae3d0879912b628a62b984bd0ab614dc30b861906da26924e2c5171389289e17380590d221b4a4e2c4bd0ab6185c30c84df06ea2696076845a8bab001c42e85d491c319943b6485d8a2e2172333c4bb0a0613da2eaca250f4a1e84333879683a71b3447040078f36124c12180070baa1e8c3cb8a0b144a1e943c087a10f320f040e985e112b61d0439f86b90d9a231c436820b041a0fa41f5862d071e03fc14c82490d02106c16486588ccf283c2f282930cce1cfa2eaca0b0baa1e5a370c089094d17563cc8a250baa1e8c14683c10f4a1e0445881d30ece1d943b4876b0eda1be434286b90e1e19941f4820b041a269432c86e1138a1044252838706ae0d0a4e2c731129d269617e86a30f39253e217861b0c2e09bc2a085550f3e07e44e282bc8faf102446a45d5878228943d287810f46074c14988b10ece1dac3b686f90d0a1c3c33283eb041201ac113822f0e6601bc09084ab08da0aec15f827103de19f4253835d01b219c20e9c3c10baa12cc25a829311621d9c3b287690ed61be435986b90e621c3c1f481d3085e26944cf8411094a105408f81a506ae1b8e055881a83a7186c30b826f0a821554128824f0f3e02a405589190cb20e3c0e986808d4710144b440078d460a3451480070f25198e35086e30685001e50d80068bb31f2c23287d6800f001c3028798800f001c3cd87950f2e0ee43d087990bc21d0439f8871118e0fa451583ea800f1e6c3ca87970f320ee421887a3130a28bc2ec88710d721b341e883cf082a1044105820d05c60b840528651000e1a241f4894f00b1176621883b90dee1c2c1f483eb094a129c1c08a2d0dda198c3538415082202ac1648357144e1762517c4b10b2e1e72516c3d101121dc420587330bed28a6514879294571ae421883d108220f3c01d82c906b2001a514c79514161e5c51287990f360ee43d2862d08621d9c3b286f10df21ae41e7891107d20fac20882e305c200ec00346a38c7a1a8c3c94a17942e02b2511c23d0be91a8e5128a0b0f4a1e543cd87990f2e10c41dd8a2310e21ae41e7841508220b8c17080a90156001c1f486a30ed618b4314829904920e2c40786cd096a1952003c387000e1b34513c20b1439001e25884b5000d289630186050fbd288e3b28a0c800f0e1c18180070db5288621e8a1f85c60f3a50ec3430cb21b8250dc79908ca1e5a50cc7bb08ca1ee250bc69f101d285621887410e9221c435c86cd0e1e0f4420a8411096612d4252803d06fe2042509c6df068528461e083ea941f08cc3c04a0d852618b2505ca0b08d211bc3e44a0b8faa11943ef4a09832a14ea503c4350fb528162478a03892200da500c39707420cf2413c1a1104d27fe1d683ab0cfd0ca6194832d0b8d05be0b784fe93fb06844ec853893f7276429b49f9806a0e7429f81bd034527de28484f693eb0e8418a49f3821a030a4f8c3a50b4a125e018849a8927125c019849293df16e42dd85368f5717fc2fd87b68ec7131c2ee4757822202123a8c4350f911d3e1f080eb07b51c9622587248e9b020411347458bfa17fc3d5473d8bfe182c39dc5430f351ce629b81bd0ae11cde2ee83df07b6012c17787358422003a37ec1370df91cce11e87708e4b107422781bd00511c462028964863b101c2fc807d11c60c72383c35105b51c1620287018a2e17e20dec537037a14fa37fc12104620b0237ec1b902a91b060a5885080431b0401040078d82001a34cc6c10d3119be360866e8d231b04348402f8e0e00ba33bc7250ced196e392865a8dc71c9437146598e7a196234ac73d0d291a3639e868c8cdb1cf433646df8e9e1b7a345c74f0d151a4e3a686928d0b1d1434246cd8eae1cda06dc75701b51ae63ab87008d671d5c35c46838ec61a0a353c7630dfd040e36681028cf71c4433d46a58e221c12351c7110df906d639981b48c0f1d4430345d98e761762342c7390bb11a0e39a85d8836b1acc0da41038d4e040a33dc6a50205036e35180da805f1a1401746778d0600ba010c67b004119d633a80208cb719dc01040078cb6001a32cc659000d26b610889ac938708fc4e149ed8bf618aa28cc5190bf127ae076846113d3009c14549e7869e10924f2c34f0a79278e18984fe93c30d3c29b49df869e13042cc8536874f0d3c1d349dd802e027a4edc10d04cd27662ab85590051275e2b0861893ab066c132467d8cfa00ba4e9c4750c5919e601087070cf127462e984d0939f10d43dd49cd8eaa1bda4e5c5fb0c19272625887bc8d7f1afc01746558caa001a460c8c104c91b463a786d080cf012406f8066938f10bc30e413d827a04ec13249c5894616da4e1c017081602724e0c5fd086a182a4dfc5970c7d26f637a85e090330ebc40c802e9377068413249b9890e18fa4d9c5190be91cae2a189b28e371cac38d49b78a4624b24dac5230bf1251e1a682da8e870f043dd46f58e7e1d8c37a87430e8a1d9c4a38628936716cc30687550e59)) (q (ReplayFast.packedGroup 6 0x22c42318a490f2d02be3d087a3152e1e542f2874b0cca1cfc43687470e3e1d0435988710f4a180c3c080070c9a169c14989550242241431688930c5622c415f827304e211d40f782df101e1974000800504161a7c36d8729015e0c0412a8133025e13c42c14a9b8a8e16ca54cc4b902be13ba536c5730aea1e74260855b0a0a29b429c4a978f421e9430187810e42118c234846f0f321e5c226842707f22a2c5248898952b109c44c83e2952711341ed4a918a2a1382547c3f907b501d601d8074951b12c43f84a8b889a0f7a544c40b0e012a1e28b84e0950b14742fc49038ebe199448143c387860fa2541c09b013a03940914a8187720fa24b2c40b12c924d603e8403126929fe205850d047a17e2166c2cd060528363018a0c94fb14dc53dc6130849204e1ff881294f31a9c3844a77872a0eda53ac4c10bda086627c82190bb929ce2028480946728cc2124a718aa6137a537c4e50dfa14f2536c6fd09c129ae1d684a494d3084c2ee4a51886e2942533c3ad0b6929961088a6389921772530c21110892946052841494670434215435d89560d7425349cf82e613fa484c16d0449226606f804900c9224628288aa84ef156c30e41a78ab61392003c243000e1eac3d281a70f3210d44e78908834f001c12187ab0f4a28cc0d382770eda19943ca87d70ee2226420285f684ef001c12187ab0f4a28cc3ca81a704ee2834217846308de22443cb427794661e5413b87710d621d7c3328a511419297e2a786c094a311bc3cb83fb0bee226611787378526240a13bca330fae1e520d3c1a70ece225c129c5e10f41069e3d0800704861eac3d28a330f2a29440d38a0c849f018407741a78f0208dc2f287410d661d54207846308ea11cc2378797113210bc22184450e6e18ac52f880f0d3e19cc13b860d034e093c129820d015d1cde14c880f0ce609dc306854f0f3612f41fc873691331e0411b889894bf16044bb879c94a31dc45198795141a118c2378a3b0f2d2426484879894671e04519823114a21dc43d0843f052629544e7c9cf0ec92956458862d14aa1e5a528ca0f146728cc3d08293147a1d4c3af886d0cca22c4316879708c6294c3b8890384ea240a51ec43f0d6128ce21f8898939f1d54358494f887e273a499c34300421b921abc35709491b0e21786c291ab0bd41f048cb82721772448c3fb147a0f6c446c31b07e11a4e3498072878b00ec1e283ea90e712f427246c385ea0f8a240c2f507b501061e2804107d50f36240888c870b0e3c1f441f588e60e12003c243000e1e943c087a30c060f343ca844d036a07d43d084630e410f363d18781079a1e841498a510f361b0c117823111961dc2361c6030d8618b43b5876d0e1e1994439879711aa1dc40908891094d21ce1dc86030d8618b43b387690e621db4332876b0e1e1be4357824307d20be4499857310e6052c519879f03f215f415c82bf04e604644a789ff094928ce2aa86190c2e10bc41584a5038228ca439c57310e61e7c0fc857502fe1e740ae8991898213fa499c243126621cc3cf493383f224cc48c487390e621ee2aa861690e710bc22984a50ad20ea430c851d13211b0e301846308de1e5c0fa845311aa1dc40908a5f0d8621ec4394a5f857e0aec0fc826f0f3e15a430c487b90f60ffc4b485c58f3e15d43ce456f8c3618642b7882a879b180c3d18781052617142f087410e8e1cfc3a588710cc221b4332862b0c5a22c41c8846308ea1e5c50783cd028e052c1de81ef057e292432bc1210ee10ef633e880f14860ef42f383cf05c60b8433880550ca90f36438871503a2203c524877102420aec13982711496014c1e68656948f142445545c58f021e6c50785e50e7e1d2c43686650c5618b42b98463148e186430b826f10560ae40e081f90b8a1e7a16fc67d101e290c16f83bd0bcd0b7e02b80530ce20b7c32a465794ba1a0c26a820b0cad297625a84b30ca9296e2378a28877b0ef41df865494b312f42704a578276068a52ac46314a7100c51c4a5190be156c25e85170c2e13840e1882a92c310bc4b047d587721f52527c07d08020c341fa4a4d862600da0e8c1d103ae05fa525c67d101e19c452182e307a90b7e1de82df079d171628a85c4949301f420083f2870b0e142524a4783ea114c2b04a4187fe0cfa517c4c9033214e2514c3b907d5285608c82ba8883110450a4a2587721a1250ac11f094d26ae27184df026a28ba4d4c4bd0abe1392125c4bb0a021382124c545075a16c20fac61b1352185a0dac44d0c36185c0e389ab036a03a4014836d085601244f941b5889a10141ef4007944a001c3d287950f021e8c3cc81b50f4209243cd85e10f3211a439f886d03e9092621883bb08d217843a0873f0d7221b420a862d01520a641248a14836b1e543cc843108d206d43cd824b0ed61c3c2538517148217d2125c79908d207d65148628836b11a45238a0d041a082c21883bb0ece1d943b4876b0de21ae438783cf082a104425282e105c6092c052824706fe19443738671075e052c2a381f50369291e2348a0d08620eec3b387650ed61bc434286b90e1e0f3c25984b5082a104425282e301560dfc50e4a458b0e13da521c441087a19ca1e6c5d3079a1352479c3bd077e194246ac40311a9001e0038a250f4a1e043d1879908d20a4c316876d0cca23cc39087a091e7) (q (ReplayFast.packedGroup 6 0x152c0fb85b2899b0ee44af448380a2025a173c4cd05cd0e46037848307d50e161c88384879b231c43683cc91bb1d9c3b286f10eaa23741e74afd8bfe09d43064aa786a2109218acaa709550b5e16b831495f706b415c4187845a061c11344d58bc2210426a4af9818209aa57bc08107ed033e06780af815e0eba38cc5430e32134257ac8c705392bce16982f695e3030421547198e321d6c3054aef85ba137a46ec2dd11ba182a576c0210ce61bac40780f9075e12aa356c46f1245059619e872d067d00be01786ad02c90bb62ae82ed0a6e0e8c16d41e5845207941134aeb834214f2437c46f0c520fa41c783029033006419c46a187f60f6a32cc37901da00a21e3c3c710dd03f635c8601082219ec316838b01fa00f406581d90cee1a0440786a10cb22974056820b0d9907d630084690bc21d0439f874912b6257c35c886d0e1e0b8c33d862d03ea129407e81d91031285e1408618819b106c20880fd019a285a574c61b0c2e0a0c2b44ae7893e2252482c905084d2b961d6843d15ad2b8e074806495c307dc33f43c3858a0f0a134c0ed01c609a256fc60108f218a256ec45713ad2b6e1b4835284b706ec12d4887838208120dcc1b903450e0e1c1888695b3120c14b862e95af11bc2524ad58962236440d8ad515ad206e42886c110352b5e51a880f02fe06b43394ad582c2074427748d98296206e0a3881a87a723641e94ad38982166c4b34ad182ba07ca567c5970c752b36321863a8d7f0424042429d878211941f441038d7e0a72054c0a90522040a0f9c1f3029605fa565c3bb0862257a564c08304592b1e0e58174958b18840034ac187822b02561c3a906712b0623c83ea957f0a5c33f4abd8c0211e43164abb878211941f54ab9887e245a55bc425156b0e9429b4ab38b3a122c31f40f981ee03e43164ab183b60812557c63f0b7218f20f2c1e502e92ab60f381748d8b1d543624aab822205d41164aa983aa073415c41a7897a069a553c5af05812a9621d85fd0c1d2a8e1dd843b07a12a860d482b8953f162432743fd87fa0f8254ec19f04d92a5e1c684ec94ef067c152826c912b179444a82ba94eb11341f14a6d88d218043168415051a028413346bb8cb61aea490c92104cd0a6e301829b13a5295615f80d10571034e52282bb01a6033c4884a4581b20354488498f8af611cc314425b84b6068a4b3c19f0a7125663018958899b1d54266860a92cb161c52344cd90e21b3426683ce921b24342f14941822604341344117822e025a498c1f902fd242619d8a77067d24161ce842a91af153c13d86109123157c2ae802890230bf417f88108ed3186430b84e101da235a396c2cf06291c6e13381bb04d9046e13e811b058104ce2608a44820317ec2a184b10aea04cc314810109da250438e872f093a16c2080c5750bf604cc315871b0c5212c42a181010e5e1cb438b875510a21344305860d06c203640d78890820317ec2ba81330c520e34315871b020212c42a185b10cba1b6c3b484d10e321d6c24e860a8ed30e34162846f060104ce2ba84b10bf6150c3b387650ed21c5c38e87550e62214426888b30266182c30681af02560d8406c86ab8cf21aac0a648918ce6224238dc5750a8607540e788b30e3616ca448c38d110f0404407482d8a361cde00b833a8e530bc4547447d88fa22f2367c58709f119ee1dd84148b07011c032431d90fe183216fc7530d4e104213cc5e3077220b20bec603053215f4315417b8ada221a057c0210dd5028e25d8890800f001c3d28781014602bc18e817b08c611a423a847308de1e643cb82930c0605f41ff862b07e20c343ce8581101e09e43af86650a060b7a13cc6b104f210bc221843f084a109c3398795069606943ff898e82f70a4c13a86030f0218b43b387650eda1c5c38e87550cca1ac4306842f087e10d42a087950f32140c3b8840907b60b7433d87330b061e742fc851302f61e6a33dc771085e10241ef806300be0f6c2b98807001e132429c85370332207a2c1c5070bf1140e118873682fb1d943aa86b1087e1e54221842f0c0609d430682790eda19943b3871d0e2e0a4c53984050f360f6c2a782dd0ce605f4281879d02f712c443284ef02f205ec15c45038b0e140a0bec2930ae6140c3ce857f0b0221944078119057605f415e450394ea1c4218ec0a30c12192c00342df94aa1dc213cc44504f2183a128c2111211022637c86f11452022448841339166150c4988850815f028c3048649000d028e3d286030f02001c3d180af0c8e1e7c14980a308c611bc3cb81f907fe0fc417c830d0f3a15d431587670eda1c7433288bb025e1e6c053c7710e662a22051c781026608bc14981f90c0618b43b68665025e1dc43b487310eca1acc3b3871d0e2e1dac4b28a890f3a1e6c2ba8a9912ce12c412488b3123216d40bd81610a8e0eac43282c5014e1e540518119057a09cc33888f30ca2083434240a3875605844ff8a3504e6028c1068250814f0f2c18e82e50f2e1b3c33e86510232029c038867a84ab140c27041338526180c316876d0cca1e040fc82bf02320ae41388273025e1dc43b487310ece1abc09985b5075a27fc339866b002606040b0879d0e662592099c57d0af629b440789ff0f3619cc2a285b6825f08c409082be815f1e8450787a10f4a179439f886d015e1dc414986030c5a) (ReplayFast.packedGroup 6 0x303e174800e981b2f942134c0b91c22fac5ac803503d2201c007832d06360f7c06f8047084e2154154849a98131f943fd8bf78ff22fdc3f64beb85122fac6038037084a27e41d28af3004e2d8a603c1e914122d8a602c037073a2bc2601c4d912d53006242803697ff020400745038a062832042c04d01092f9606f8be497fb17042908157050e07225fdc42b17f3030400740df8092037a5fbc1010fe52f3e4578bee91c32f3c5ac8bf7006d17de10e864b0bed140e470850297ef13245f64bf5854a2fce153803697e31eac30187b497df18b43158bd70aea2f625f6c1e903c214e25f5c113021610a25f4cbe70f6f001c3db87ad0f5e04043d840df81be030a5f3c0070f692f9619683de979f0d3c5e743d387a617825f1c7c107721f3a5e7cbcf006a00cc40a82ac97c31ea41dc87a6911b0cb44464bdf887e1ef25e9c7fb0ffa2f4c3e344d58ff613543f44bdd8ffa11bc3e94bdb88de1f2a5ecc46f0f992f5e3fb846f0f9d2f5610381c897a710fc4af4bd1897e25aa5e7c34f15d52f3623787d09797193430b4bc9850600a25dcc5410c1527ee014834b13f5218e4318b009763162c2c680369743245c1e783bb0f912dde1068682967f13042cb88aa8dc72cfc15f40a5814a1b8a5aec07704812bde1098734940729a400749e389ea22b624785a30c6a18c45018491091e22b40b989e30bb608445d849e382e608b45dc83ef02dd22b6109803702e62d722d1c59716ed13d627a85a3115913d657b84f505520aac52644f595ee084c31f84f516b9168e4f1863f0b4626b45dd83f693c70aa4155863313c6293400784c31742088c27f48ad915a2f1e5a6863c978b1a740564acd8b2a2b325aac3f916a92f0e0b4822c80cb0f843a78064978305a41154bbf8a220c1c4004ba1806e0c3c5d044fd8b4213f25dec2ab00f608aa5ddc311001d168e04185a297732b245ae85a3174a2ec65d8800e95930aac5644bb786262ed614f8bb3854200da5d8c31109fd2ebe0ed85c890930e9408988488b37166c2cc8036975b124404184f507ed2eae1a88b6a93c705c426280370b42278a5d4c27313fd2e5e327863c913b22745cb4ba7831a062c0df8204974b1314261800e97471d544e045a38b42168c01b4ba1940a0fda06ec09701ba048a4a9c9970c76164c01b494d82d608a2158c46f0bf610fc4a9860f129a179439f874910da1c3c15888b0929b11bc15782b7129a22c24a9c43f0bf611bc3ac87530eba225c436870f12a5106621d8418973f17042dd81c88bcf0eec21885e6903f109c21280b9103d2e7611e823b0031275614089d49737148c202823b0bf12e6620289838a3a260a5cbc1f9025d06760ce8036972b168c31d4b9385060a040144b918c36185c141817a8e4f18ac449872695f706cc57d4aa1835e2a825c7c0c50052042c140819704c92e361318b609717131c5c4c4c9001d219e207874510cd2e1e02f8b10970b10c43ed4809877220222c8c5090b2213f618584fc925308e44944b838aaa14ea5c0c44f089600a25bfc0e707bd2df62458b7b891a00da5bcc50d06720cd4205801896ef18ec31c88ad02262d2a5bac5610a711d3611484fb0e9a13e25b9c39f16e310b4434842516df038c59949db8226276a47bc57511ee22ca3efcb6f0ffa17f43ef4b6f8bf618043ee4b6d8b9a24325b5c53d0a6e078c0d14b698b3a2d9e1558036953707dc54d4b638a6e2d8c29d4b658b1227ec29d863b16c713245b0c1e103452d7e17a848109be138c3a78379038a00a21cdc39b05aa0d4a42bc51110ad2d76040822c96b7085c4adc215001d07d64ad8431077615d40fa4b3382122cca5acc11316a12d5e28084f896ab0c241f84b53848e10525a8c10b084d2d3e1d585b0969b0aac5a5c2a9006d2d262c98638968f043c0274b45887e11bc1dc85fb0ece1d943b586f10df21d54387891712220fa44c0860f15ae0b8c06a82ff0a9e02ba5a1c0070f252d06080879e967f04644ff48d192b2234457e4b3d95fa2cee4688a0c871721b4353862d0c5210440ec838b0e4d2ce623284a4966f10b421280e301852cd60118460966701340614b318c7a1d3431c4b2f896213421c9c367085a1094071837108c10d9e1c98367076d2cb6144842d084a038c1ba8460965705a41124b2982460494072801701352c9e074828a827708ec136813b02e92c8e1548b22964b123c2ce86389647167c31d4b2186760cf41b782f68e9b043c426465f83ce00da22ec2330cbd0bb626382ec88b3084c3a6434588b2009422e42ed868a0bb2528c60514a127e61d289f888fb180423e416f898a05ba575c4c915d5295e2cb8990904b083c412425b83be295a0dcc14104b504de09b81b8963f0cec1ca833e91d323a401b46bf809a1afa58ec15509c923f608c88fc9637083c1518224963300240324b17847a2a2258ac23f0bf106ae0d781ab02fd2c4e10786868d771aec13f4b11880e0f7a587c1a10a7127462e684d0916b21c438a89d082cf059c11244b5847622d2095c4b50256134a586c58113da07545804b0b8016019247bc8f70c5d27464e883ce961310fc4c049cd88de0ee421f83e9139a2602583c2e312bd2c161b2835f09592c0e0d581fa960312c42774aff88d218a20c7c5470ce105662aa861c826b063c0c6813502b1112613e84490c1d2b860f88ae08a97)))) (q (q (ReplayFast.packedGroup 6 0x1eac55ac60f155709d43c9404d809a003a546c7b5087e1e9a4f9c7d517a5279614987ae92df2f343fd47d58faa1f1a402c34f156d1fde1a78ab48ca714e432f89e486571dcc5158784820b306408241a3887e1ee206bc3d301ae257a0cec1f90f1105be01b816f001d041619586ad1556185c326832b0d5a06745198289065a2a2c198831b155606242468bf7084e14940828109100a22620cec32b0d5a2aac0c4819d0a4a0cb418d81a30c3a2a2c30b8c0d01be03a43268285120a18c40dd8c4116ea176c621818683471ab417b8289004a1094215896f0346122c01b859f1801166e0908314833b0cac356818913be0674606832d0636166c5fb849a87b314dc0f1853c86572aac16e8c3b0a22194c1958c0908c617843a0873f0e2a21b41ec87e9941a1e4a1ecc7e9151a1fda0d1c8eb05ee0a240128027085628cc59989f300120fd44f8849b0a7600d40d1432b98760624196865306360cac1d38c35172e12341ec8c4b9702107401b8c118b3e28221eccc3b065a0c6c19583a7186a194c2468189172e0bc41ef8c110052062401b859f03fb07f40ca83d89823018401b859f1882003a5cbc48d11d60bdc1448025085625bc0424653955630ec2888b97165a0bc418d832d05ba274421783f11812194c3da87f50fa61fbc3fe86030aea11bc49d49d1884a0d3c1ef8c0d182200c42d246538bc21d0438a87550f3e1cf43d6854313a2194a624c59f032a14e2623c0bd001d2e5e5558189172d30ee55581890a4a0c6c5a18bf7937e13044ef8acf091a18c452b853903be00da2cdc4c113be0fc424480370b3614e427f819504b5067626089df11d60bdc14480270a7a28cc0ce8b6a810b00dc0b48225045a08e40424aab8a42142418d832d03122fdc35686cb10f618742dc8c3b05e22a2c4a48c1101d20a141a78a2f03762dd42ed8c45093600c45554c3b8d5a0bdc1448025004e10942158a33187531161fa8c43808e003a620c4c9033a14e261dc5370a7627cc02684c903460fd401a849a833313240cc853c97ef14845fb4c33816602f45fe802896bb08b41128b5d001d2fde5fb8b4298270fd42ee808117112526212894908552fde5fb831b06560e9c0c488eb17021624557848d083a282401b4c11884e1ffc0248bfd945e003a5fbcaf703122abc24685890c760cb429088170bba13245fb8c0105e20f7c01480df085614d45fe4c01851200dc29d842b03be30025fbc02505ee0f7c031806104822fda600cb3304592fde112800f02da00da4a4c10d01bd22fe242848908b200dc128800e90930a4c3d646ad889a23aa26ec20107b305a40f5418983121ab41ec884909b21374543484990920dd41ec851d03120c6c17b8b81065614340cd8949185e132445f8baf869e2ed245fc53b03d2304c1d288bf001d252615282a7074e00da0edc1e103b6072248dc19b0a790f660c483d90d5b0b4c4b543d98312300c4248c3318222ebc29083d9065a062418d83310a221ab23fbc7e90fee25243fe46ad889a113c217828d05420a7c600812312361e943568bf70fc91ab62f0873f10da2fbc2fd87d30d5a1dfa5d7cbaf1876062261fcb5b0bb930ee1078c3b187b13642ee4c3b841e20c42924baf90920cac6088c33170211340c48649175e0a840cd8c39806e2ec41a7853a98030a8460083f0874f122c2ce83a6986f162429c4c35890e0fc2619c8490312300c4754c2f97da066c29c853d069e1692611c82b050215be326856e9837043c01b4c1185460626424818909b213745f68c11150e306a608c00d18222f9260dc8491836062426c8bed184630bc0898725074a300424d4c2390920cb460d818909b22fb421782dd0636141428d8515184630c620e8537074a1692617cc1b031213644248c2f07b22fb461a82ac985f0b74196831b0a36309e2178c2387e22f8260dc18909b2212460d841d0c6e14da60dc84917ca306a440c8810bc1306e0c48c1989b2307a5f2c00b06a22f92603c6f1112e30625f0c7a1000e1e9c5f0895e93cb050c007489d846a22720c4c8490312107460389e4982f044c2458036979f17fc38c49e582260ab42fbc48b16990626613884906360b7419683310656305c1ec844d17020ba46188c23186a06244f28a2f055a2fb4603800f0bee30ca0c4c18913cb07a415644d5833200dc26489e4831310bc14683a7145e30bc45281db17da301c0078991095e176c2108525009e08740c4814509aa2fc45e78c1a9847113428e8c23186b2994087810b001e084c0274c3186560c6c6184c338bb610840274c3185560aa46148c2f874e00da616c5ff185712c438c4c298b3a00da613c849111a044c20e8485184b301c01b4c23855a19245d7c1e9175d3086599842c983f2bdc2ee4c1d8426003a60dc7e50ff21c643f94c198bc21f0c48b87d0982f23ac144800b17cb2f942164c0f8f8a1f4c26687f897cb038c08580c284c3098434348e184ee0a04141825700520da429e4849909213645f68be511c2305c0898c0505d6003a424c84916b22f9460b8c19180a23846074c19853e2f9260bcbe511c23056553883b001d21265f28289084a21245f54c138a3a14342d24beb8a76098c2154be597ca13645f688e117d6304608989f9006d302e089803697d72f9426c8bed16a32d444f3c9e7006d2f9660588e117d62d6401b8be51209) (ReplayFast.packedGroup 6 0x2e5c5ec8b0908e611d4307854d0a9e27ec1ea81cf046e29243bc41cf83a227b40e781d502fd0f560a384cf07aa257c06a88fe93f719f44fd867e8cdb2be433687850f2217843a087470e7e1d5459a871f10da2c24586854f17c12fc62a7827b139519b62f08af9046619b24fdc6e701a20ebc2564707898e1c1a002c7470e3e2f4c258874110e211bc239847502be0014340466d8e8e1c7c5e984b10e821c543a586650e7e21b4330887117e21f1423989fb0cda188c4f98a9902bd2fc63a0871514be2cd43a3871f17a61d545f0c5fb08e611d44078673088a09f43074bd382c2160458049f38e9619943a0871513e52ee61b284d09693066c0144b358eaa1c542a68b2f06c2260257cc1510f35042e2aa8af303360a0440e8269001e132410a89bb059e0bdc135810b006d2bce415881e956f0a54315492f86960dea002c6d90009030e16e892f018512a633983af088a047c2544a158ce61aec50a880e950f112455f49fb846611d4239846f0cda18ac2c086810db200141de89f395f61b02336c23308ea11cc31382951532057c34086c1029606b40d9866d03061bfc009415f88ea0ef2002c00502be0c0427843e785c6153426842cb871a0f9c16583008adf0fe41f8431b81020c14007415189b605442ad84bd09ca14542ad856f03860c6a4f8c9590f25259e035822882a305443d2495b885a038c448415182a21e82439c06d10211fde03b800e8e6b0fdc19183f282a317840a885150fee2fc414987348fef12f45f884db0f6a17843d887af0aea1d0439f875510da18a423185dd0422084c0078aa7104210bc5dc47358e7e21b42e2862a89b7136c06144d78a5a09aa0a8c15109ae25aa356cb81084d16962458b488847099c20f8aae82a314540a88c2317950c6e4158bca84d3085c57c4151897a14540a887f704d22fb460542698fee1ab41a88423083a0d2c4ce895b150d0546082851510e612f4410831b0e6a259c1a5834f0342054429c881f005216945f682688637085c060836b107610b46178bed06960d3c014831b006d259e082800f10430d4416d853707461ab2230c30505b50dae060883b0e36099c2168b8101da0dac230431b821e03ac02742f78b1a259a167c34f0b1614da0dac71b170106260138b34820b030c28680c3036a06244df810484bb00dc05f842c820b030c12e89fb089a14441968ab7020a0b3c0da82dd184d030e0da818913f60bdc41080c285ef27c412e832d063610bc16e80c3186a1e843cb84cd0f29030e4f889f3051209741ba82f7036a27ec216845300162bcc55b80c300661ab44f889f3051209741ba82f713f620ac579881d0376301255bc9f113e60a2412e837513f620ac579891a93f727c44f981b5165927ce60182eb17a5201e2c4880693e30ba412e8189020a2e040cd89f10bb613245fc871a93e32e0429e8421156d06d64f9825d083a0dd45f081b5090e12144f885170a1a2bcc35646ef8dde245a0dacc01091a122c12e841d06ea06d45fd8af313f506d6600825d1702062420f8ab705d206d2600cbe113e609741ba8bfb092e27c4579850d186127c612e8b8105d2097420f818913e12fee28b89f293e3041460089f10e352f8628e89f296d7248c3bf4ab7841e1c6a4f9cbfb05a6003412e841d06ea0b74403881d0fee0f642b98bf7006e123455b89f316d6008c0dd8461180a1ab4288842f05ba2f82602c9ef0c3127ce2468463085e066c41589f3181e17ec3148c070ecd2ade5fd825d083a0b4c1ec87f7006e12344038573103a118c2178b81089a066c3d187ab156e1d643a9889710da178431487fa980308540cb826c97f709740c48105041e107c1368c3d03362e044754bf7890a122401b4bd58482089a12ec25d05a60b444024b89872e0e942e44805946620144fdc3d9006d2746322899684bb04140c4825d17aa27ec5c489d106d2256a4fdc189020a09745ea8bfb0312041412e89fb17ab2bac211899c97132fec4b9c5db084625ca4ddc2151375256e4e88423133a27c4136819b033e00a4074800f12b63012543c6ad13f7108c13389f1842e003a4e8c42b04be14f24cec2151339256e088804e8ca7123410b80c114ee301212ec105031220ec2128427103e0d3c0cd825d12b6099212ec19b017e20ec12e81c31712194a485ca0f11411316260896a87430e84262890a933b0684136493f961a19fa45fc58913f51cd6575800e8d5b14dc1ec85a4820b062408281b517a61cd435686170c3a17ac2f68647133a0bdc54585230a1a252407489d1073a00a445f89f1093628bc57b811103c91cd6082850d020a147439a4497806a125a465c94907bd1cd60828523036a2f4c5f445339886079226cc3d9100a24fa0dac105036a143429941b5820a19040da86170c3223ac41581c309b22a1a299c1050a4606245fb8bd30a3a0a1c39a8b810a660a1c6088199040e05d40ab81c9183a177411285310bda18ea299c41d0a6618fc0ab852f11951cd6291832d07be25245ea804b0e692f562ee852f099218ec62185ed03c914ce20e863f0b3e14cc5ea4bf7820a0b745e9831b065a147461a8bf70f2630043de87c50f7e30b43e04c018f4617fc55a87590de2245c3e587cd18561f3a5fbc795087e1e8a5e9c51702092f365cb87be8347068c3e94b97887e1fba59dcb3b0d612cce2ba8958956f)) (q (ReplayFast.packedGroup 6 0x14ec2ed86490845239600088a30c6a107400e85db13dd228e00082a3155d219600085891092219432185a50c7218ec2468c25083a1b2a432c001109216245178157050e21942d286390c7612340ed803690cb00040c48849050e16245178157173e06545be8b51155d21260008589033614e429d82a3107725cc5574827890e18e23fac7f500511ea63e981a30d621ea23ffc1050b1200a41a5892f17d616fc31d407980f2003a3fac34b16c9192631a8b8d085915260318b10839b1c7c3988579160207342d9400180021e921c6c94907c5000657c80010f4107562b0845302fb20a430d400180021e720a8c89907bd00060a880010a4a15240be854102ee158406484b10f3e17142f0890f0e821d1c38a87310e3e16cc12488b3035204ac355417d8f3a00042a48bcb0a920544000852502ee12c42f087470e3e1cfc43687410c9a1f843cf8575116622ec3f4838d0f2611d4301817d0c9207523f5ca63001d1f862288b930c311e1e20383da8f070d2c5c9476f8962243a2d8c5610c39152e0de80ce8a9315243d241d58c561b340ea8131005d050e0d081428a9300040a88c090b621f8c3f087e70aea17ec49d85750fce17843a087470e7e1d54398886d0a9627b414a8be10a92110c4c045b18ede1fac3f785b10bc217ec2a187410e7e1d544368bf1130218a44c7862d088611142be8abe8b631fbc2f085430e821d1c3aa873117e2260424e84430b6215f45f0476f96821e8a393c7f516661ed21dfc3bf00b11c8633888f316ee1942000c0010f491b9e4ec84ce8db3085413546c183c2099a0c9c19304c919b6226887a8cd727642c68a088cd32e4c30f46498cba1b6c16541678422059a311c169006d1726221854d1301042e085842c80031484000456f8bc21d043aa8b08899f132416784cf006d155e00684c71755133e2c68c4089531ac43d7446186962baa1b5c21706d62d1c01b445d898e0d4416782f704b9108602b808a800300043d043218182085c1b5888b04da074624481cf833e00da0acc4c9042a209a0a5c21706d5042e5758bf880030544000879a819f2e0440f4005898e0d442304001800200142268555020a18741ed8a8f07c6101c44c824115c6109c4828009008e126c24b8b5902ea08aa002c79d000a169c3c0814b147e242c3a0873f0e9215fc2c0886d0e1e18b414b880f0cfa1b9c3d18715166a297c25440058002004c002879c8027155c1a583b505e2112c1bd40058002118c002855917021ab43ff88e50962030c1f14005800200142fd86230f2212c44b1874700261c7c4514005800a1e442f087410e8e1cfc3aa8b350e3e21b45f88b0d17c1001645785e116861d1c38f8bd309621d0438a87550002001431384ed05f2004c52f8b3517c1004e231856f17b9001600084630c5615cc0028aa710762ff440f400588c619242178b81033614e42ed800504de070430785c917ba0c842b740059702066c210853a80031e7400081510b4e00142aa810507aa004c3de85e10e7e21b408585cd0b9e180c3d680cf17260562067c5e10e921c3c3a3871f0e8221c4217895f094a0d6c0e880ce821718b414681cf1091004e3c08555020a0f54009810b0f2907462bf838109d9033e217882b07a2129c25281a5019d042e2f087470e3e2f4c2e7874110e228843a4870f0c061824119844102160a340e8401387aa004c22e4421884209aa22ec9630e421cfc3d3886d0c5a0a340e740138466258c45087410e8e1cfc3a4858110e21984436870f00250f562aa834b076a11441bd40138c5a0a3445e85550e420a5c00981d1077b0d2c1da837a83a31e4c0e7c20f02bf00744ea8bc8802719f43348233085e20ac253845d034a0ad400983bd028e060a002c00102a2169c00287bd0fce17ec5ef85e10e821cfc3a4889712ea1d54436870f1612183c31488bd094a06cc2c0835f15d9001600085a7000a1e143c885fb0bc21d043a3873f0e92225c4ba8755166a1c7c436870f16122c3445e854f15d9001600085a712c61d043a3873f0e921d5438f886d0e1e2f4c00287c50bf62fc459a88bd0c5a0a5c407867d0dce12a2002c005029717ec3d1410b8e7e21b4506874b0cca18bc4f9857f142900164b187410e2a001452f87a2803b099c13280b9169100163a3871f17a61d0439f886d117a18b43d18755166a2a1a000c5a708c62be40e780010f161efc2f082330e8e1cfc3a5866110da199408587af0c0611d4231801d12b20014393814b03a1007614683d513c9001623a87270c5607bc0e881d714aa0afc09781470302127c00986690cd623cc58386728003118c2d380050f0a11bc2f087870e7e21b408587830c0619b44ac8581000208d4524876e800317843a586650e821c54258800115422bec269400188ea11cc407868b0e96199439f886d0e8221c4267815f14860074000823700b2292a336c28d05260f543c144cf8c561604407867d0ce61ad40fd8a54800b08cc2f180050f290f5610789d515e508de3a4870f0e821c540908b05095a0d6c59740058e8e1c7c5e984b10e821c543a4869b0cc221c4002801b003e1b040a581ad10ca060c170846f08e611d456a867d0d020efc33486d900260c0402984ed07a2188c24f86cd0086022a0e7caf908c6169c336878b0f7e1fbc2fd85e10e821d1c39f874910e21d54330886d0e1e) (q (ReplayFast.packedGroup 6 0x7ea31bc7a50a071e5c28187a28ad715ac3d344a98f5e1fbc3f889e50ef2240c25446338bea170611d8b428ad71f143e387b90a0711bc59d43e78f5e1fbc2b587f081871f143e387850f72140c3b9400587ce030c00285bb8c8216ea272c9190f010f9e002852316850946532800e81871e7400285170f461e6c00284e504a2148c5f4879f0f2600142a184b10a46101457e87590eb61c5c39880c307c21e0448c85730c7e0aac5a680df111109462e0800509ca0f9c002873507fe020404183f106120c145988037001e17b4154825087cf1e8c3cd87950f3e1e4c2a184b10a462bf42ff87590eb61d7438b870f111e13441f382e10f2e07342c2c71d09621be41dc8685041a082c3c0865510b623642c2880e8b83001429185c08ae31e7c5f387a502021e6a1bcc3790ae117062728be88ad72f6459d450388de140a272c51d0009136e2128b6f085913565538c47084d120e0c88036800b00143d043a783e215e4395424d82f6187427281c305090696154863e83230aac31f418784ee109c0e180e1005100162b58049000a149425e855b09b6139437e881d183d00162b5800509b617044158277050a03842134005800a061c55384250a5e307a0c3c001000a16745e3800500ee15ac2f087470e3e0004319882b0ac604142298573030e177410882130f3a003c27682f90e0d061e2ed852f1842061a0a0c361177101de3cd84b10f390016000856b0bc21d2c332874102821cfc1d386390c7e0aa4155800503220a34438842f1056114c3098be509aa048c3c981a5045e08d43ca8797001e1dc4488801700ee120a0d2c1a50f361e743ca879709620ee448b80d3101228841708720828300042b583a7009218fc002863f0f2605040c8c8171699050631f828d0c7210bc415861302822f940d28b4d0e821acc2e885cf06fa0d3c007842d0a7600e40508191049a1e7c3a586650e8221c4139879b0f2a1e5c51083d10cea19cc34680590242248c11a82bf08e207c44074005911a001439a808104421faa1d3c44d084e0e9c553842501660d2c2b08c32833310b40cc8c468bef16744f043a387462dca2abcaa703120d44553895b0aad17060a989a8837b0d3c0de45bf869e1ce22b5c0010ad616ee31e863903d22da22b5c0490c9d152e1bc842480931454024445d854e052c00742f78f7e2e5c254410b905615ac50b4049809200040858b7d05ee16ec4cb42f7833e165415282f7107614ea085c001155e000402482a5054e00dc08585a4877b0d3c2a5410b8002012415282a7006e16ec1a7845d021501260008049077a043c5668b7c877b00040248643077a2df431b841f83c22e0c20e887a877b0004087c6430779012608787b30ff209d42ff87ed0fca12c42d3800100921f0c21f860f0eb21d4c3ae87170de21be438e870f07ce170420f87d115720ee448882e10d06216c01f820b0caa1ba42df85f68b831fe43e184b10f6617fc13a843f0c1e1d6438b83e70eba1c3c38e86f90de21d4c2d385b90b8226e43e88ab907722444170868310b600fc10586550dd217de1d78aaf08c612922e0c5b90b7618d415582a9006e0d3c5b18189084916fe15582a90b4a00da024c0010b1201241de863b0bee0002024c00100922df429085bb091a133c082828702ae19241c786528093000455785bb000204142df85890b822e045f28a2f001e01245a6472184161c82230c2a312a5107e2438460836b107c0da458588e21102230c8270e6a169455785951835073e1528159001d043e08780010b1216ec0e743a7981a0e9a1eecb23006d0e9e2c28426821f043c1d3866d08c2000408783a70e461924246848b020a148401b84cf02ae0a1c1c7800f0ffe0f743fa47ff850e16240ed863a8e4700041d383bc8d9701841f145c1954e109c49785c08cd30aa44a543a78002190c2308287021e041429083a70916123426781570c920e3c01b86538026003c329802907bb02dc03083dd01de101c0924653832a2e7a324c48d0916312a1d3c10f0026118408280010b120e9c55384270b8330cc2c2c0df07c50e9e0008aaf021e2e04000864308c20a1c2908589145e055c5cf81950b7e2f940078b67009304141d3834f064610b402483e088c3043c00088491702207c329838f091a133c007410f8a42043a1dec5890c710e3e2638351100909a6060897b04d1043e0008865021e20ac365410f8002162408781cf8b4a18e431d848d1695043e00081cf021e219408283bd0052155c2c485a70b820e3c00784cf091a0aac557438f8c4200e405b88170856109c24684870c6a00dc1c7853514d10e3e5078a3f0e821d543d481cb0e8e1c7c29c81eb095e05742308a8d0f3a13bc278838f0b0a0bf4391865504161e8c54685ff10121e52230ca3f0e821d543d18423956a0f562ff8792821f073c43280010b1205041ea842301c603ac087863a8283132429c81410bb9108e00081cf10ca155c2c483d501c603ac0878ab3155e123420e803713de14ec0ef85db16b9043e2ab800f0b122d8429c85db009e043c1548c3887ab21940e785570002162445f80290bb60d2c5b1853b04b62d720e7c865020a00040e7864307aa20ac33441cf90ca00042c484230ffe02e44a280011146123424585890c6a073c29c85db04d9108e000858913d62514000858911ca00941a58461117e) (ReplayFast.packedGroup 6 0x17b4520451f80661c821f6c73d0f3d0bde3ce87a50f462d043cd420180fa08f43628a2c83c308040b4818c83a30bdc3f740818202020401681d116861224242851f047607842fc43798d8209aa040c20f02020dbc3b1831b001e02045fb41dd8b96170c0ee820286df085453142ad867a0cec1b783b683d30ffc1ec41d182020ffc1ec81d1168507861f68623045208ac2ed821104260ab40f081e906f2003a034c0eb00d11bee11d89b285a70cec1698b2087b308ec4da4321841e0a7c59541d58c3a0dec5c9408181820754040829f009e099c074806883a304040e8860907b2131c264800f064203044458bb48387070c0ad43d983a22c4c08083d9187d125e14f8ba687b318241a883d9092e2a9c2158bf70172067c29f81e9104609a60e3828a83a304040e887a283ab083c529823d145a12145da41d192d607542ed8b8b01821bec445826b03a209a2397c4c7001d1bee30a8b9306962bc2362c8a50451177e36286fe89b304fc2ee43d986a2136441083d918622cb22b2c565136111760e78ab308ba00da10bc48b091a085a28cc46310690e465ad8686862b150438686c7085e128c30e826f0629098e11d851883f7083c112410b923a1dc2080c1010bbe2c4c0c241018bbe061408581010f3a1e5c3ca879b00ee1e7c3d283b90b8a11bc37d82630e1a11040fd426387721be438e8a5b116601ac0ae820f04c608a43c0873317a62a641c88872823b047425342b58ece1cbc38682b509551cae08c84aa856b18bc15a85b484c7083c48941018202177c0c2864103ab07543f086168203042c2ef81850f3a1e6c3d1879f02021e940e78263006e1c86153845c8d672fd422e8217806e073e0e78217018229da22ec0bf133a00c4246825d08b9174e2058523162909761a8825c839f167c0cf81cf098e0de61a8853e84c7122c559834f0b3a2054216818906f2098c29d41fb89620ee437d82ff0e1a1cbc3b38ae503f62b64281c67d153619c224bc18906f1042e2ef8185092e191c0858ae8892f169c2ef81850a06125c3ce87970f2a1e6c3d187a5168a17ec458828d041e0d3c2e98af1018227ac13345d3869e162c3b1884b001d125e28185df030a174c24d8497021a0444089813b841e089c09d822c8ba7140c2d385df030a1e743cb87950f361e8c3d28b450bf622c4480828d0ae6083c0a581590ec6003a2d2c62d0c520a342b981588b2b08f42058a848a07177c0c289d10c8a16945bd88c887bb17fc30187fc830b06143d043d5897a29c20c2c79d0f2606141ee87950a0601dc28b83d487bb00b4231848b091a12bc3cb879500ee00dc0e583dd0f46190439543dd8972174c2e68275087e183c3ac875d0de21be4387891114520fa41f3803b102106163ce87930f2a1e5c1ee80070b2a0f74016879f092e266411d81670772118c3d282930fd21d9c3b586f90e1e1c842918a5b07d21dc403582f9024208ac11384ab02ba176c10983a911ee003c3cd82eb0672061427143dd805a1acc245848d0c820f72359c7a30f2e00b4231820d887e0ee42ff86b10eb21d7437886f90d0a1c3c55c8911078608341058441094e1944090868900b116562ca86b30a071e943d1843f0a051656016848d091600dc5a685948e6b08e45e0441f883e2b32395c55b0b3e2fb431d47238552165632285950c751c8620580170a46280424d8111020e270a35bc4bd0aa62fb2359c647132a001a1b9c373076d03f61dd80fc8d0718845f744198ab62382063c009018d0e2e1dd841881bf18041c540dd81be03721b5c0c106d519ae20588e2818f2e3c06341638972058a32cc60110f110662fe84188ca710c459c4649890e2dc22a4c44f0a9118de011866a839f167c0e7463382e629322e0c4c913f90b461688ada8b77071c32c45858ce619c440781630ca115c625082be8ad706a40d888fb094216da2abc2910232225226dc55b14b10f9e23882bd8232129a0b1c57902c613ba0c3c42f030d0a262bc8aa909dd086e2bb880e83f70a542c0862e805b00141f3802d07fe0fcc2fc84db06ce086c14482bc805b00b400281fb07ab156c25e84df05d6307a0fdc55707aa0f9c3ce879f0f362d0c11d87930aea12c430187950f2e27c4237829303f61d9c47b82090df205744b38a5a8aaf0f543d244a985f22b0a18dc3ff07e60c6c1f84443847a23120fdc95903f61e5a1f3c3d5005a0014323863287ab16ec016421b897a086c2ee43a787b204dc29e423f8c96264a016c02d097a155c60f41a3847e2a22061c2f907520cd2016c7a3005a030c0028b2d07261e740d182bd87fe2e7419f41a38f361e54258843f0f3e1e4c3cb873d04ea17fc3ac875d074e1c6438b870f05c60b84447823b0b09030e002892d0f3a0f5403b802d000a1e5421f8ab50eba1c3c3ac871d0df21bc406187930bae10fc13a820b041a1e7c3cd87970bf2102c55c83a710b61dc417081210caa129c238880e818710fc55a87590d0a0ee43cb402d919200b415e83e70346030a1f3c23b0ae10af6016864b000a17d20fdca250ecd068e1178bcd14a612a2016c5c1005a001449640c3979a0f9a016c7a30b4e00143d285f9005a10fc31b8792805b1e9c3de87b90ad609d4237844508862cf42a780210dd619e435b87c7034611bc506876d0cca1dac38782930816030c3b98177024212ac15e83af005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0443880490e96199408c8971036d072e24e8314836f1d24387873f118e11c451480f50955064625d8b5682db14a453d4169897a2bba0a9c04702c901962f0874110e2291433881b3035e243a025c37702a600a2024c80f01a62b8433982710571011e5be8047002600b4260859f02e6143427c40478026121c0b68169039e06140258013090e05b40e781850bc2004c23184870396073c0b6818502d20cd402480bd00ca011c3a08755147a1e8a023c5e1151a248c3a0873f0e92011c43888c70e1e0bfc4888a2907ce06da032c1d10eb2225c03285e482d3064405e816d03d6004c23181cf090e06140f6879705f20aa42f087490e1e1d2c332873f118e1d1c3988a2900d605a43ce82ff03fa085c0ff879e842f08bc5e08a0e83ff11040e581ff101e1a5c4918121087a290c5708271058107fe0358119052201bc25582bf0ee216bc2d6873509c907f61dc85e10e7e231c01c83c5001e0f4c16e870683db178439f88c715021e5a0f5c1cf0f2506de1e286968323167c321841e82db1e842f080bd090e1e5c39f88c70982167c2318a8105f2273a05ec0130f29019649382330ef205443c5404b90fe1ea2023c7410e7e1d544638a810f51004e025858900260644032804b02da011c05e85891702113c4ec803707660d3c0db41c5898223a205ec817008e004c0258589084a00da023c0130cd2012a009c04b16fa004c5c0841d0c6d004e591848d0096071417481fd024a086410b828703d6004c0f6825080270194025848d038a0ba40fe80130b12276401484cf0652312400783df0bb6011c05e41fd970e1524373800e83d7004c2de81ff099e00a40078549024a07b20e2c04b038a2e0420e863716f907165be8b2316fa18d40258219042e0a1c24680130b1207140f589d90052133c0ca8c49039212f426e815683db02dc12741eb842e0f8c4a4806106a209420e2c5bd03fe133c1c780290d96003a0d2c16b09f90676203873682db142402440bd855202f20b4c2a902da084411641518472005c0f040bd83fa2f52025c16900960544032819d017a26220cec06502d2012c13b416980960544004844d09aa279c0b2c59f0349048e00b81648097122c246803700ca012c19a40858a861e7a025c0650f420544534848b091a00dc154821300ca121c091859f00960bd42268b8708c60b742f0874b0cca021412082270d7e10ac294861d04de1e740b4816f833a1f8a0b4c5e1141e0712042c12305ea0544245848d006e167c0258487089a2e1c2f0874b0cca29a459182a90426118c16e8085044a05a4215822f0a6a14a40f5861d03da09bc0b7824d105e1dda126c5e1038b0cc43a586650e921c3c3cf859b0ee105be417877880971304418804b15160c6419684f682a3048c1748250824715640b7824d02460c8c05ec59d006e02f4216852f14d1048e0b7824d02a22e040918005038a09340b7812300ca0544226842f0ab215cc12982f90e0e0942129c2530e821d1c3aa871f0f3a13b425887e30f5a1cf43f3455980ca0934226816f1311048e126844d02461aca292c033069e2cda191c44d00ca09de2cf8988849b18c40b7c06502de0cd45be41fd85522f0a0b7c48d0916121c032844d152629d4203821712920d440b781fd097a0934074827683fb15641b3852514ca0c8c2ee852f0a52187430b80e9050a18d40fe80368647012c007416f9062165c025800f006e05bc19185be8c631e1c54a45bf974a23ba2acc2d513e90d861b0835b09490b6e18382da8a4b149440c40cf8ab2033a212caa7084a109c1a580b313b230ca0e2c4bd0389048e2ce834f1096048a22ec22d02ba22da0dbc53b036e171a19ac64f16450cc62f08841165d05462cb863900ca054210cc6430cd90546226864e80cb019428687110982165c10c41058b1e211a04fc2a917290196032848714ca0c6a032c5bf0c8a1904202833508ba027c2f68b9d00ca0b740828817085e1e7c36287a2820b1cb41564065813e2e742df85ed047a191419a8b9b14ca055c202806502a20cec00589f4813f16fc3208645066a2e6c532845d080a17e438b848d0c6a18c4072809f06620ba4082800f14d214a4465842f0f3e1e8c16e86c4833b06743bb86ff0f110cc61f080650426011c113409f8e020ba4198800f00be027a380c3db07c21c9402f872e866b1014380851705ea2e7458f83348e2f001441a896b163604fc55646c58f2601dc5e7879a82a305442df864108ba0a1c32283e100ca2264534842d0a5e14a429a863f03920aa4103445d85461172360c5db05b50896245848d0c6a00dc0b4822b044a084c3ab43bd8e2e223a091c48b0b3a0d3c1de842d098e2fe2072c12301ca2dfa225c4bd16bd05463568b8102a10cd62028a7305ea2d7c22582d7076e0cd22dfcb230b7e18f45598b7a8b7f2c8c1558c17185218e22ccc5990b7d0cae0b5823b0e9a26ba169c32b0f81024625d830d07fe0b4c1fa85f9012200622acc19b0ab214e232fc02513d1065e0cb826a86d70de41b54623898a00b228fc4fb0cbe13da271c4bb12d50e4e12e803686431afc113425d84760c820e2c4e3038a137a0a5c101017e052c4ce800e820300c4019825c805b04040408487005a0ffc61a83f306120c1459886410c8a0e4c28f8037054a26e40a5865f001e08545e88b2d07fe08041ec8b1b0032) (ReplayFast.packedGroup 6 0x1ecc3f6857511a103ae1ee87ab0f6903061a882ef05cd007600e82ed0c45007600280c1112215742a0836b05da08643fd87c3161217ec3a9886d041e118c05c862d051a03ac00e80ed120908661b580c11122086423180b9000a150407587a5120a17ec316842f11a5086644880b9051a086413788328433156c002836b05da150443f89cb04321842176c8910172157c176436b8ab61e8a176cb8108560d441c840eb8172083c1d1803713b60a84076826d0a5a02ca060c891017203044ce838b01da2ebc21440c1912202e443a8b5b0abe156c60a80c1001e16ec075836a818330541a7842d01c6030401482ed001d0f361dc83cc88970f94232844b17ad113e25c8684827f1b5418141178bb608a409f81e481b3014408b40d181a20364253437f807a0dfa225c0050fb10cb64b587b0862710242fc421384020a0441489c484032b7430d40fd847a100c51c8803062603f408982130bb6080207ec45901f9084e2018803062628e40898201109a0844109832c81fb2eec1f789ac8123024407e4413880a24e21f9c11f095503f607e88aa874b0fcc3b0809887431dc41188780863f1d1455a42918b3a167c01b41dd89822b3c2cb896d0226054c1d089f8826714742aa8132809f013c007407f80fe003a099c6470c2e186407685f303ba00a40e085cb080a0c7c2098005026602020eec64701da009c22a837103ba094c14240fd87fe14341868813074a03f2147c5150ac909c6147829104e22ea2212cb251646263401b441f8f2e286c23780050f49104e30b89a50c310f9e25f815487a71014225405b811a023c01d805a847f144411f43a3853e2a721a2c8011299011625882e105c61c741dd8601116615d445d86850c5204c43b286b90cf610440228387143905e62a3817884a707a43118345096a1854320842f1416174c3d2814b0ee21e6409084a7041e094a1c7c57515bd0dfe1f384a5015a0dfc331438d889e00b2030c061001d019e03381ce8717068436c42998b020a643154389886a0b7e16f89c0866b12dc51b40fd87ea03f41f8432d977613fc19688a486630c341fb432d8226262a059c0b308550ca60b5850b06510c2e18589f6865313043674323957a216456041a585520aac0d2803686331a9c3a94315802e28e403e8929020e2ca2173cb8107190b1631481d90c590ab628d889e850f12f42ad861709be0dd43b442778c5e18b430085750fb1096e1fd830d0a1a25dc50082ac84a71c2c38486b910da29b2128c5431381093e2348a0c849b156c25e8a6e844b0d0c20942238046066c5ba42198f8e10fc3fe40fd87de044428f403f8c0203f431440218eaa21c42fe83bb154a182c1e781b301aa0d8c32d80210d1e1b4c02c8003007e0b9a10bc5fd000600f41c5867b07120d0a0ffc02308bd07f62c8803683df1d443e941ed88de22c442c8a8083d71f54002814b83d6052c3dc41eb82961d0a0e8c91d0ee9073e38d8b2704cd072e1fd83d8832f08540cb418f8a8a063a0dec16b10ad047621b811c83530b14180417990a216cc09581a902f21aaa0ccc94f0fba10c43e241898a1e17d20c3c4c10a1e0caa0c2c431174105b6088815282bf1f0c5c2814b07a1054e24a8005093500060028000816f052c05b83d082970eec1dc87c881bb178405ec4310027119400940b7929e10c43ee404783de0a3c09740138e821cfc3a48871118e1c3c48b829d094a0b7425440058026011c0a98005005a165c05b866703a2004c185802c816f00140238013005a041405b8153098207441a789df0a96166205bc013000a00b402385971309001600287a080cb159c2e3400581ba011c0028065074626e405e80b681bb02f40328047054620d431e85930c9d034e25d850109ed02f60328005008e0d3c0e583090c9101960a98037055600144dc857300ca054c01b808310d20be42f087470e3e0c1457b822d02ba13cc3ce4065808e0192002c013029600140c28597098202f41a781bd0a7e096c18584fe817b052c0238013000a0614032c15303a100160a58047000a01942ce8ab3016f18e4327834f0b3a004c2928817085a062405b89d916c501960238153000a2d9c024c63f153e18f2002c0bd000a12f42ad85f6800b052c05e801302be1e543cb8793008e054c087879f021e16741a7863f0bc21e7400280330f3601dc024822f046a283c3b88017174e088c06e842c80930ee43a0887114421d2c33287490e1e1d1c38f859d0c7e0a341be80d30092151c2928817007210bc48b83e705c21612024c3b90e8221c4510874b0cca1d1c38f8715039a2cbc0e7804905c20194580415f817a1674023834f0c72130453e40bd8f2e011c0a58153017a004c0e884bd000a136c3ca855b09be0bcc16e8187099902f60a98b67008e054c05e81eb0ae618f40cc815f03da05b460f41ed82a600da0afc5e10e8e1c7c1dc81d102be0be403b84ec8333011c0a981d10f3905b6264852f02da13540cc882a83d7011c0a9848283a32d9c4df415f954e2584383414b82a6011c0af82a31566052c01b415f82a6011c0af41cb8b3a072c31c415f8546083c55989d502be00dc415834b017e10a20e5c34f102a2bcc30981b7833614ea038ca550dc501961dc874110e228843a4870f0e7e231c38a889708e2155c1f381b7145201940e58071025619420e7c74b0cca)) (q (ReplayFast.packedGroup 6 0x296a069c7a508d210fc06941558f4a11a430483cb01d610fc31480d38ed61c3c221810a80cb02dc283843f0f4a032c3cc846916761e4c10783bb0c120f2c07584bb065601942b982e680cb12ec05b85070f4a034c0c882f902e226ac18b8065148e055412585410719032e1e586090c461e4c0c48006816f02dc30482f70c120bbc10c40b78a1a0f2c21f87a50706107c11f860901d6192c5118219061e0e5c3cc814b0f3e090c27987590ea61d7437886a70e1e02dc5d08411082a07441b082c701960dfa11fc609047d0e0e0f483e70c120e0a1f3c60904320bda056c03d019602b21c6c9cd0f2d0e0e1ff83e6861f188c0c48396807f1bdc37c88710ece245c1e882e1007d0b1605d826684b70c0c17084b309a1091e1718439122d06fe21682c5101d0626016823b03120ca432540b3841e121c0598763071a2e045d88a6513b2066c0df42318032096a0ecc0e1001106fe29d8bf9069e0b7c01b419788de11943d2818d800a1e620c5c30f128d031e22a899f089a2e4c063819682db14841da833e82a7018c07389dc80eb01d434a8680825f0ecc19e4107831606fc0c6409d940205b40a981070139046e118891d048e046c097827b0ce607641c142478bbe1832088c645048604441234105880a083c3b184cf063a2994184831b17fe126401882a1020911862bd880e88970fec350874f08bd0e565ce82d6848f1e4c4e882470c710446151872308c20444082438f8d822d6a19dca5114f204720f2caf717fe079216bc2f506760cfc1ca82d716bd0dde2b9857502f21e92049c1cb02660e3c049801885b72bdc11641ff891e2d52013c02703fd076e22587ce8327076c0c9409381260e3a156c4c305b5087e57b821f009d01960118065037e0dda0e3c1f90f0106d617a84bd055a0932089c7e90f49040608c8ae0816702cc0808351098e28cc5c0819b1236071c4a040b3817e02cc3568b5b05421c6a059cb5b022604440da8a33017e099c38d834b133a02cc014441b8fa225bc23280050fb50f1e20d8417078e10dc33a451f8f2e0f043cc450b93921efa27dc6db0605028e18684bb014614142d084fb175a147a280c63b0c722fb450244ff90c2247a27ec3f911a913e61638a1289df173427740b18342066c05d80b1069200a2279c73b1301061e1078186888f111c50f44f1801e00a2272c4d515ed03962048a3b126a041c07244d585d20f6a12ac4bb04a9133e2608964897f12f461b44b985d22c2c1f044b784ea220a254c3ab08ce129224ec87f1381126e2f0886b0b6d0af623582bc82fb05f430b40b381da03a40598351009d0e7e00684c9073d0de65fc842b0f060de2075c7df0c4603aa24ac137006a0b42246c91705ba12940618a8085e712f426d855b074e137c16882f305d600d409b839e839f083c1f0833f11320ecc0e782df17650ef61de8250808f1c3438986f90cca0a740378abb008e21ca1dec3bd0eb10ff602f83de873f14e429e839f06a5024e28b82f510fa024c1fe448b834a08ec05a89ae862708f41894487841e1d8c4b58a65182a2fe416f842b120a00dc5ac897286f3121c1bc842708560e7401b4487817e20f2241c51111e111fe44c81ce871f0bd428b8405067e0cec1ca838e88f711943708aba888b009c2b68b1c88772c2c58c8c44843715e410d4397958a1e4a123c59317e618f2037c3c108f601bc1f541d7887600820d9c27d088a220a086c29713a5042627881d709d90416086813a813f119421a87410e7e1d243aa88c70e1e183c0d986b907820fac06884a70d9a105407a80430ce2091c5e2400b8a0e191404f858f020a22142e182ab072e00da004c00b02120022005c04d0212002a238c4a5094e0d7c47e4459917a15fc54b40018a220002216c47f052e18b2214c2f905390f9e325896883bb168c0ee43b788ea1caa1c7c2f506e60edc44f84e7004e0f9a022c46908620eec1c787670de201141e743dd8b9e17341a1c141160d085e2608c1e80570eec2fe84150822085c056802b06850f4e59a893e87470a5c4d143158afa2ada07cc47501f2129a010c87100422a8a11cc23908020c520bcc6410c75007e00f8178816f0f2c05b439195ee2d7218ecaf718250a663018298838b165c0e242df841e0e8a062c597125502d65df8af6801f02d400740bb8176003a02ec05d001d017e02f800e807300e4007400b80160312004c00901890af621882bc82cb0eec21c835b12bd01ce01a803102a6059200ec5410aa6156c00e82190102098c03981a38f3217f43d14073833201cc3e287bb0f72182c232875d0e1e068c48e877280e7107c03940fb8fba11943e94073833201cc30587a280e71e8c3cf819902961d7438784a507562c5c3ac86f1079e1d743878361094e0f443a986a70df21e640e882df082a2aec1e283c301120d0c07d80730d321b92177c64b0df5098e10c83ff04c50bb6325885c85cf23743144219897a145c5308a3105d6280a060c1210efd020628b83d2803b00742af84bd018208643d0801d0f26001400385530ab6001411f8080843300142ad85410f4a1e8c2b78794810300142ad8553003a02043ce821901d61504555831c84331ff42f0873f10da1c9a040c0050aa600742af84bd04321fcc04080c1818229845014219843200b43d042198abe00745c080050ab629cc2a087f90ff6) (q (ReplayFast.packedGroup 6 0x194150829f176200dc1d9833d0b8e0e6c0db8202801f00743d287990c0215044ec89c10ea621b4082820f0ec61e9420f85a50c5a1774007828d0a5609b2018c609003a0bb430484c5003a144c17a8705080a2e7416b8a41076a112a00ec0890c4600c409980450f3200fc262804d088601a40bc87a5141600643ca85c50c0218a4454801c80d3011400c862302661e6414682a30f4a282c300862d0ed61c3c3ce80690f2a007600e843103a101a62ba879e809b188c034820f009a1772034c29f0311013629384c7008a00fc2218019006215cc3118a65098a2c4c099879902ea013414682a10546268401b87a514160e6431783390ece1db416e88eb0de2199430e826f030a0b4a026c20f045a188c10781910a62177201fc20f1062188c01880450f3225ac264803f0c8217b43d28117014201ac14680ee807f25ac26384c9008a188c10788cd02fa01a405d804d024a099c141803e824b01ac01886230f320a3415187a501df0c8c3cb403f82fa188c22d837113ae09bc022896b0992131c5898133119a01a405d806b11d610bc00c8031095e052c3cc820f0322028429885f10c760cdc3d28a0b05f203bc363870d02de0b4c01f81d081df04cc38e879d0f3e0ddc27640bb82fa083c02780e30ac2275c22d825904be0db4116853b031205d2050c0450c46083c0c881fb033e05d2018c3ff0122188c4b5836f098e0c6c5ff831d0612028401882a1017604ea050c03709321904591407f898e0792022c23b136e083c34380890ba6028435f806b04a6061c31181e902fa0f642f587950266097411d8799041e0114146816713aa099c1028135172620a4197833304c6075401b834900fd01163d286010d060c8c3b3876b0f9e1f343878044814302242e98253030e07a43118a0b02fa0f642f587990f2a0eec3d286010266097411d820f044e0a341508683072604943b387650de21ae412b82630ac220a413b83d1082a014405080ee84ef10c43cc42638c3a0a045c98887026a0ec41a3832f03a9095e304836b097a106426f41e98c8205f20dfc47d037d02263d1800b0f2901163d2843108d208ec2e98523125a129c0e88089008a1dda00ec43115be1d9c3b586f10df21c3c48b82dd0039024628681e9012101864cf8060828312941f981410ce109561378b9305820d5408f8670849715dc5a74243894a0fa41c08470843f1324587409580fa083c51c83f706222edc516822d135a025410f80bb0c6508fe14986f315ce2832112c36105c9085610986130429086630e82159182066c4cf40f38b12190c079863a8423230429d85390cbe0b620f3c73f10da1d1c38f857504ee1bd4314828d00d61734406822a818f115c063406189aa01820f1c05f048102c60cf819b016200dc1a3834d09e10766258845907a50646132826d050600220c4c20f03c6079c16f826503b208b20b4c2250c0d050e10a814282ab12ec08d80b50bb9046e28284bb05ea24941088a3080c30f6c1ef82f100c200a2088cb5b06f103e625888b7021200ba07bcb89108503ce15382a5006e164c2aa8843073a14ec12b861881d70ae407b82c081a7167c50240cb8e921c3c39f886d01f1029e57d8aa10edd021608f893680cb11fc1ef83e106ea117c071883e807b06844dd865f073d007625281d107522454540400b803a29fc00e8065001622b4032801d09ea002e21f8065003a00f400580050f3217f43058541154a09bc3cf80eb063e094411d88250f361bf412a400b800a1e642fe860b0a82002a01ec43f0eba1c3c20f81d1094a0ea40328759003a00143cc83bb0de20f3c16e86f915020be4286848b16f1007603280050f3217f41dd843f0196107c06980850c8a007405387590eb61d4c3ae86f10df21a9c38783d1082a129c0e8879f095200f4079808914521a5c3bc87770a860732053c0a7010a17bc03280cb01a600143cc843f01d5007605380850bde17ac03280cb01a600143cc83bb087e03ac3ac86f1003903ae0028aa5063e09bc10782a3064220e2042c0eb0476086411d80650196034c20f843f010a04443c981890d6103ae06984b50bea145c28e808481a7102c053c0eb00ca032c069841f000a1e642fe843f04de029c555879b1072028433d86a70f3e1d4c12840a780ca107c0028799077610fc08d870b014d046e13780050f3217f435c8415014220e455540a7883e10fc48e80a681d7034c3cf8065000a1e64065841f0bfa0eec21f8aa50ea61a9c208875d0e1e1d6437883cf09520d8416380b70dba1a22069c98300c9032e03283ff13060ffc065826307b2021603280050f3217f41dd80850eb21d6c3ae875f0de21cc438786650f3e10fc3b887810f3604840fc8543088e12b408d85b2810b2704042879a819708f4467840300fa19ac4cd809a803b0f3c00e8168816f0eec3ac87530eba1bc4353870f07a2105448e8441007a0162032c7a501961e64032843f08d22cec589879280cb01943d280cb0f3211a405b8609079603ac21f879b0f3a062422485c917e219cc28e87a508d218241e580eb02aa034c2bf81be83131d74387891d0b2a1dc2032c7a501961e6423480b70c120f2c075850701a618b4216828d00ca13a421f87a501961e642348b3b0f26083c1dd80b70b4e1e6c0c4891d01be1c220c4c46907761dc43998a2d044e1e5c035803f807e) (ReplayFast.packedGroup 6 0x222015c0090f86106c0af8ba100b20b8448e8a790055011e00287990bc21d043a3873f0e921c5443886b90cc21c7c463870f009a1f9c3e980fb0fde1f140238791057a0a7423b82470882010411982fd15a901360168068806b02ec00a80930122013c2c480050f32013426388070a6e0d0416a800d00e610d400281ef0f32169c3f78035001e14840ce4073805a00143cc80730fa603ec1e0808080e700b4002879900d301a42f0400d8012131c29b834d0682003401680050f321fe43f287ed0fa2016c0598a0709620f0438186a5007a2fd4342875d04122482026c009002a02ec0498091009e1624002804d01321fe450380e1043e01cc15181750721026601680050f3217843d180698e821d544e0879b0f2e01dc034404d800a1e640278091017600543ce85a7009a02ac005404d80121e840028091002a024c2c48017080e026429b84c900be013204cc52101320da40b6409986a60e6c097404d880e005c00283df07c20bc422f815301ce08bc04c806b083e0132055c0ab086a003a055c02d015603ec5b540ab81561f2c3ba85e10242248c4408749046e119c13e827b0e1e02bc25640ab8782119449187770962027e2f0807f0e82027c5d1408584fa021203fc54d17460e2438583568087235c4058a5e806b178439f88c708ee0f043a586650e8e1c7c33087410e2a00b43f38791086e10cc14e8abb096208cc17e81d300862b5440d80ff15f6154200ac0ab006a162441a8015140900d604980910b12001403f80350182031c0cf8210818f024406380e1801200b43d087a30f26283c25b40c7800a1e6404880c5886a1e8a060c2a900ff1624502863f00fe0c245a6407f940a162431f80bb07ee087411085dd099201fa05dc09301562b4c2c4821f018a13040488005061614244fb81c5060e2fd41cd865f008902963aa8005014a1e62059c009000a1fe43d98a0700b60c6435840ab801202443d080050f321e8c2f087410eaa0296555886681430c241828b4d05b5024e0058541000a1e6424e87a301231554483864310f615540798589000a03b414281c1037603dc5ba84c711da2e0a044c0af094901a62a6809e80cb1484091404f8aa612f44ae858900d2013c03282610c7d019603480f3000a0664310806503d600b400584bd0b12154c29b83410f32118c040c41111be1c0a034c4bd0b12154c29b804f000a1454270849507a901962c480650c7e0a8c2c480650c7e1adc2a984bd009e04dc54840658aa6162425e8537000a123c168851507a9016e00480050f321f441e0841b005a1fe45038410809f154c25f404d800a1e642f2873f118e28443cb4047800a1e6401687c5033219ea022cb5b058900fe0c7812a807b14e40588536805b068c00287a30bf61e9200ec42f099a244416e8051003a21d45ad804e803b118c20e83e905f21c1c1c7804e802b067c14f84dc801f00243fc81770b4e1dfc11a87d3000a1e641e080c101f61794491873f0e9210dc2198431118e1a6c387846d09560ebc37486eb0d1619bc00a805a80171e84004c0090f26003c1ff83d9000e0074005802d0f450076007801d007a02443df403d803a1e74007803d01fa2e6c118401d8f2a2e6c00e84e9010200243d18aab0f2617fc01e800f07f61edc0028799086a219c3ac875f0e3a19940ff8b4d007e05bc3cf84b10e320b743a783e1097210ec2c18af705f2117201fc00f0626039419388e6803b003c0e5801d005b003c3208424801f003c004879500161e8c016864103ba003c3ca800b0f4600b432080050f3210c425a878100121e4c30287970772107c3ce88cd0ee2247438680470416113a016c41f0f2e003c3ca80090f261e943018293141a001c0f687670ed60be437c870f14b601ac01f802d0f32174c218810a807f08ec2878344801f2e6c01f800f06261f5c00e80050f3219043ce87a3083e00f43cf8797086a00243c986b10ea61a9c30283c114a2105420880ab086a00243c085170f361b141de8359058e2362013c0a5004d003e0048b430f2e1dc4090803d0f3e1e0401f879d032e0e8400c80090f2600143cc851f0676003c3cd8077008a1b1c36486af0df21c74387847700de0a741f5835d05fa01b42c28a3503e501160fc80090f261bfc13782750f461904100403f803a00f4002879914fe1a8c08d86410f461e7c21a80090f2600f41f6875f0cca2aac3c08a2b0ee100f601e8b9b003a2e6401ec133011100c608f8100804f0f1c2198416803b00245a1400f880a145c16b4009841e007400480050ec6121c10b8687089a02cc17b400980122e6c00e4009801e007400486410425002601e8031001e009c01f82a3041e209441c80e3001208b40ef883102e900f6018800f0546007410780c7007900fe076828a807b26ec26481a1109d00c600782a303d200c44dd899d01c209a401e4031803a003c107876303d20a8c018840500c900c620483fc801f003c3d18031007e00741078133173610140ab80610502158c0cd81c90326081a01fc00f0f46007410785dd0976024c38284050a2e0e52018c20f108a00745cd8031001e1e8c01f81c30992050a01fc01d041e031c30e85630992056c0a14031841e1362007c4c50c1200c417b801d001e0bc4304801d0826101428e823d173a073a007c01d0c12003c107851d08262e6c2028313173a)))) (q (q (ReplayFast.packedGroup 6 0x1e5c20f83c10bd21d1c39f87490e961cc433088c70e1e19940c08183053a2aec0b084eb0baa24640d8824300e210dc07f89fe8033003c005879f0026005c00c87810022000427f815d00fa02841fa40178022063403c800b0002005c28d8771024217a439f8749118e1a6c387808d011e01ac028802109fa1e542188877124500863cb841f053a030c2554013801e00440c6800b00020c9401085e9002e1d243b8869b0e1e0484046808f00d60144012879700261b0c46d4025801606341fc87950862248c23183f6801f0634005879f00f2000400785e90e921d2c38786650042146c012840107f21dc43ca81210862179c15e8923095212b402b846307520eb419c8ae1060a0afc160828d04e209bc31f8793052226ec02240258e921c3c39f88c70f2e107c14e80bd05f21e5419c8407075223e43b8402180161e7c00085e90e9619943a4870f0e7e231c3a3866109961e740c6878103f200843cb841f053a2aec23b82fd004a101c3b88121113a1bfc0378923023a01b4255835d04e228d421a81ab0d7500963cb83c1083e002c2f487490e1e1cfc4638795002610c42f3865312be11040b28087078a289a010c79f0f0207e400580010bd21d2c33287490e1e1d1c398818d00f2188420083f901221dc401087950756227437f82bd051a09c4137879302062c6c09e8ac6801f063400580790002009404485e3031a1d043a387550e62198404883a9066e0c24182800f0a8227041b5400f897a1e7c3c081f9001600040c68093005a1e8c062800f11062aac2808bf501a600aa049c4bd0f0206340d3824d028a1bf4042817f0a7211140ae829102722b22048c7810f3e25fc2ea85410ae612f429c85010dfa069c0074089831a002c3cf8079004a1e043cb841f147e1d1c39f87490e62231c387829d05f20cdc1d4836712fe12943298541018a06d43ca4025801600040c6851b12120cfc1d4837109021e542f18431017a1d243cb870f095a009432b407980160b7417a8acb0f29009628d800b000220b44848b1f067e0c14012837306e2139c240814f0f2a01e42f380510749007e2f2800a8037006c00f403d843e00f2042c40f06a50206207849280ff10ac3cc407b884e1e62039cbf90f3101a6229879880cf02e43cc4065817e1e6202fc44d0f310176228879880b712243cc404f869e1e62026c4850f31012e1a8879880930d2c3cc40478c1200b44a140398c0206fa01ac601085900ce263818a803b0684058400588aa1ca2000ca0f045e08d43b880490f2e107c0238033002e00143d280350f3a00743cf85c50bc224f44de81e70c0601ac0008793092e08aa01ac511007207840fe4005941e08bc002879d016a14440d289ae800b0124002851f141e1e5c023841f045e13a42f087410e7e231c1f5806b006a08a2024c2350ee208e45074047941e05ac3ce815d046a1dc41f2841f003a1e7c2f080470e8e1e9438f85c509de24f2023c3e5000a147c3cc8a0f02d608d43b88017045e17843a0873f0e9221c4463870f157601ac01a822705562a0c20387950862244406c88da806b00143cc8209041e1e4c05286050f461b3403b851b05e500ce11a877100f608bc5de822b0542010a00ec22f141e00d43ce801d00921e9400b85210472107c3cb809d008e012c3cd85e10e821cfc3a48871118e1c3c2aa804d0f2a013c032833f0066162c1748a83043e1fda027c3a9076a2b5c5c989c6809b0f2c0fa8a81091a1e6417c842f154e2c82023c239008d0126290801704720274087401d941e005c2908401080e1e5c3ca801d0f4a001406e8798803b10043cb84070f2a0ee420f8a0f0a420544117804900961e6c2f081f50e821cfc3cc8871118e28a4035804d0992131c5fc801d022101361078555059e00dc15082268097155400b8521097a136c1ea828f029e0bac5c9804b0fee187402e80e7012d01263108401008f107c021c8af022500d63d1800d0f4a00d42008407008e1e5a01ac8af001a1e9401a87930086093c3cc404785621e5201ac00d0f4a1e8c0168a0f002e148411782390f2e027420f82b1120222c43ca8573051a0abc1598035126e131c06280cf0f31010e00288af0226118c51c841e807305ac05a8483020e2ac44d7403595ee08bc0ac87f70136017c03340098012078a000c009000100ae004804880430024120401580121932009c0090819003e004864e801b00242d38621000a1e642c4804f012200b404980bb002a00d40cc81eb001a003c3fc87e50fda1f4420d87c30072021403f82dd0056245a007c62103d600140cc802d0f32169c01087d30f8a003c2f08521002e004a010c02114321ee4285809f0f79008602185d908ce1784440895f0e821d2413e827b05c6008438780af12ad010e49181d70e161d0425384a50bca0adc30787590ea602dc37886a70d122e8420888f506c20b1c4534039801218840f58005033200b43cc85a70ff21f943f687d108361f0c03f80850a4200ac5d082e100721c3438586f90eaa1ae423b88d71266016a01cc009094a24741d4877d03ae005c37b8429067100ae37688710de2231c385875908ee129446b80ae801b002431081eb000a06640168799008e1fe43f287ed0fa2106c00687c30f1e01fc2588085008619c433a820d0d3a23d43468793043e00e401586ed10e2214c463870b10b6) (q (ReplayFast.packedGroup 6 0x1400484690085002600280090c061e4a004c02b00460004379801308c6017c54782e907f20f7c316828d063a13940088a6507de2f0c004402b8046017c1fc83df00f628e444c40238002179439f886d000a107c089401190622bdc025802a800b1e9400580010de601042348031000a2e4c1fc86010cb218a41468573042a0044011403180820204109803f002a004401185550c3a2e4c14182f1076a049c01d83e28007000c16480cc8023101c00883df1726018c018404180be084c00a85550c3a00f45c9403f80be18044cf828100021bcc57f86590ae60a3410a403d809201fc013c02700ca2ec201dc61d05062e4c44c83d70b060b7c0ea8347006e0a8408a402387be226401180e905022c6403040238b620e2c0118060806300c400a861a806315a430e402f8c0211a4450402b85d20ab2013c067004a170403940258096131c29b40218afa118200fc537009200a200ec06700fd002657b80090a6500665c8861900ba2e4a00bc35f06ca0d8c3778ad68027016c02680368023101c44d400f801a13a4005818d0002003c008879b0026142428885e30f3e1e043a087470e7e1d243a581f90e2a1d543988661118e1c3c33282510f46005c00c879707822aec14e82f90982165c52b815d03e624c40a3801d00060b0c25983c30d9a134430285410f2600f457b82a304ce09bc12a80eb0dfe1a4a00ec29d078200741f9897f0baa063c1c2813e803b0a7455d83ab075a0c0c36b86550ce600ec020811f086e034406d401993c6003200bc00d13c6107a009c00d001600040c684c10b2e2cfc00f84f70f2e1cfc17c8af480230034005800109d206340aa87950776179c21885e50e821cfc3a48871118e1c3c1e78013094a028c3cb829d078a0f0c1c0801080270034051841e802310c400585e70f2e107c13c847b08820c0c02c86910db5003e1048831001b002c0c6879d001e1e6c006879f002e178c3a087470d721cc438f80110ba2004c125857708ce15142a38863117204c4012838705f6009c3c940138022175c10485d1001a1e7c007879b0016005c2f1874b0cca1d1c39887410d7221c438a80130c121e7403b818d0032008448681cd09a216dc16e83a906b600ac15f82c111f60a34122826f0f261aec4ea826504ce032421b80d5005200742b0897906f611543ca402b86b6046425184a1101e13e4208402180320044006879f001e1e6c00580170bc61d2c33287470e3e1cc43a086b9002618243ce8077031a15142a38021023e19cc33c86bd0232047c2eb85d1101e086c14485b504fe128c2508b52804300343cf800f0f36151c2a285410022082400580170bc61d2c332874110e2004c304818d057e0b04146824504de1e4c35d89d5086e035430e8979133e1e5200cc011001a1e7c007879b0016005c3ce8077031a07c40fc80190a8a16ac2d7803110c604c4017800b002e178c3a4870f031a11ac255401983f207c40fb800b0bc61d2438787410e2a2434268812d029a1aa433e811908d60d8425384370d55004600c801100d600ac2b98020805706343028793001e1e6c00580170f3a218c0ae897c8043063430287930a3206343028793001a1e7c007879b0016005c2f1874b0cca1d24387873f118e1d0438a80770f3a008414e82fd005600fc07a80ff118500fe2bc8577043619f43688225165e151c2d481408057178c39f88c7053a0bf42bc87490e1e179c32982bd08820f142d489ff043619540a48b6c804300343cf879d0af215dc00580170bc61d243878013031a1e5c01587950bce10c415e891d00e900460c680190c0a1e4c2e7800d0f3e003c3cd800b002e178c3a4870f0e7e231c3a3871f0e821ae400986090f3a01dc3108abb0f2e008445c81090ae615dc01587950bce10c4008895f05c20b8c15e8463043619dc34f86df015a05a2008c18d003218140084021831a18143c9802505f2173c00b8013001a1e7c007879b0f3a002c3cb803f0f2a0fe40ff836f17ea01842b18020807f178c3a4870f0e8e1c7c2f3843112be0b8415e8301008a1b6c36a80550cba063c0e6402585f200343cf800b002e178c3a4870f0e8e1cc4009879d031a0df412582ff17ea15043cb80210f2a10c42544021800a0fe45c983f101a6086200cc00d0f3e003c00580170bc61d1c38f87310e82004c3ce8077031a1b3419a83bb07820f243ca87970032009417c803f03fe0fe41f8849101a60114125854118820082022c3010dae1b6c32a81630cb900fe0c683c10f2e004c1dd87950016005c2f1874b01e20464235829101521e4c015c1ff000a0fe401f4025831a0f043cb801307761e541e4800d0f3e003c3cd800b002e178c3a3871f0e821c543a5879d00ee22e4084857303fe00141fc8025005611ac0548793007f0dbc5fa8b9300c2158c10c402b801a1e7c3ce800b001e1e6c00b85e30e8e1c7c45c85770ae622dc0098a3501f204a40104025917215dc45b8119023e28d433e803f01f100860c681ff000a0fe45a680610c7e158c5028c11032a0214263853880330634007807700161e6c00b85e30e821b341e0879707761e543ce87470e3e01ac42a82f9116e057405040178002002a009c00b0002003c3cd800d0f3e1e8c005818d018a011a007c00d001d004641a8792801f002c000879f0f3a063400780110026005c3c081f90032) (ReplayFast.packedGroup 5 0x56001879d0aaa161c01940138aaa009c009805d0079004e16f820f1726099c13582a1033600dc014804f00d20072008c11f04e60aea004c43108d2180432c8039006a1a7c004870b0e8225442534009877621c435c83d1015a19ea001c00b002a000c00485730002178c39f886d0f4a00bc4ac80190f2500262ad861710be03b425e85390a6e06ec4d340038f36182400287a500060004009879f0f2a178c3a4870f0e7e21b43a38731112e092400483e5005611d423985e30e8e1cc439f886d12b21d0438a874b0cca1c7c3ce807710c622ec00d8011003e197436d81a90596035a009c7a50b8a000e00a80030a0a0a1a001c8af0f36005c001803f00261e942f087470e92225c398870f04920084015c62f056a110414b82950756140a010c47508e6118c2f087470e620924000874b0cca1d2434d87410e2a008414a880f13e202543b88657066201ac045805300ae19fc52e856b130d008623a847308c627c404a87710cae0cc415f806b08422b8200bc003007e004c3cd80098f4a178444b80090bc21d1c39882490e921c3c20f862f08820a5c14a8502801311cc1d582b4800700fc00980150f4a0004001879b0bc21d24387857d0af600242a385450b520edc0208020801317843a4870f0e8e19842be857b0ae613040048043052e19f401881bd00562b443c040098bc21d043a5866508ea189c010800903ee15c424d4009948622d41718673037a071c52a4003898215cc27480170f962f6c50687ad0446083c001800900d20a0c033801d09ae187a00bc5e10e921c3c2be857b083e00ec2a38016807717843a0841f0e7e231c38a857d0af6010c14b86250cba1b6c3cb83b9150200ec43740438bc21d2c33287490e1e1d0438a857d0af618b41ee8b6d154223f4461404191fa290c256403f800a1e5200bc5450b5223f42554013915e13043d2801312b20cb2009c0050f821e942b98013002d00ce01282168027130401588ab061a05cc0b88a4f0ef6255400983f7111a020c5ff8033006d005e2b980050f821e9430481db0f9e2f8c2f0803f0e8e1cfc3a480170cc2231c3878a810882000417c8551132206c40d6815d02d605fc3c6403f8ae61f043f184e90bc21d043a3873f0e921c544388661118e1c3c5108a81070a110417c899102ba05ac3c6823303e619cc36b825a80770b3441b4031888219c421e8a6a80332e4400c806902f5000e1dd86010bca11e449e87410e7e09e435c886d079a0e8c3168315000500ae186899080470afc58182ba803f203c33e8673031e0b8c5974011852a07c41448a5514ce1aea001c65d000613ea004c561003d001600787a50016))) (q (ReplayFast.packedGroup 3 0x1d1c38f87410eaa1c5425887a3002604340d98006802700142a7860d035e134a008c00f0013000c002879b0f4600242a185e30e821d5430684c5155500263cf8329098a2d0a003c1d9000b00b4001c00f00161e940028007000600042f2873f10da169c1278795086211a41dd86010e7e032c436800901bd001e00180070d0e004c25e855515ee0094025858d0a7a0e9c0dc84db0b72217a003c00b0f4a000c009800705261e4a003c0030026169c01f80150002178439f874b10da19943c98603000e283414d82990022224c0bb867d0d6a008c3cd849f014e19f434485e50e8221c438a84b1149619c41a18237077d) (q (ReplayFast.packedGroup 1 0x138c0014005801a002c00080050f4a17943a087551626000e0018793155608fc211400380061e8a002c79b001e00443ce87a5000600142f1873f10da) (ReplayFast.packedGroup 0 0x1600042f187410eaa001400780090f4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314680 : (runProg 6 (evenMask 217) (s2314680,get4 s2314680 0) p2314680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h48 h52 h53 h58 h59 h64 h90 h91 h96 h100 h105 h112 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u117 := (R (R (R Z4058 u26 26) u53 53) u90 90)
  have good : Claims4 f s2314680 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1196,(R u100 Z2258 100),(R u57 Z3117 57)⟩,⟨(R u91 Z516 91),Z1516,Z2399,Z3385⟩,⟨(R u7 Z706 7),(R (R Z1768 u3 3) u36 36),Z2674,Z3735⟩,⟨(R Z976 u52 52),(R u7 Z1965 7),Z2824,(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u91 Z1360 91),Z2311,Z3211⟩,⟨Z580,(R u91 Z1572 91),(R u48 Z2444 48),Z3446⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1831 100),(R u100 Z2692 100),Z3817⟩,⟨(R u117 Z1048 117),(R u71 Z2002 71),Z2849,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1427 u90 90) u96 96),(R u48 Z2342 48),Z3291⟩,⟨Z625,(R (R u32 Z1613 32) u64 64),(R u121 (R u117 Z2525 117) 121),Z3613⟩,⟨(R u65 Z835 65),Z1852,Z2753,Z3859⟩,⟨(R u70 Z1097 70),(R u57 Z2076 57),Z2903,Z4119⟩⟩,⟨⟨Z454,Z1465,(R Z2381 u112 112),Z3335⟩,⟨(R u70 Z667 70),Z1701,(R Z2589 u122 122),Z3665⟩,⟨Z905,(R u6 Z1923 6),(R u117 Z2787 117),Z3880⟩,⟨(R u71 Z1150 71),(R (R Z2167 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,Z2265,Z3158⟩,⟨Z528,(R (R Z1530 u90 90) u96 96),Z2421,Z3412⟩,⟨(R u71 Z723 71),(R u100 Z1777 100),(R u100 Z2679 100),Z3758⟩,⟨Z998,(R u7 Z1973 7),(R u117 Z2834 117),Z4041⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u91 Z1372 91) u123 123),(R Z2326 u125 125),(R (R Z3232 u59 59) u64 64)⟩,⟨Z596,(R u91 Z1578 91),(R (R u48 Z2459 48) u64 64),Z3488⟩,⟨Z792,(R u100 Z1836 100),(R u117 Z2732 117),Z3825⟩,⟨(R u6 Z1069 6),Z2011,Z2862,Z4080⟩⟩,⟨⟨(R u65 Z399 65),Z1440,Z2348,(R (R Z3313 u96 96) u112 112)⟩,⟨Z633,(R u1 Z1653 1),(R u121 (R u117 Z2532 117) 121),Z3618⟩,⟨Z852,(R u117 Z1884 117),Z2767,Z3863⟩,⟨Z1105,(R u57 Z2083 57),Z2909,Z4123⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R Z1478 u125 125),(R u48 Z2385 48),Z3351⟩,⟨(R u70 Z676 70),(R u100 Z1721 100),Z2594,Z3690⟩,⟨(R u91 Z929 91),(R u70 Z1938 70),Z2793,Z3884⟩,⟨(R u71 Z1156 71),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4152⟩⟩⟩,⟨⟨⟨Z141,(R u121 (R u91 Z1257 91) 121),Z2297,(R (R Z3184 u58 58) u64 64)⟩,⟨Z561,(R u32 Z1537 32),Z2427,Z3420⟩,⟨(R u71 Z730 71),Z1786,(R u100 Z2683 100),Z3763⟩,⟨Z1004,(R u7 Z1978 7),Z2838,Z4046⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1392 32),(R u48 Z2330 48),Z3245⟩,⟨Z609,(R u32 Z1590 32),(R u57 Z2490 57),Z3512⟩,⟨(R u1 Z806 1),(R u100 Z1841 100),(R u117 Z2739 117),Z3829⟩,⟨(R u6 Z1076 6),(R u100 Z2038 100),(R (R Z2880 u52 52) u64 64),Z4086⟩⟩,⟨⟨Z421,Z1451,Z2363,Z3317⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),(R (R Z2562 u52 52) u58 58),Z3633⟩,⟨Z878,(R u117 Z1895 117),(R Z2777 u53 53),Z3870⟩,⟨(R u7 Z1120 7),(R (R Z2140 u44 44) u58 58),(R u57 Z2925 57),Z4129⟩⟩,⟨⟨Z487,(R u32 Z1483 32),(R u48 Z2389 48),Z3372⟩,⟨Z686,(R u100 Z1730 100),(R (R Z2618 u52 52) u59 59),Z3710⟩,⟨(R u91 Z939 91),(R u70 Z1946 70),Z2805,(R (R Z4016 u26 26) u90 90)⟩,⟨(R u32 Z1172 32),(R (R Z2217 u105 105) u123 123),Z3098,Z4157⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u91 Z1350 91),Z2301,(R (R Z3206 u122 122) u125 125)⟩,⟨Z575,Z1549,(R Z2432 u112 112),Z3430⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1827 100),Z2688,Z3780⟩,⟨(R u117 Z1037 117),(R u71 Z1994 71),(R u117 Z2844 117),(R (R Z4054 u26 26) u90 90)⟩⟩,⟨⟨Z368,(R u91 Z1409 91),Z2334,(R (R Z3258 u123 123) u125 125)⟩,⟨Z616,(R (R u32 Z1609 32) u64 64),(R u57 Z2503 57),Z3591⟩,⟨(R u65 Z826 65),(R u100 Z1848 100),(R (R u117 Z2748 117) u125 125),Z3837⟩,⟨(R u70 Z1089 70),(R u57 Z2067 57),Z2890,Z4113⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1457,(R Z2376 u112 112),Z3321⟩,⟨(R u6 Z653 6),(R u65 Z1685 65),Z2570,Z3645⟩,⟨(R (R Z896 u66 66) u90 90),(R u6 Z1912 6),(R u117 Z2783 117),Z3876⟩,⟨(R u7 Z1130 7),Z2161,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4136⟩⟩,⟨⟨Z504,Z1491,Z2394,Z3378⟩,⟨(R u7 Z695 7),Z1746,(R Z2642 u123 123),Z3719⟩,⟨Z952,(R u70 Z1951 70),Z2813,Z4026⟩,⟨(R u32 Z1181 32),(R u100 Z2251 100),(R (R Z3102 u122 122) u123 123),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1210 u72 72) u96 96),Z2259,(R u57 Z3118 57)⟩,⟨(R u91 Z519 91),Z1517,Z2401,Z3386⟩,⟨Z709,(R (R Z1769 u3 3) u36 36),Z2675,Z3737⟩,⟨(R Z977 u52 52),(R u7 Z1967 7),(R Z2829 u53 53),Z4034⟩⟩,⟨⟨(R u70 Z277 70),(R u91 Z1365 91),Z2317,Z3225⟩,⟨Z586,(R u91 Z1573 91),(R u48 Z2450 48),Z3452⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u100 Z1833 100),(R u100 Z2693 100),Z3820⟩,⟨(R Z1051 u69 69),(R u71 Z2003 71),Z2850,(R (R Z4061 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z382 1),Z1428,(R u48 Z2343 48),Z3292⟩,⟨(R Z627 u69 69),Z1640,(R u121 Z2528 121),Z3614⟩,⟨Z840,(R (R Z1875 u5 5) u53 53),Z2764,Z3860⟩,⟨(R u70 Z1100 70),(R u57 Z2078 57),Z2906,Z4120⟩⟩,⟨⟨Z460,Z1468,Z2382,Z3337⟩,⟨(R u70 Z668 70),Z1710,(R Z2591 u122 122),Z3666⟩,⟨Z911,(R u6 Z1924 6),(R u117 Z2788 117),Z3881⟩,⟨(R u71 Z1152 71),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1234 57),(R u100 Z2269 100),(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z550 u44 44),(R (R Z1533 u90 90) u96 96),Z2422,Z3413⟩,⟨(R u71 Z726 71),(R u100 Z1778 100),Z2680,Z3759⟩,⟨Z1001,(R u7 Z1974 7),(R u117 Z2835 117),Z4042⟩⟩,⟨⟨(R u7 Z296 7),(R (R u91 Z1373 91) u123 123),(R (R Z2327 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨Z599,(R u91 Z1579 91),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3495⟩,⟨(R u1 Z795 1),(R u100 Z1837 100),(R u117 Z2733 117),Z3826⟩,⟨(R u6 Z1071 6),(R u48 Z2019 48),Z2863,Z4081⟩⟩,⟨⟨(R u65 Z402 65),Z1445,Z2360,(R (R Z3314 u96 96) u112 112)⟩,⟨(R u6 Z638 6),(R u1 Z1655 1),Z2541,Z3619⟩,⟨Z858,(R u117 Z1886 117),Z2768,Z3864⟩,⟨Z1110,Z2117,Z2911,Z4125⟩⟩,⟨⟨Z474,(R Z1479 u125 125),(R u48 Z2386 48),Z3352⟩,⟨(R u70 Z677 70),(R u100 Z1722 100),Z2613,Z3696⟩,⟨(R u91 Z933 91),(R u70 Z1940 70),Z2794,Z3885⟩,⟨Z1158,(R (R Z2193 u44 44) u59 59),Z3095,Z4154⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u121 (R u91 Z1258 91) 121),Z2298,Z3198⟩,⟨Z567,(R u32 Z1538 32),(R Z2429 u112 112),Z3422⟩,⟨(R u71 Z732 71),Z1789,Z2684,Z3764⟩,⟨Z1032,(R u71 Z1988 71),Z2840,(R (R Z4049 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1393 32),(R u48 Z2331 48),Z3246⟩,⟨Z610,(R u32 Z1593 32),(R u57 Z2496 57),Z3531⟩,⟨(R u1 Z811 1),(R u100 Z1843 100),(R u117 Z2742 117),Z3830⟩,⟨(R u6 Z1077 6),(R u100 Z2043 100),(R (R Z2881 u52 52) u64 64),Z4087⟩⟩,⟨⟨Z425,Z1452,Z2365,Z3318⟩,⟨(R u6 Z648 6),(R u65 Z1676 65),(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨Z884,(R Z1900 u69 69),(R u117 Z2780 117),Z3873⟩,⟨(R u7 Z1126 7),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57),Z4130⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u32 Z1484 32),(R u48 Z2390 48),Z3373⟩,⟨(R u7 Z688 7),(R u100 Z1731 100),(R (R Z2619 u52 52) u59 59),Z3713⟩,⟨(R u91 Z942 91),(R u70 Z1947 70),Z2806,Z4021⟩,⟨(R u32 Z1174 32),(R (R Z2219 u105 105) u123 123),(R (R Z3099 u122 122) u123 123),Z4162⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u91 Z1351 91),Z2302,(R (R Z3207 u122 122) u125 125)⟩,⟨Z577,Z1550,(R Z2433 u112 112),Z3437⟩,⟨(R u32 Z751 32),(R u100 Z1828 100),(R u100 Z2689 100),Z3784⟩,⟨(R u117 Z1039 117),(R u71 Z1997 71),(R u117 Z2845 117),(R (R Z4056 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z370 1),(R u91 Z1410 91),Z2335,(R (R Z3259 u123 123) u125 125)⟩,⟨Z618,(R (R u32 Z1610 32) u64 64),(R u121 Z2516 121),Z3602⟩,⟨(R u65 Z830 65),(R u100 Z1849 100),(R (R u117 Z2750 117) u125 125),Z3840⟩,⟨(R u70 Z1091 70),(R u57 Z2070 57),Z2896,Z4114⟩⟩,⟨⟨(R (R Z446 u2 2) u26 26),Z1459,(R Z2377 u112 112),Z3327⟩,⟨Z656,(R Z1687 u105 105),Z2579,Z3651⟩,⟨(R (R Z897 u66 66) u90 90),(R u6 Z1918 6),(R u117 Z2784 117),Z3877⟩,⟨(R u71 Z1144 71),(R (R Z2164 u105 105) u122 122),(R u121 Z2943 121),Z4137⟩⟩,⟨⟨(R u91 Z506 91),(R u32 Z1496 32),Z2395,Z3380⟩,⟨(R u7 Z697 7),Z1758,(R Z2644 u123 123),Z3721⟩,⟨Z953,Z1952,Z2814,Z4028⟩,⟨(R Z1186 u8 8),Z2252,(R u57 Z3106 57),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1213 u72 72) u96 96),(R u100 Z2263 100),(R u57 Z3124 57)⟩,⟨(R Z522 u67 67),(R (R Z1528 u90 90) u96 96),Z2419,Z3388⟩,⟨(R u71 Z714 71),(R u100 Z1774 100),(R u100 Z2676 100),Z3739⟩,⟨Z980,(R u7 Z1968 7),(R Z2830 u53 53),Z4037⟩⟩,⟨⟨(R u70 Z278 70),(R (R u91 Z1370 91) u123 123),(R (R Z2323 u105 105) u125 125),Z3226⟩,⟨Z590,Z1575,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3465⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u100 Z1834 100),Z2695,Z3823⟩,⟨Z1057,(R u71 Z2004 71),Z2857,(R (R Z4062 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z385 1),Z1429,(R u48 Z2345 48),Z3295⟩,⟨(R Z628 u69 69),(R u1 Z1644 1),(R u121 Z2529 121),Z3615⟩,⟨Z845,Z1879,Z2765,Z3861⟩,⟨(R u70 Z1102 70),(R u57 Z2080 57),Z2907,Z4121⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R Z1476 u125 125),(R u48 Z2383 48),Z3339⟩,⟨(R u70 Z670 70),(R (R Z1715 u2 2) u36 36),(R Z2592 u122 122),Z3670⟩,⟨(R (R Z919 u3 3) u27 27),(R u6 Z1925 6),Z2791,Z3882⟩,⟨(R u71 Z1153 71),Z2170,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1235 57),(R Z2272 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z552 u44 44),Z1534,Z2424,Z3415⟩,⟨(R u71 Z727 71),(R u100 Z1780 100),(R u100 Z2681 100),Z3760⟩,⟨Z1002,(R u7 Z1976 7),(R u117 Z2836 117),Z4044⟩⟩,⟨⟨(R u7 Z297 7),(R (R u91 Z1374 91) u123 123),(R (R Z2328 u105 105) u125 125),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z601 u5 5),(R Z1584 u96 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3505⟩,⟨(R u1 Z800 1),(R u100 Z1839 100),(R u117 Z2736 117),Z3827⟩,⟨(R u6 Z1073 6),(R u48 Z2025 48),Z2869,Z4083⟩⟩,⟨⟨(R u65 Z405 65),Z1449,Z2361,(R (R Z3315 u96 96) u112 112)⟩,⟨(R u6 Z642 6),(R u1 Z1656 1),Z2547,Z3620⟩,⟨(R (R Z866 u2 2) u26 26),(R u117 Z1890 117),Z2770,Z3866⟩,⟨(R u7 Z1116 7),Z2126,(R u57 Z2923 57),Z4126⟩⟩,⟨⟨Z478,(R Z1480 u125 125),(R u48 Z2387 48),Z3353⟩,⟨(R u70 Z679 70),Z1725,(R (R Z2615 u52 52) u59 59),Z3707⟩,⟨(R u91 Z935 91),(R u70 Z1941 70),Z2796,Z3886⟩,⟨Z1163,Z2203,Z3096,Z4155⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u121 Z1260 121),Z2299,Z3200⟩,⟨Z569,(R u32 Z1543 32),(R Z2430 u112 112),Z3425⟩,⟨Z735,(R Z1798 u67 67),(R u100 Z2685 100),Z3776⟩,⟨(R u117 Z1034 117),(R u71 Z1991 71),Z2841,(R (R Z4052 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1394 32),(R u48 Z2332 48),Z3247⟩,⟨Z612,(R u32 Z1595 32),(R u57 Z2497 57),Z3545⟩,⟨(R u65 Z821 65),(R u100 Z1846 100),(R u117 Z2745 117),Z3833⟩,⟨Z1079,(R u100 Z2049 100),(R (R Z2884 u52 52) u64 64),Z4088⟩⟩,⟨⟨Z428,Z1454,Z2372,Z3319⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨(R (R Z892 u66 66) u90 90),Z1905,(R u117 Z2781 117),Z3874⟩,⟨(R u7 Z1127 7),(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57),Z4131⟩⟩,⟨⟨(R Z496 u3 3),(R u32 Z1485 32),(R u48 Z2392 48),Z3375⟩,⟨(R u7 Z691 7),(R u100 Z1733 100),Z2639,Z3716⟩,⟨(R Z947 u67 67),(R u70 Z1949 70),Z2811,Z4022⟩,⟨Z1176,(R (R Z2220 u105 105) u123 123),(R (R Z3100 u122 122) u123 123),Z4163⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u91 Z1354 91),Z2304,(R (R Z3209 u122 122) u125 125)⟩,⟨Z578,(R Z1560 u27 27),(R u48 Z2437 48),Z3441⟩,⟨(R u48 Z752 48),(R u100 Z1829 100),(R u100 Z2690 100),Z3787⟩,⟨(R u117 Z1043 117),(R u71 Z1999 71),(R u117 Z2846 117),(R (R Z4057 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z373 1),(R u91 Z1411 91),(R u48 Z2340 48),(R (R Z3260 u123 123) u125 125)⟩,⟨Z619,(R (R u32 Z1611 32) u64 64),(R u121 (R u117 Z2519 117) 121),Z3603⟩,⟨(R u65 Z832 65),(R u100 Z1850 100),(R (R u117 Z2751 117) u125 125),Z3854⟩,⟨(R u70 Z1093 70),(R u57 Z2072 57),Z2900,Z4116⟩⟩,⟨⟨Z448,Z1460,(R Z2378 u112 112),Z3328⟩,⟨(R u70 Z661 70),Z1693,Z2583,Z3661⟩,⟨Z898,(R u6 Z1920 6),(R u117 Z2785 117),Z3878⟩,⟨(R u71 Z1146 71),(R Z2165 u105 105),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4138⟩⟩,⟨⟨(R u91 Z510 91),(R u32 Z1497 32),Z2396,Z3382⟩,⟨(R u7 Z700 7),Z1760,(R Z2645 u123 123),Z3722⟩,⟨Z962,Z1958,Z2815,Z4029⟩,⟨Z1190,Z2253,(R u57 Z3111 57),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1214 u72 72) u96 96),(R u100 Z2264 100),(R Z3129 u53 53)⟩,⟨Z527,(R (R Z1529 u90 90) u96 96),Z2420,Z3390⟩,⟨(R u71 Z721 71),(R u100 Z1775 100),Z2678,Z3756⟩,⟨Z986,(R u7 Z1971 7),(R u117 Z2833 117),Z4038⟩⟩,⟨⟨(R u70 Z279 70),(R (R u91 Z1371 91) u123 123),(R (R Z2325 u105 105) u125 125),Z3231⟩,⟨Z592,Z1576,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3467⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u100 Z1835 100),(R u117 Z2727 117),Z3824⟩,⟨(R u6 Z1067 6),Z2005,Z2859,Z4079⟩⟩,⟨⟨(R u65 Z396 65),Z1434,Z2346,Z3301⟩,⟨(R Z631 u69 69),(R u1 Z1647 1),(R u121 (R u117 Z2531 117) 121),Z3616⟩,⟨Z849,(R u117 Z1881 117),Z2766,Z3862⟩,⟨(R u70 Z1103 70),(R u57 Z2081 57),Z2908,Z4122⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R Z1477 u125 125),(R u48 Z2384 48),Z3341⟩,⟨(R u70 Z674 70),(R (R Z1716 u2 2) u36 36),(R Z2593 u122 122),Z3689⟩,⟨(R u91 Z926 91),(R u70 Z1935 70),Z2792,Z3883⟩,⟨(R u71 Z1155 71),Z2181,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4151⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 (R u91 Z1255 91) 121),Z2276,(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z553 u44 44),(R u32 Z1536 32),Z2425,Z3417⟩,⟨(R u71 Z729 71),Z1783,Z2682,Z3762⟩,⟨Z1003,(R u7 Z1977 7),Z2837,Z4045⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1375,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z602 u5 5),(R u32 Z1588 32),Z2488,Z3510⟩,⟨(R u1 Z804 1),(R u100 Z1840 100),(R u117 Z2738 117),Z3828⟩,⟨(R u6 Z1074 6),(R (R Z2034 u8 8) u36 36),Z2875,Z4084⟩⟩,⟨⟨(R Z417 u105 105),Z1450,Z2362,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),Z2560,Z3632⟩,⟨Z875,(R u117 Z1892 117),Z2771,Z3868⟩,⟨(R u7 Z1118 7),(R (R Z2138 u44 44) u58 58),(R u57 Z2924 57),Z4128⟩⟩,⟨⟨Z481,Z1481,(R u48 Z2388 48),Z3359⟩,⟨Z682,Z1727,(R (R Z2616 u52 52) u59 59),Z3708⟩,⟨Z937,(R u70 Z1944 70),Z2797,Z4015⟩,⟨(R u32 Z1168 32),Z2214,Z3097,Z4156⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u121 Z1261 121),Z2300,(R (R Z3205 u122 122) u125 125)⟩,⟨Z574,(R u32 Z1544 32),(R Z2431 u112 112),Z3427⟩,⟨Z739,(R u100 Z1826 100),(R u100 Z2687 100),Z3778⟩,⟨Z1035,(R u71 Z1993 71),(R u117 Z2843 117),(R (R Z4053 u26 26) u90 90)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1395,(R u48 Z2333 48),Z3257⟩,⟨Z613,(R u32 Z1599 32),(R u57 Z2502 57),Z3550⟩,⟨(R u65 Z824 65),(R u100 Z1847 100),(R (R u117 Z2747 117) u125 125),Z3835⟩,⟨(R u70 Z1086 70),(R (R Z2061 u72 72) u112 112),(R (R Z2885 u52 52) u64 64),Z4089⟩⟩,⟨⟨Z434,Z1456,Z2374,Z3320⟩,⟨(R u6 Z651 6),(R u65 Z1682 65),Z2568,Z3644⟩,⟨(R (R Z895 u66 66) u90 90),(R u6 Z1909 6),(R u117 Z2782 117),Z3875⟩,⟨(R u7 Z1129 7),Z2158,(R u57 Z2928 57),Z4133⟩⟩,⟨⟨(R u91 Z503 91),Z1490,Z2393,Z3376⟩,⟨(R u7 Z694 7),(R Z1744 u66 66),(R Z2641 u123 123),Z3718⟩,⟨Z951,(R u70 Z1950 70),Z2812,Z4025⟩,⟨(R u32 Z1178 32),(R (R Z2222 u105 105) u123 123),(R (R Z3101 u122 122) u123 123),Z4164⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u91 Z1356 91),Z2306,(R Z3210 u122 122)⟩,⟨Z579,(R u91 Z1571 91),(R u48 Z2439 48),Z3443⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1830 100),Z2691,Z3789⟩,⟨(R u117 Z1045 117),(R u71 Z2000 71),(R u117 Z2847 117),(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z376 1),Z1421,(R u48 Z2341 48),(R (R Z3263 u123 123) u125 125)⟩,⟨Z622,(R (R u32 Z1612 32) u64 64),(R u121 Z2523 121),Z3610⟩,⟨(R u65 Z834 65),(R u100 Z1851 100),(R (R u117 Z2752 117) u125 125),Z3858⟩,⟨(R u70 Z1095 70),(R u57 Z2074 57),Z2902,Z4117⟩⟩,⟨⟨Z451,Z1462,(R Z2379 u112 112),Z3333⟩,⟨(R u70 Z664 70),Z1698,(R Z2588 u122 122),Z3663⟩,⟨Z902,(R u6 Z1921 6),(R u117 Z2786 117),Z3879⟩,⟨(R u71 Z1148 71),(R (R Z2166 u105 105) u122 122),Z3052,Z4139⟩⟩,⟨⟨(R u91 Z512 91),(R Z1506 u26 26),Z2398,Z3384⟩,⟨(R u7 Z703 7),Z1763,(R Z2646 u123 123),Z3733⟩,⟨(R Z973 u52 52),(R u7 Z1962 7),Z2823,Z4030⟩,⟨Z1193,(R u100 Z2257 100),(R u57 Z3112 57),Z1193⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314680 ok2314680)
