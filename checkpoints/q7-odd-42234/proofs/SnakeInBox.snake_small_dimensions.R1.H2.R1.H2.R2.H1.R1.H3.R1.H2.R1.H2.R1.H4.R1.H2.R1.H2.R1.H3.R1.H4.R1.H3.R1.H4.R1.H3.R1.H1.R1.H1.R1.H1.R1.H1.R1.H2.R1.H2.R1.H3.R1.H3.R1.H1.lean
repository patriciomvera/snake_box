import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2464240 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 119860189937736) (lf 128104447385737) (lf 128104447385737)) (lf 8560262142083443753096) (lf 811043)) (node (node (lf 270353) (lf 3375433) (lf 270353) (lf 270353)) (lf 16040452267) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 8191327264458147414166) (lf 140203907735727)) (node (node (lf 12819095703) (lf 2031751) (lf 12819095703) (lf 12819095703)) (lf 55530236715075) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 1220741) (lf 3211553) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 125358687682646) (lf 102815948431523) (lf 102815948431523)) (lf 129206509461699) (lf 128108474425509)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 6107603027) (lf 68727060930637)) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (lf 12685107373) (lf 16711885013) (lf 132507192074449)) (node (node (lf 3422855203) (lf 14362484822) (lf 3422855203) (lf 3422855203)) (lf 117111747322053) (lf 69825364451407) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3195179) (lf 237585) (lf 237585)) (node (lf 4094042157) (lf 139653278580836) (lf 4094042157) (lf 4094042157)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 10537345173) (lf 3318163) (lf 10537345173) (lf 10537345173)) (lf 12819308695) (lf 14698569875) (lf 139104396091621)) (node (node (lf 6241361947) (lf 15301910628) (lf 6241361947) (lf 6241361947)) (lf 11732696719070832476190) (lf 12765570287405265141786) (lf 203416228479026)) (node (node (lf 95119098552483) (lf 116558433779736) (lf 95119098552483) (lf 95119098552483)) (lf 5839052867) (lf 140202699612375) (lf 17249067257))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (lf 1433647) (lf 7449747535) (lf 61030211084363)) (node (node (lf 14429642899) (lf 3391851) (lf 14429642899) (lf 14429642899)) (lf 12416524441) (lf 990910679573217476) (lf 8523751535)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 999919527894007962) (lf 141303956185273)) (node (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 1477224663142154248) (lf 17248788697) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 16644636744) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 58829979639883) (lf 15772442819)) (node (node (lf 1319057) (lf 3490121) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 12396576851988690042896) (lf 62129722712165)) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466222637210) (lf 9076798001593970114710) (lf 1144046262788374702)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (lf 46734412161093) (lf 14832804045) (lf 140754468831452))) (node (node (node (lf 188423) (lf 3309861) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 138552827412566) (lf 129204361715875) (lf 129204361715875)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 5839151171) (lf 110016382146554406048989228)) (node (node (lf 120409073885339) (lf 10200743941) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 136903762026649) (lf 141303419347121)) (node (node (lf 11208532131) (lf 15302008932) (lf 11208532131) (lf 11208532131)) (lf 7822338331541218279556) (lf 12913148743045081579550) (lf 140204310388927))) (node (node (node (lf 368669) (lf 3457325) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 14832738507) (lf 136904835899561)) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16577454247) (lf 1531274456545771540) (lf 139104396091565)) (node (node (lf 6241624093) (lf 16107217008) (lf 6241624093) (lf 6241624093)) (lf 140200551866543) (lf 121510733439179) (lf 16510632146)) (node (node (lf 125905692565667) (lf 128653061865496) (lf 125905692565667) (lf 125905692565667)) (lf 118210990497987) (lf 140202699579599) (lf 17249050865))) (node (node (node (lf 1302673) (lf 3473729) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 7449731143) (lf 13355938164705535279146)) (node (node (lf 18143619768341) (lf 3342701) (lf 18143619768341) (lf 18143619768341)) (lf 16711622825) (lf 990909030104334484) (lf 69826572574767)) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (lf 13356277955) (lf 51133398294557) (lf 1153058410315186360)) (node (node (lf 783718705347707014) (lf 109963645616186) (lf 783718705347707014) (lf 783718705347707014)) (lf 114912455614601) (lf 999920078052524192) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 12175328519692063703115) (lf 59930162520133)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 16174948559) (lf 68726792478821)) (node (node (lf 32437539397651) (lf 3473789) (lf 32437539397651) (lf 32437539397651)) (lf 1548349) (lf 119311441764505) (lf 1974385)) (node (node (lf 10625473221738958618640) (lf 11275477032) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 97926090784102505085681668) (lf 16980353181) (lf 1153060608667254972))) (node (node (node (lf 1237127) (lf 3309863) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 131956025983066) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1679437) (lf 1044961022799544484)) (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (lf 12685090965) (lf 14430150867) (lf 139104396091627)) (node (node (lf 120409073868947) (lf 13422862408) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 136903761928345) (lf 9445818464107210014896)) (node (node (lf 15235080355) (lf 16107315312) (lf 15235080355) (lf 15235080355)) (lf 8412670172896167501956) (lf 17114587355) (lf 1153061708850118846))) (node (node (node (lf 1417361) (lf 3195187) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 16913465468) (lf 12684992683) (lf 12684992683)) (lf 14832738501) (lf 132506789159081)) (node (node (lf 47830836371475) (lf 3539301) (lf 47830836371475) (lf 47830836371475)) (lf 135252279607446) (lf 119311307530437) (lf 9298240007368016167084)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 1144019321196232862) (lf 122610245066907) (lf 17114783959)) (node (node (lf 15369314469) (lf 139648178307096) (lf 15369314469) (lf 15369314469)) (lf 963880284776317062) (lf 14967087313) (lf 3187075))) (node (node (node (lf 1433735) (lf 3457347) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 14966989007) (lf 131407546245323)) (node (node (lf 10330428900450345598984) (lf 3441009) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638710399019) (lf 1540282755446358038) (lf 69826438324303)) (node (node (lf 86441664369572614550798358) (lf 14630838362) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 13624729795) (lf 68725718556701) (lf 1153058409375531192)) (node (node (lf 10920724715757726105608) (lf 125356808634426) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 128107132035269) (lf 1153042465383121056) (lf 3244301)))) (node (node (node (node (lf 172037) (lf 3490077) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 16644735060) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 97318524526761) (lf 16174948553) (lf 68726792478765)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 136903762043081) (lf 1657386792661942320)) (node (node (lf 725166411895472272) (lf 13422960712) (lf 725166411895472272) (lf 725166411895472272)) (lf 125907571876035) (lf 1826911) (lf 210015244632126))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020251173) (lf 128658162139236) (lf 3020251173) (lf 3020251173)) (lf 7315497035) (lf 196819964149798)) (node (node (lf 117108257235091) (lf 3490139) (lf 117108257235091) (lf 117108257235091)) (lf 12617973908) (lf 14698602707) (lf 130307900350669)) (node (node (lf 1286173) (lf 14362386518) (lf 1286173) (lf 1286173)) (lf 8523341871) (lf 52232909840411) (lf 9445818463007429755056)) (node (node (lf 55528088969251) (lf 16912621692) (lf 55528088969251) (lf 55528088969251)) (lf 47834058006599) (lf 14967038111) (lf 141304359002361))) (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 1695823) (lf 1080992018976014504)) (node (node (lf 10671562903) (lf 3457383) (lf 10671562903) (lf 10671562903)) (lf 171527639466008) (lf 121510599237829) (lf 9298240007367613317292)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 1441185969646010400) (lf 8191345281055680184474) (lf 141303956299961)) (node (node (lf 2751782947) (lf 117659019165736) (lf 2751782947) (lf 2751782947)) (lf 1477224663142154308) (lf 14967054497) (lf 3260675))) (node (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 16040714443) (lf 131407411765419)) (node (node (lf 119307280507029) (lf 3391859) (lf 119307280507029) (lf 119307280507029)) (lf 11584834534455803985946) (lf 119311441748167) (lf 140203907735787)) (node (node (lf 14966595743) (lf 15704580202) (lf 14966595743) (lf 14966595743)) (lf 15235375299) (lf 14832853197) (lf 208915598770236)) (node (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 7969930299079227113608) (lf 6778806339) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 125357748158536) (lf 101716705222793) (lf 101716705222793)) (lf 1663051) (lf 15772459235)) (node (node (lf 401425) (lf 3408201) (lf 401425) (lf 401425)) (lf 12819226791) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399583387) (lf 9076798002144061571222) (lf 140203773485263)) (node (node (lf 14966579351) (lf 16912449543) (lf 14966579351) (lf 14966579351)) (lf 46734412128323) (lf 121510733455517) (lf 141304224653501))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (lf 129207314800843) (lf 130307497681093)) (node (node (lf 14161191059) (lf 3424597) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328720) (lf 5704933443) (lf 68727060930605)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 12685107357) (lf 14564368537) (lf 132507192074417)) (node (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 125907840344261) (lf 69825364451359) (lf 141304358953199))) (node (node (node (lf 368657) (lf 3244331) (lf 368657) (lf 368657)) (node (lf 7315267629) (lf 131957099724906) (lf 7315267629) (lf 7315267629)) (lf 7315497029) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (lf 16577454265) (lf 8043744303020015894674) (lf 132507057823949)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 12819325103) (lf 122610379350227) (lf 2023651)) (node (node (lf 11342749859) (lf 117657945423896) (lf 11342749859) (lf 11342749859)) (lf 5839118407) (lf 122610245099679) (lf 17249067249))) (node (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (lf 3288719403) (lf 5302214727) (lf 59930565173323)) (node (node (lf 14429708439) (lf 3441003) (lf 14429708439) (lf 14429708439)) (lf 16711622825) (lf 8117540287063797563540) (lf 7584211023)) (node (node (lf 2214846491) (lf 13422362631) (lf 2214846491) (lf 2214846491)) (lf 5033730115) (lf 1810525) (lf 141303956054201)) (node (node (lf 11342766243) (lf 16644374568) (lf 11342766243) (lf 11342766243)) (lf 1477224663142137864) (lf 17248788689) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979607107) (lf 15772442787)) (node (node (lf 1450129) (lf 3539273) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 12396716465226540220432) (lf 68727060930667)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 14564384981) (lf 1080995317913600174)) (node (node (lf 2214846493) (lf 10200743953) (lf 2214846493) (lf 2214846493)) (lf 55530505183301) (lf 16980353237) (lf 140754468831420))) (node (node (node (lf 319495) (lf 3326245) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 139652339056726) (lf 129205167055019) (lf 129205167055019)) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 945840594210685075) (lf 3408215) (lf 945840594210685075) (lf 945840594210685075)) (lf 3959840787) (lf 5839151123) (lf 110016824868412175078228012)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 16980091053) (lf 16711885001) (lf 141303419314385)) (node (node (lf 11476967587) (lf 15704342545) (lf 11476967587) (lf 11476967587)) (lf 8412634141899923931268) (lf 12913288357382577569822) (lf 140204310257855))) (node (node (node (lf 630829) (lf 3440943) (lf 630829) (lf 630829)) (node (lf 90673421238059478307651620) (lf 16644964464) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906480331) (lf 128108474212521)) (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (lf 104465954029718) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 85837127663781805736280084) (lf 2031621) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 121510733439131) (lf 17114800375)) (node (node (lf 15369281699) (lf 131951596797976) (lf 15369281699) (lf 15369281699)) (lf 118211393167559) (lf 140202699579551) (lf 17249018097))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 7449862223) (lf 13355929156955920744490)) (node (node (lf 31337759301653) (lf 3285391) (lf 31337759301653) (lf 31337759301653)) (lf 16711622809) (lf 990910679573102740) (lf 8523735147)) (node (node (lf 6375596059) (lf 14362001415) (lf 6375596059) (lf 6375596059)) (lf 13624713411) (lf 68725718605901) (lf 1153058410315055288)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 128107668906183) (lf 1153043565163249824) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 125358553464916) (lf 58827831877675) (lf 58827831877675)) (lf 113813212455107) (lf 1603340847750594628)) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 14027432137) (lf 59930565189709)) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (lf 4094124077) (lf 14564384969) (lf 1657386792662171728)) (node (node (lf 10805829789) (lf 12482723857) (lf 10805829789) (lf 10805829789)) (lf 97926681079912863791333380) (lf 139103053717709) (lf 2089087))) (node (node (node (lf 1368199) (lf 3375401) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 16644784218) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5436448843) (lf 1062975421309026468)) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (lf 12416491669) (lf 14698586323) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 14227767301) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341807) (lf 9150562459341049888920) (lf 8892402629997261095088)) (node (node (lf 15235113123) (lf 2031633) (lf 15235113123) (lf 15235113123)) (lf 1630279) (lf 14967070879) (lf 1153061708849987774))) (node (node (node (lf 1679505) (lf 3227955) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 17047683198) (lf 15906218155) (lf 15906218155)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 10256524826167014998022) (lf 3359079) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 135252682260630) (lf 121510330785989) (lf 8855504637150434525356)) (node (node (lf 14832345243) (lf 17046683653) (lf 14832345243) (lf 14832345243)) (lf 4228358201) (lf 122610245001371) (lf 2089207)) (node (node (lf 15369347237) (lf 102265856147496) (lf 15369347237) (lf 15369347237)) (lf 963883583311200390) (lf 17248805085) (lf 3195139))) (node (node (node (lf 1695879) (lf 3490115) (lf 1695879) (lf 1695879)) (lf 91277957943850287122169894) (lf 16040730831) (lf 131407546245291)) (node (node (lf 10330428900450345582600) (lf 3457393) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33539064487979) (lf 1540278906820018198) (lf 69826438324271)) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (lf 14161600707) (lf 12839352759550854397980) (lf 2072701)) (node (node (lf 10920724719606218145800) (lf 128655343566906) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 128107668906181) (lf 1859683) (lf 3260685)))) (node (node (node (node (lf 303109) (lf 3522845) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129206375243971) (lf 1603340847750348836)) (node (node (lf 3422773267) (lf 3244369) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 119311441666201) (lf 1657386792527724592)) (node (node (lf 1335331) (lf 14227767313) (lf 1335331) (lf 1335331)) (lf 117111747289283) (lf 52232909938767) (lf 210015244501054))) (node (node (node (lf 6198790635083801870468) (lf 3506473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094009387) (lf 131956697071716) (lf 4094009387) (lf 4094009387)) (lf 5436448837) (lf 196819158614054)) (node (node (lf 10537312403) (lf 3277149) (lf 10537312403) (lf 10537312403)) (lf 12349374612) (lf 14430134467) (lf 130307900350637)) (node (node (lf 2214830107) (lf 14630469637) (lf 2214830107) (lf 2214830107)) (lf 8523341855) (lf 12765570287955625001034) (lf 811091)) (node (node (lf 55528357437477) (lf 17046683665) (lf 55528357437477) (lf 55528357437477)) (lf 5302198343) (lf 17114587343) (lf 141304359002353))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 5436465227) (lf 1117020815994978472)) (node (node (lf 14429659287) (lf 3506535) (lf 14429659287) (lf 14429659287)) (lf 1515689) (lf 121510599237781) (lf 1957999)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 1441185969645944864) (lf 999920078253867162) (lf 136905775456473)) (node (node (lf 3154452519) (lf 119858042454056) (lf 3154452519) (lf 3154452519)) (lf 12101424440460528091144) (lf 17248805073) (lf 3293443))) (node (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 14966972615) (lf 129207851638955)) (node (node (lf 101715631349911) (lf 3424627) (lf 101715631349911) (lf 101715631349911)) (lf 11584825526706189451290) (lf 119311441748119) (lf 132507192090831)) (node (node (lf 10671579287) (lf 16107044871) (lf 10671579287) (lf 10671579287)) (lf 8338874188302428700867) (lf 16980353243) (lf 208915598639164)) (node (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 8560226109437932765320) (lf 6778806307) (lf 3211535))))) (node (node (node (node (node (lf 548899) (lf 3424531) (lf 548899) (lf 548899)) (node (lf 128105521225897) (lf 128656283091016) (lf 128105521225897) (lf 128105521225897)) (lf 58829979623499) (lf 15369789635)) (node (node (lf 663569) (lf 3424585) (lf 663569) (lf 663569)) (lf 16040452263) (lf 62127843434569) (lf 1071985919098699946)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911211163) (lf 9076770979996205891734) (lf 140203773485231)) (node (node (lf 14966841503) (lf 16912539772) (lf 14966841503) (lf 14966841503)) (lf 55530505150531) (lf 139103053766861) (lf 141304224522429))) (node (node (node (lf 1613957) (lf 3178789) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 10403111059) (lf 3473749) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 5704933395) (lf 68726792429645)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 16980091067) (lf 136903762026697) (lf 141303419347177)) (node (node (lf 3422871587) (lf 14630920282) (lf 3422871587) (lf 3422871587)) (lf 125908377215173) (lf 69825364418639) (lf 141304358887615))) (node (node (node (lf 630801) (lf 3309867) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 16644915306) (lf 4094009381) (lf 4094009381)) (lf 7315628109) (lf 132506789388457)) (node (node (lf 14295441557) (lf 3514795) (lf 14295441557) (lf 14295441557)) (lf 16577405079) (lf 1744981) (lf 132507057823917)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 12819325087) (lf 122610379350219) (lf 2023635)) (node (node (lf 125905424130211) (lf 119856968712216) (lf 125905424130211) (lf 125905424130211)) (lf 98530627489893313900199942) (lf 140202699612367) (lf 141304224751857))) (node (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (lf 3288719399) (lf 6375989323) (lf 13355938164705535475786)) (node (node (lf 7895918115861830975622) (lf 3457387) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622809) (lf 990910679573217428) (lf 7584210991)) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (lf 5033746499) (lf 51133398294605) (lf 136904835801273)) (node (node (lf 11745435815) (lf 138549740404776) (lf 11745435815) (lf 11745435815)) (lf 114912455614661) (lf 17248788641) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12175256455500821782594) (lf 1053967672365564066)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (lf 3288719401) (lf 14027448525) (lf 62129722712141)) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (lf 103366643761306) (lf 119311441764553) (lf 1144046262788145326)) (node (node (lf 2214846489) (lf 10201735192) (lf 2214846489) (lf 2214846489)) (lf 55531042054213) (lf 14832803997) (lf 140754468700348))) (node (node (node (lf 581639) (lf 3162407) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 125358956118106) (lf 129205167022243) (lf 129205167022243)) (lf 1053962173263995074) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (lf 1378133375235407890) (lf 6107586627) (lf 110016824881924623227781164)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 16980091037) (lf 14564270233) (lf 141303419314353)) (node (node (lf 15235063971) (lf 15704662122) (lf 15235063971) (lf 15235063971)) (lf 8412670170696942895236) (lf 14967070935) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3457327) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 14027432133) (lf 136905372803273)) (node (node (lf 47830433718291) (lf 3457381) (lf 47830433718291) (lf 47830433718291)) (lf 135252682408102) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 10805813403) (lf 2031749) (lf 10805813403) (lf 10805813403)) (lf 17114325167) (lf 121510733373595) (lf 16712130775)) (node (node (lf 11611218085) (lf 16644243480) (lf 11611218085) (lf 11611218085)) (lf 118211393151171) (lf 9371950412022486253726) (lf 1157564759124410608))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 14027448523) (lf 13355938164155175485482)) (node (node (lf 84626873552489231146975240) (lf 3375473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614182553) (lf 1761367) (lf 7449960527)) (node (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (lf 14161584323) (lf 68725718605853) (lf 1121531562716496056)) (node (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 128106595147913) (lf 1153043565163184288) (lf 3178765)))) (node (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 120410416455883) (lf 1603340847750594596)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 7583703085) (lf 132505178579145) (lf 59930565189677)) (node (node (lf 50029859659795) (lf 3539325) (lf 50029859659795) (lf 50029859659795)) (lf 4094124061) (lf 16711885015) (lf 1657386792662171696)) (node (node (lf 10805829785) (lf 12483436602) (lf 10805829785) (lf 10805829785)) (lf 112713432342723) (lf 139103053717661) (lf 69826438225983))) (node (node (node (lf 1630343) (lf 3408169) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 10182728842672787832836) (lf 3359067) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12684927125) (lf 14295916739) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 14228168788) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341791) (lf 1794139) (lf 9445818464107209818288)) (node (node (lf 1017906985415508131) (lf 2031761) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 47833655337027) (lf 14967038159) (lf 1153061708313116862))) (node (node (node (lf 1417373) (lf 3277107) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 15906611405) (lf 1117024664621449416)) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 121510330785941) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 17046741118) (lf 10805813397) (lf 10805813397)) (lf 4228358193) (lf 120410684874907) (lf 2023639)) (node (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1646665) (lf 14967054545) (lf 3219847))) (node (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 13893198023) (lf 130307900137643)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (lf 11584834534455804051498) (lf 1540282755446259734) (lf 8523735119)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 15235342531) (lf 12839492372788972978204) (lf 68726792364093)) (node (node (lf 10920724719606218129416) (lf 131953878499386) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 128106595131529) (lf 827491) (lf 3293453)))) (node (node (node (node (lf 565253) (lf 3490079) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 129207314784459) (lf 130307766132963)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849705) (lf 1728595) (lf 62129722662989)) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107757) (lf 136903762043033) (lf 132507192107241)) (node (node (lf 2617548835) (lf 14228267092) (lf 2617548835) (lf 2617548835)) (lf 125907840311491) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 7379382255801213173892) (lf 3522857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234859) (lf 16644866148) (lf 7315234859) (lf 7315234859)) (lf 6241787981) (lf 196819963920422)) (node (node (lf 117108525670547) (lf 3342685) (lf 117108525670547) (lf 117108525670547)) (lf 12617810068) (lf 14430134419) (lf 139104127639757)) (node (node (lf 1946378261) (lf 14630821978) (lf 1946378261) (lf 1946378261)) (lf 69823216705583) (lf 12765570287955625000986) (lf 811059)) (node (node (lf 10773096719422698307588) (lf 17046839422) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5839069255) (lf 17114587295) (lf 17249067261))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (lf 15906349229) (lf 5436465223) (lf 1117024664621220008)) (node (node (lf 10671546515) (lf 3539303) (lf 10671546515) (lf 10671546515)) (lf 1515673) (lf 119311307415701) (lf 7584211051)) (node (node (lf 14832345237) (lf 11274616839) (lf 14832345237) (lf 14832345237)) (lf 1441185969377509408) (lf 999920078253801626) (lf 136905775456441)) (node (node (lf 3154436131) (lf 125355600674856) (lf 3154436131) (lf 3154436131)) (lf 12101424440460528091144) (lf 17248805025) (lf 3326211))) (node (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 88520954912905) (lf 3473779) (lf 88520954912905) (lf 88520954912905)) (lf 11584834533905444192282) (lf 122609976631447) (lf 132507192090799)) (node (node (lf 12819095707) (lf 16107233392) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 14832853149) (lf 1711436585126035516)) (node (node (lf 128104984289445) (lf 116561655005256) (lf 128104984289445) (lf 128104984289445)) (lf 8560262138234951729288) (lf 876643) (lf 3244303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6789194545579406164104) (lf 131954818023496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 50033081278531) (lf 15369789603)) (node (node (lf 1187977) (lf 3457353) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 62127843418185) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637226) (lf 9076798002144061472918) (lf 1144046262788374734)) (node (node (lf 8191210140627843104918) (lf 17046683655) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042021443) (lf 139103053766813) (lf 139104127525053))) (node (node (node (lf 73735) (lf 3227941) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 16644751446) (lf 102816082649251) (lf 102816082649251)) (lf 981897982156300482) (lf 130307766132901)) (node (node (lf 14161207443) (lf 3490133) (lf 14161207443) (lf 14161207443)) (lf 1080961228892078224) (lf 6107619411) (lf 68726792429613)) (node (node (lf 120407060603027) (lf 1187973) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021037) (lf 119311307448473) (lf 132507057856721)) (node (node (lf 3422904355) (lf 15301640209) (lf 3422904355) (lf 3422904355)) (lf 125908377247941) (lf 69825364418591) (lf 141304358756543))) (node (node (node (lf 368645) (lf 3326251) (lf 368645) (lf 368645)) (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 13758980293) (lf 136904835899593)) (node (node (lf 14295474325) (lf 3375461) (lf 14295474325) (lf 14295474325)) (lf 12819161239) (lf 1531274456545771588) (lf 139104396091597)) (node (node (lf 6241361941) (lf 16107044869) (lf 6241361941) (lf 6241361941)) (lf 17114325179) (lf 122610379350171) (lf 1859795)) (node (node (lf 11611185315) (lf 125354526933016) (lf 11611185315) (lf 11611185315)) (lf 113812943986883) (lf 140202699612319) (lf 17249050873))) (node (node (node (lf 9961593105864873607174) (lf 3440961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 972894631594852500) (lf 69826572574799)) (node (node (lf 6375612447) (lf 14227767303) (lf 6375612447) (lf 6375612447)) (lf 97322144410151951708749891) (lf 68725718605909) (lf 1153058410315186392)) (node (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (lf 128106595147973) (lf 1153043565163249872) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 14027448521) (lf 62129722712109)) (node (node (lf 50029859676187) (lf 3441021) (lf 50029859676187) (lf 50029859676187)) (lf 104466155389082) (lf 136903762043093) (lf 1144045712696787118)) (node (node (lf 2214830105) (lf 11274616849) (lf 2214830105) (lf 2214830105)) (lf 55531042086981) (lf 16980353229) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 1053962173398212802) (lf 1062977070778040484)) (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (lf 12685090981) (lf 6107586579) (lf 132507057873125)) (node (node (lf 120409073901723) (lf 13422362629) (lf 120409073901723) (lf 120409073901723)) (lf 1135011022429847708) (lf 16711884953) (lf 9445818464107210014928)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 8412670172895966150788) (lf 14967070927) (lf 1153061708850118878))) (node (node (node (lf 1286289) (lf 3522863) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 139654083887216) (lf 11611234469) (lf 11611234469)) (lf 15906513101) (lf 136905372803241)) (node (node (lf 47830836387863) (lf 3506533) (lf 47830836387863) (lf 47830836387863)) (lf 135252682408086) (lf 1531274456545656852) (lf 9298240007368016167116)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 17114325151) (lf 122610245066955) (lf 2040055)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 927851487757353094) (lf 14967087321) (lf 3162371))) (node (node (node (lf 1302663) (lf 3424579) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 14027448519) (lf 131407546245347)) (node (node (lf 10330428896601853558792) (lf 3408241) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1531963) (lf 1540282755446358086) (lf 7449960495)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 15235326147) (lf 68725718556749) (lf 9445854497302006923448)) (node (node (lf 10920724719606218145828) (lf 119859250413626) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 119311039013061) (lf 1153043564894748832) (lf 3195149)))) (node (node (node (node (lf 73733) (lf 3277083) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 131955623329876) (lf 58827831861283) (lf 58827831861283)) (lf 129206509478091) (lf 1603336999258325028)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 16174948557) (lf 68726792478797)) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (lf 8389107771) (lf 14564384921) (lf 13577312605488510795824)) (node (node (lf 10805813401) (lf 13422362641) (lf 10805813401) (lf 10805813401)) (lf 117111478853827) (lf 9298154428528259072156) (lf 210015244632158))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 6241755211) (lf 196819964149830)) (node (node (lf 10268876947) (lf 3391835) (lf 10268876947) (lf 10268876947)) (lf 12617973924) (lf 14295916691) (lf 139104127639781)) (node (node (lf 981886983952629915) (lf 14362001413) (lf 981886983952629915) (lf 981886983952629915)) (lf 8523341883) (lf 52233044189211) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 4899528771) (lf 17114587351) (lf 1148553160883421374))) (node (node (node (lf 1679517) (lf 3178809) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 8707854109071898132676) (lf 1117024664621449384)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (lf 3825541145) (lf 117112149942421) (lf 9298226494919463764140)) (node (node (lf 12684894365) (lf 1187847) (lf 12684894365) (lf 12684894365)) (lf 1441185969646010416) (lf 999920078253867210) (lf 141303956300009)) (node (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 44535120453701) (lf 17248805081) (lf 3227907))) (node (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 14966972619) (lf 131407411962059)) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (lf 11584834534455804051482) (lf 12617996332616565440534) (lf 8523735087)) (node (node (lf 12819112095) (lf 15704342535) (lf 12819112095) (lf 12819112095)) (lf 14161633475) (lf 14832853205) (lf 208915598770268)) (node (node (lf 97318121824421) (lf 16644522042) (lf 97318121824421) (lf 97318121824421)) (lf 8560262142083443769540) (lf 7181475939) (lf 3326221)))) (node (node (node (node (lf 1122437) (lf 3522847) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 119861129461846) (lf 129204361732267) (lf 129204361732267)) (lf 120410416439491) (lf 128108474425541)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 5839167571) (lf 62129722662957)) (node (node (lf 87421711769747) (lf 3473791) (lf 87421711769747) (lf 87421711769747)) (lf 8389107741) (lf 14564368585) (lf 141303419363561)) (node (node (lf 2885984291) (lf 14362001425) (lf 2885984291) (lf 2885984291)) (lf 125908377182403) (lf 52232909938719) (lf 1720444884026638398))) (node (node (node (lf 7379454313395251101828) (lf 3162411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 138553766936676) (lf 3288703013) (lf 3288703013)) (lf 7315529805) (lf 1612349146315407398)) (node (node (lf 14295408787) (lf 3211615) (lf 14295408787) (lf 14295408787)) (lf 103366442385556) (lf 14698569923) (lf 139104127639725)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 69823216705567) (lf 12765561280206010400794) (lf 679987)) (node (node (lf 10773348923200854310916) (lf 102264782405656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5302181955) (lf 122610245099727) (lf 141304358969585))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 6376005711) (lf 1925227)) (node (node (lf 118208171532435) (lf 3359083) (lf 118208171532435) (lf 118208171532435)) (lf 2039993) (lf 121510330671253) (lf 69826572574827)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 1441184869865881632) (lf 990912328639266970) (lf 141303956185305)) (node (node (lf 10846892702916925472774) (lf 128654135607336) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1477220814650114056) (lf 14832836817) (lf 3350935))) (node (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (lf 12819226795) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 119307280490633) (lf 3506547) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559979) (lf 9076798002144061571270) (lf 140203907735759)) (node (node (lf 14966579355) (lf 2031623) (lf 14966579355) (lf 14966579355)) (lf 46734143692867) (lf 121510733455565) (lf 1711436585126035516)) (node (node (lf 128105521160357) (lf 117661166649416) (lf 128105521160357) (lf 128105521160357)) (lf 8560262142083443769480) (lf 811075) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2464240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f865a1877e979717dc0db8be9011a022c028804f17e602b428a89a117ea2634294853101f226744cc849f071a132c45287e5119a184c15b86870d121d3c56482cf065e2f2c4d881d70f0a2f825fac99117e602b40358959009e249c07382d717de032c56485210192003c0f44bf3836e0aea5f8c2df13692fbe077803717b12fb65308bda97d707b438a4be98116021c103820f03ae193c53d89b094c329844654be785be0ada5f2c3bd0c752f8e375863897c32f8439a47638ec626d25f0c6db0c712f7e1c5861297a31f243c44bc98d0e1e3a464c5f70d260e3c3094763979226440dc81bb119222840db89ad0bee2f443b18bdf13421474287898d133a184c34386910d261a244dc89b117a6158c26784c709462f525efcbdf133a26b42fb86130d0e1a4434489b913622f4c26d82ba97bf127c2658bdd815a0aea3b1c9ad0bee1d8c3b28613176f023404586870d122eda5edc6910ef12f465e88bd98a5626625ebc2df05752f564ab892500fa02bc0598a7297a71f143c44bcb80d601a419283510f721e22545c5f714ff1a2430947d3920e1f4a3eac7d5070e2a2a423ca7f00cd1f7e423840d0fbe22525e4c9ad0bee2f2c4d88689119206dc30989b5179226645e8c38d179f14844ce4bc98116021c3298bc88fa319b4333843908191f3e00387cf0fa220940de4bcb836e2f2c4da4bcd8eaa14225e5c08b010e193c5e4c2e3041d2f1e0eb8638978b06dc3438abc97871c3c39a47ed8fda01325e0c38d0c252efe579861294f31f4453c4bbd8fd622a45ddc3bd09dd2ee63488776976f1ce44d84bb5871a2ece3098a6394c6232a5d8c38d0c262bc42634b0789722c1a5d3c74906ee2e9c2a48788975f084c10b853d0a76044c08c840b080a29ca3cec3370f392236482888c975b0dac22383ae975712cc2ad4ba9897212c42cb4ba7953a109a5d2c45500b6164436b4ba388a20ea25d0c51514412e7e295851513fd2e7622883ae9737022404689a10a2a17ba542c58715092e6639c827b0e5d2e5e0f182d0910f23d44434b95839a0aea5c9c6870c592e461d284ea971f250c348893e971b1b845b44b8b85d61daa5c4c2eb0ed12e1e46386e10fd6245c3d04b858eee2e0e5738908954b1be45524b8196ee20ca5bfcad309dd2df648188ac96f718ec55081f096f32a342774b77923222a25bac29703e92dce56188c696e323343cc87e5123d2dbe3a18b6d83a219143174b6b8bfa2da61de863696cf12cc3a44b658c061d225b1c1cb03d12d860e886450c061abc3174b3188be2cc25afc8c31007019c3ef880296bb2d3c3cb4b5b91a624644404b338e9e2cca5acc1310ac12cbe25c8b2e96af032c5864b5585be1db25a9c369079d2d46361805a907b1fa441e4837920620da5a7cae7118d2d3637a87969697245c3f588c70c2d2d265798abe968f007400d8ae0968b0e943164b2b8d8e2caa5a1ca6111452d063708b3f8bea18da59ec5f50c752cee2fa86e10c712ce61a38308966f0a0c03d4b358eaa2cd2543ca87122d2cd628a8b3385be1daa598c4610f2d2cbe2d68502965b24344644b2b8d92016a408c8c510212ad63a68ab496532b443cc4b278c9a1d9a31fc6eb0c7d2c962c48b238742138240ac90510292c863708798963f194c5754b1d8d362af258dc7eb122e2c663708796962f1b9c3cb4b15864a0c22589c9170fd623b438a483990720d5c3f28868961f007400c8b0e96230e9c02d4b0f893e132a586c74f05be0b3a585c3170ef52c263f28838960f16fc2118560960b0e6c2704b038d9a016a57cc75115f12c06486890a95ff0b6c1674afd8a1e1daa54fca9f122d2bee3f088d495f312c428585b70a052bd62598af495ef10942b04af58aee156a453c2db05a11f9e3f388a695e7132c578c8cd11ea2292577c88315db24344504aeb85d21db2574c6f50f312b9e48c891695cb17042844ae3877618da570c5f50c2d20be480882e95bf075c56448598fd6216256ec3a5080122263f3888895b71adc3c54ad98a4a1d9a56bc3c309de11ac31b4ad58f422b4e4568ad19206247243ec90110f92b3e2fe8740959b129c2cd83c309dd2b2e1d9863695931d3c16f82d0958f1f2c3b34ac5878617f43768636958724644694ac188a2016a55fc38d0c2d2af62fa861495771d2c3e0852f0ed52ae605f84e4956f12843a04a9d88922a7255ac4b10a1e140a131c263043121d61b18435081a0e4c446890510e92ace318862f08a61b1402d4ab18c6218bc22983a8954f11f45534aaf845a1a12556c5f70d12199a555c5f70d221992554c90911bf246446f4aa7850e01ea552c74b0f7e1eba551c44b04a6016a550c8d3153f24644194a9d88961e2254dc6070e912a6637f87bb0f5d2a5e47a88d8952b02b42644a938262156a548c613151f1f944664a8d950e22a2545c7d3000d2a263f088a109912a1e3f5889e950b161402d4a83865229b2540c67f0d0a0974225805a94ff1fec53ec04d0faa1fba53dc6dd0c7129e63e7800694ef1824212868294eb1824305801494e7001c02687cf120a1fb2538c007112e24143e74a6f911a241444b4a6d8d7e1af402d4a6b884617142ab4a69878e107c1bd4a67800e019c3e989070ff529963fd806694c71ddc530c7e3121d297e1b7836b0cf9297606d850494b7070c15d4a59818a139a52bc1d10c61) (ReplayFast.packedGroup 6 0x29d41ba8621035a1832636c69b18d92216481888498ff00440528bc28cf719ec1874c7d8eaa1d225e0c5f50d362f0263dc6db0cfd30ce2f98c3298f30cc43cc4c638af61e1a58dc6370dba26b23c3cc07011a022402780530f0e2c6c2cb8c6313692c6e2c58b1a98ef2a5c4574c758dd626b2639c5f50dc22b463a0879715a223ea638c9910ca60ffa633c79b18ce2472614c7cb13692c6e603808d0f0e02242f789a51852158c63889a1136a26e44d487cb0f8226c44de869b0b3a2c6a638c4b1180e02343c380890bde26e461489a90ac626d43e587c10e9a26c44de84ff0d360ecc636c777121e319e48188d7168130ce370863698531e1c603808d011217bc637878718ce013c0298597137231b46038563136a12c404680890bde1f2c3a684ff076626c46148c53186530a64d88c330dc2243c48188d7185131b6603808d0f0e02242f78c6d18df31344de4c6d934a301c04687870112319c2f7856318de31b256ec64715b931be18889a10b3a26e43bd89091232245c3cb89b50f96304a636c787009e014c6338597136a1d3c16f876d05720adc26a8c6b8c421d22633cc6713692b76046808715b931a61d984ee98cf1e1c603808d0112318a632c2970e3123ce47a88f298c71f1c2f74c618ea213fa5a2c6431689317e360808d01161f14320873898bb12c427f4787980e17843c38b9b973626d262dc3370f311fee3a887ae8fdf019c3fd8907052a1fbc02647878bc226946038563094e26d4290852b133a26643c389a9071a131c44f891911a6316c4de859d1819316e3a587af0db62fd61de8b3e974f1b841de8b7996fe1e5a3c3c9b500a6013c29085970a5e26744d285e10f0e26f42ce84ed00d601a42b1874f05be1da45bc80ad0fc20aec19286210e920d443b18b0c8f0f1784029804f136a14842cb8c070e961ecc29589990a5e26344ce8787068e2652261c00f0026130a3c3c74b0ac60bbc3c38bfb11422434406883505be1da432086491362264416b8297006e2fd40fa4787980e1d2c3d7806b00a201b405682df05720aec3b48787039619043108ba7045e1a0c38547fd8ffa019a62cc3bd18af13bc4578c5591ea236431b4c538d161dda628c7530e912aa65548666989f0e5c32a4c4d8f8226d2625c69b0c2531263a88502988f14845994c398112021c1758529187131160db8614988717f44d64afd8e9a2bf2620cac3121130fe3898c3d922e30ee48c88ec96372c6c3bb4c1f936201b403586870d361a2c4d48c1f135930e60628108986f2e0c3bd4c3597061e5a58dcb1b121130ce5b289ac986320f40fa4c2f8112021c06d8c2d85ca041a615c6dd185317f431b4aaf8c162aba613c10b0a7930966078748984714745c54c218b322c623f1c8d70fc624743cb4c1f8c061c3433e4c1d8d0e184a60dc5190ed92bee57d88f89833247460bc90311ad305649087e7098d304e37089b0982302b426648f7809e249c06d80e101911fae3f588f70e81303e00780110c19303624f83bd071a2a362778a8d098d2fc6046808700da2564029892717e1301e2e78c0698170c443bd4b79893e191c4cc83bd16f22fea604c29703e5301e2e987e5966626d23f0c0ad05711d8e0348959014e039236bc9ad0bee1d8c36b87e10c2a231c3f588d30fca1d2c307808d0116021c02989270f7e1cdc36d863707660ef44cc852507f60ebc1b68c008fc31a243f089b0980b0a5c38a4bef871a131a5e7c6db0e651b5e36b87e5937a1d8c4d685f70a5614844cc899d17de2afa36bcbd9135a17dc3b186d713721a4430a88cd0fca22943af808d011214844ce849f071a131c2b18567134a2ede2d885ec8daf1d8c4d685f70dae185434489b10c9a266455f8bce8daf231c3f58c050c9a26645db849d093e129c4ce86d71349301646687e5114a1d7c307805300a21b4c3c485630a5614844cc899d071a300e24f84c697ff1b7c3cb4bef918e1fac4698bee8daf1d2c294898d1332136c3b1860f135a014c02889270f7e2ffc36b858109d20eac600c36f0e912ffe2fb808d01161ce439a864f0db6264401b83bd0c6e234c3f58881118e0f7c30a837d0d2213a42c089b8976f0ef43df874b135a17dc45488d309de18dc2cc86db0f5d1f863488bb70f8a26e226dc9ad0ec6136c4c68523133a02b42fb85170a5a26844cc849f071a2d2226dc0ad09b61f844da4bfd85d21da25fdc49f09911f864d685f70ec61f825fcc6db16d12fce2bd878c8fc314543f089a097a71bac3cb44db935a1a4434489b913621f2426d4bc38852158226dc4db0d0e26b434889b90d1226c45e9808d011601b40358bc297a71eec3c544db89b626d2572c75115c92f2e3e4873495e72f041c68af289b7039c027892709b626843a6850f0192003c00880a30c1e2fda26dc31101ce183c4d6808d0116013c4938bcb17e61a1c34489b10f8a1ce45e9875b09b60324007801101462fde306874897e702b43b189ad0bee1f82435c92306b21fa63f4886a97e30ebc1e983fa97df0ef45f4c6eb0c6d2f2e3b189ad0bee26e43488bdb121e1f8c46586148fc314ac2908999133a127c1c68af30c311d8e4d685f70c1e0234045805300a206dc3b187e1101a235448d89b517e22fa44c88bcb05760adc05683250dae14bc4c682d717de032c3a782cf06620d1c4de87990db61b7c4d887cb0e69)) (q (ReplayFast.packedGroup 6 0x5245bc981002922d64c48014916325e400a489392ca0052447c975002921ce4b0801490e325c400a486192b20052038c071002901be0378014806b00d400a403380660052039c073002900c60188014809b2184026400790c2001a415c8611055019e46080668fb723043ed486f9182224a3f9c8eb0fe51f7647587dc8fb323ac3ec4819920220623ebc9010fad209e48088269037241c40d486d920e223a420c907108120fe482883e905b2414416484b9206212a40fc903103d0276481809c90b7243464b4855921a22da429c90d10b5214648c88b4900f21b4403417190da05c20a5c86d02951fde43687f6902721b4409481d918a2072400c8c510011ffe46287fe909f231445c484d918a22c21b3c8f506cd09ce47a8272849723d4125474191fe1d02425c8fb0e81212647e874086cf21c41b3481f90de0d9a40ec87306cd0ab642a82ac90372144156481990a60ab2139c84d04e5201e4278272900b212c139424b9092092a0b8c81f02e1200640e81708297206c0a547ff9032052a04ec80501391fde403809c80cf200403347f38ffe019a026c7f700991fc63f8804c8fbb1fcc02640078fba001a3edc7db000d1f663ec80068faf1f5c0034a918bee2a42578c5f515e131fe3a68ce0985f130463f4c1b8dba2daa31fc5fd0c7d2e8e01a8ca2832302040c841bf803606fa0dec01b0379077e01581de878b00b41e24393803a0e4a43ac01d10e9122604284888917021424540b5803202d25cec64718352d4e28e8c2e893700d45a94025804a2e8a1e9c02517390f4601a83d2879f00d41e843ad806a0f3a01fc025075900be017803e854f023424d40c980420322150c08b05410a9604582a484c7022c15341998112066201dc02f007500f6017803c846f08dc1314aa7806a2a9a072c03101c90ea601283a88547022c15141e9806607a21d7c025075d0eae01283aa876300941d841d5804607525b1c44716c52eb60128bac9a1f19243b64d0d8846155a567cc3d0f3123e648688f9159d342e211867c9a131cc423987389a0f0f5c3894d0580720ffa681c4230901239647a88e49a0316642f44cff8a2613fa67ec039021133ee2ce8a1091c324344704cf98e961ec267bc39906f533d61d1863499e705fc1844cf18d661ad402d4cef94da1e2a676c225060d1fe63fc806699d7094c1184ce98ea216dc3d94ce783560c1a3fac04d11821fd2672c59d094e13ba671c68b0ef1338628a876a99bf0ecc27f4cdd862232d266dcb8318a51f4e3e9800690ef241c43b48ad920622b42784cd9835e0c1a66bc6030c0e08c41834cd58a621db2669c24f060d334636d87b68edf1d3432985190edd333e11683068a031d142804c1b8e9a306a666c74d0ed9332e1cc862c99931a2c50a4cc58c2a1c5431c81b71989331e2e087b6998b0a2c0eb8206998712e43a44cbb8e9a32ea660c211155932fe3248768997b1a6c3bc4c3b8d3632d2469cc3b11a532ee3298c1a9973129c5084cb789060ffa65ac7150ef22c044774cb3874618b25a8c30f060e054454046d18d8a2d42367c6cf00b21b42658c0a918490e4630a861b0bf20e42657cc410c7132b602b80550da532ae25985810f1a2eac654c55704ba054454e805a994f169c3cd4b298e7a29d43cc48d79652235a652c297066e0d5a651c345154d32862ca859300b5327e2c7859100b532760c2835099370aec15b815b0191326618b89f295632ac40128630976317d45d84c9791f21d0264ac1c50c5d2cde0198b3699271c041a487b09923193c5fe4c8f853a1c0439b4c8d869a1ec2593c74d0a322c9a645c38d11b1322628a8766990f12e42ad4ab78b6e1fea548c38d15222ada642c3470f61245e48b863898db0d3c3d94c1f8ab615741bb8428980f05442af4afb877a1d0457d86368ff324143fc4a91952223f25b1c36b08512bc631b891796e6184a405c021004a13a2069c06701a61ffc475880a92170b8432b48d9898e2bc430b48cd868e0b4a465c7b911b108ee63187870aee08ea454c2970e3522862b18b0a85670acc318423b937223dc603808d0112158c4ce849f115217bc297852b131a26641de88cb135208ec4d888cd122e18f431b81d70bfe1804450890d115613cc0658ac89143228448584c709921ddc1c486a317a9245e36d86e1137a23663a587ae919b127c035895911aa236448688f5114222bc26484f3015a032c3a78ac905be1da415d864916c508ee24f83bd119626a4046808b0c821ce439b86870d5e1b6c4d685fd0476243446a86368477228448588e111f2131c264877f0cce1d041c4837f034e08ec5ea48cb811a022c2fa838d098e227c45088a51232243447a88d31106233431b83df17821b6c01b89b11322193c39b48a991ee13b4046808712b201b42b185e10f821f2c4de89b11152266448b89a90bea1a6c63687770766243c1fc890306fa232c30949178c8e10041ff839907a522a64de89b10dc223dc24f87870ac60ef463689a91152246444f8909098e314c3bb837d135a1a1c301862d183e1d5c2a48748915322a4469891709e618f43cc80cb03ae0cc43a782d295bb149456e4c838d360e34640c7771686131a451c9031145315648188ca901f240c4074a7598aa247a47bc9a1136a1d343c384b9180e15dc28a850309fe038447b892712b20b7c15d876d0e92) (q (ReplayFast.packedGroup 6 0x2c044798abd0c262d1c59d8beb0eee1de46dc8245033a11040a4838b8fea20a40de42418dc217d434d82410f2e247448f8c5511e6341c3094241877a1b8424386e10d360e2c38a8241168e231c5478ae712221e641aa8778871700b437085f50d3623c447788ed18aa2c045738abd0c262d1c3bb87790f3209141c5814904ce387653e8e1c890f17d434d8db9133e23c44778c551602184c5e0877706fa266c2b184b107af142c2704241805a1b842fa869b0e261c5424383d70c26231c5478ae712221e643bb877904ce38740a4824114f9099e370869b04de099c59d88d391a61c5270ec4671c3705bc5324b1189ca139c0af8b1094f717f453d4e198742372a70bc00b001a00c270ac5a1169938462538e109c27141423d849a9c2316745dd4e0f8b4a2d32706c3df12c5382e2d087969c1316745104e07894214f25bcc59d13b10ee637383b916f12c8648d8b209c0b16945134e039212214429d47418fce1d02700c28f06ad37fe3e3858b09d613942f885eb0e8a11c4226876707e20a9a6fec3e706d20eaa5afc4b30aee13922d4cb5f0b51377660b8b7d1bb937ee44b84889bf316e42da8d509bef2a2c5a78bfe9beb2a3c4244db9810a36e219ec33d0dd21e62581c6cb160537ce1c68a8a9be305542f84def8b1637b625884e49bd700b401484f29bd31b7c3cc4de7894223e26f2c489009a22726f1c5410a760464089856514e537865738d4c9bbf147c2bb84b31af137761de8ddb8c6e1cec2774dd986361dea6ebc3190d461de25f5cb3b0d362fac55e4dd58c02076431c4dd389c237461b58dcf888e0eaa1c8c87714fa06ec1c84d578e86355a6dbc49f17750f666db83d89b7b128426343b5876a36f26e6cc1b1419372e258850d09c1372628884e49b8f12cc2c084e49047208c0c84dc58a6223aa634c49f18d1370e223855e9b8318bc3198647075136fe326876c94eb1bd41dd8a75169936f625484ee9b770a4c35187149b73020c38c4db796ee22026dac51d199936ce0658d549b63127c2774c2d81b614746164daf877a28a2565c5f3159536b64ac855e9b5714946bc4d9b9b36155a6d4c6af0c59369e128867e9b4b13043a44da3890e1a343894da18a7a10dc2a04d9f8dd6291a6cec03707bd366e0bf855e90471fcc4114d99819603ba6cbc1e70599365635b878e86e30dc423a83ac9b271adc3194d9186321de411e82f49b1f0cfc19e8a649b1b06ec3538abc9a27344c4844d8b8962139a6c4c0db0eaa0b3a6c3cb830f3536161de83e09b071d3c3a448bb84de099c0f945738ae61f7445d4d81801622c26bfca610ef1024604884ab09e135f63758a449af70e9431a4d438eaa350a6bcc3a509c135de1cf84e0823b205c08e4d75952e21225bfc5a516fe2d321c1c7f9070629926b9c0b301e535c63c6878b0d9a2a126b7c38d07bd0e0e3f683830fa535b60d7822e9a8312e43a6851d1a8135ae24f8a2a9ad30e342654d6780fe020c0fa438389460e0c2634d658eaa35026b1c37d0c6535866aa89a09abf24744b44d5d871a186a267c38d099d356e0eb896c9ab3182c6abc2230cfd355624f84f09aa7127c4254d51801a00240194cab8cce10e43364ca98c061aec31943e3806e0f8a603c78d0f1232a42ad480b8b021e343c4825d0966202c6558c070d6e1b2c02d815102b6157c2748d4f88ee2d8a603c5810f1a1e2412e84b3101632ac603815b00b62a742af80a112b1301e12e84b30b02202c27284e90a4a114c1d5805b06d6301a611c74d184535363708c5a9a97128c2528a789a931bac3cc44af895e1f5a52ec75514b9351e287874d0ecd351636e8c049a8712c42888d4181b6140a69fc1db03b2299a69ec29706ad34ee54b891f18b534e644687ec9a6f2b4c3cb4d358fd2248a699c6df1a6317f462c4d2f8e9e1d9a568c5fd0dd62b42696c6eb144534ae25a839f06f534a62fe8a389a4f1bac51c4d25867e0cf44234d238e9e2e2a125c1bb06260a44109824a9a431d3c2948b8a934b0464539407b934a0034004800b00f5347e3a587b29a3b214446f8baf0ccd092e34a824a9a37246c4b44d1990b6246a68bc8ab177534563eb88909a272b9c4b44d11843e1a02670c5c90b960032651c47108f60ffa64bc22d16a12f8e368805b13130e9c319498585020a140da4981845a33c433f497d99e219f24bcc07908ee1a14462822e92eb00d40188504885f11dc217497188f60f424b6c5fd17c525a619b879a92ab25544b2ca490d2229024b0c6dd0cc925660bf813292ab29244a48a4089b7136c4d449518bea1a4430949498bee184a486c90d14861a4451d494580ea1c324a0c60b0e9124f638f87250cf924e625a89358c121d22498c18301c924b61d083f8924f0e5c1fc49198e9206b415b401f810e007a486c68b0d3628e2483c6090c160052482c4e702ba1382481c4b70e91240607082ce91ff015c09948fd8cfa231436c48fb85760ae412c81d491eb1494475c6470ed9231633e82530d0923063e08c7e802b252400a48b99272231245bc935118122d64a888b89163253445b489392aa22d2447c945116121ce498889290e325044474861925a21ca03dc93d10e100be4938860803f007c017403b803e00ea01ec01f00790036006807a8017002c03d4009801201ea00ac97d002923164b68014918325a400a48b9930a) (ReplayFast.packedGroup 6 0xeac04680871e322ffc48e891f182e23cc6198c05076631c2680cf2d13621d1c11d8f23133a13841b784e50e8617cc046808900d601a403680530c06181c6d583ad135a10a401789990dba028404f855f0a0a01ec4d084a71a023162796c7cb0fc93c9e74f83589e471f947938f2313521f94795c7c70f8226e412089bc9e530dbc1d74f238fca3c8c793c7cb13613c8e3038605005e014c0368603085226b43f2823b0e8e0234044806b00d23c8c4dc868b0bd21f042cc89bd17fe246c58087770ef2159c18b807b132a3c96098855e9e471f1c3f24f21936209044d44b9b86de0eaa277c5210a562e6c4ce8999093e0ef41c684ef0c262cb44554eed86de3bb278fc59d00f53c7628a87e4973726842db8b9a9e37129c68c8eb08fb31f641564f19811a02246804f17818a1392717c3ff1c5e100278ac6b9073a19f423e837a9e271d3c6484f11864a0c1a787c6890cc9373e52f8dce9d9f3b3c1684f0d82ba0094785c01101913c2611686829bb70aec15b815b1bb53c1e15b8f0586420c8c02d4e538c0e0aec15b862f0c62056c2298ddb84ba016a255c309061e057c128805a89532b0c5bb8ddb09de13d437a873b095212ac7294ddb95862ddc6ed4f0385d20bac01d484f909e2482217c379085d3bfe2588efe9e03181c3194eff8a1e1382257c45502be016a256c4ad095d2cae77f8591193e2cac193878a9dff1e343c4832916553bf6536832d0f193bee24c851f0bcd3be63528bde9def15dc6f6461b803a006c30d4ef5809a23a43544e49896639245d54931814e24c2779c745059a0b440c080e49c6f100471b83fc9de30fcc0124eef8576028c64d4ac18ea62502010c021158138ce0108e329bf300846fc4e178042385a581c0211605390e0108e4299df008467742678042099a588c021162137d60108df4980f00846034d71804235c26a8c0211aa12f8e0108be2930300844c04c978042325a038c02100e125f6010897c80df00840374031804200c2039c02100e500ce010803292eb00844ba4035804200d2650c02119411b4601086d0993f008464f4b5180422d42678c02119e1326e0108c9a974b00845d24b2b80422caa542c02115092a8e0108aa295670084559405b8042016a540c021150129b60108a6c950700845414bb7811a02245db4eed88a60eaa775c6dd1a613ba62ce87969dcf111c2134ee584ae0a8a771c15102653b86127822e8d931b243c54edf82a604d270dc45f1c353b763de878c9db722c476cc021006600c45644ed785720af417481d49dab169c19d879e9da71ef43c44ed1837606e45394b198b3a2c623b3c64d0ecd3b3e4a682ce9d9b038c1674ecb85c6193c3b84ec98c9e2b1a3ddc7bb0f613b1e0bd80e48ecf14ac3b34ec583ae032c1694d55819e35520b8c117066a05c26aac59f1aa93b0e1de838d1b393b065968abe9d7f17842ad4ebd831e02cc0a54e8383d20a147414ebb894e16742784eb9982e2cea75bc7c10ed53ad62fa86389d670cec4234eb18b3a1e6a757c7bb0f653ab63e387889d57127c2794ea98aae3a9e23f867c9d4b1c0c2e287b69d471edc38f87b297af06642f7494d850607a2011c7c70ecd00864a6802100462f5a750c3570ef23a7e58088649d3b1b7438a4e9b85b60aea6c9c6031b253a662fa86129d2f0dfc5394e95864a0af2749c387098d3a462b3877a9d1f1d443a44e8d8942159c2644e8b86920c1a744c23f06ad362e2888d8a9d0f08ac1874e8588ce18da741c27d0cfd3a061158349061d39fe37b87a09cfb08c41864e7b8c9a3942378c6f10ff139e625984e8977b2ef444f4e778ade1dda73ac2690ff139ce1b1840c9ce31d143d74e6f8b8e155a0a1c35d02860d5a736c7bd0f5d39ae21d843d180539a60a4814517f50ee62d283b89ccf16c43d94e65862e1de2731c22b0cfd1846580877715da216c30884c69cc316ec54c4e5f9a9620940de4e5d85ca1db22fcc5f90bf629e20f7c29703dd396e17186589cb30a5c72bc6e1196939562f6875f0bd1394e31d80cf1a7d23662fa88d89ca3090400a478191de2c043c04e4f871e0e1c5394e4d8fd62422725c5fd18ad392623b855e9c8f0eb428445d9833217640bb87b29c8b1a9c18e87809bdb142c6f64e438d761ae402d4e41818a0ae271fc311057938f62798e3b98ee18ea71ccb5b07c138de1b9846f07a138d61e083c314cd38ce195832d00b52b063c5878906560cb45604e3189e6216c4554e2f86d20f42716c90f18aa184a715c30904a20c3a714c1730bd1389e13481a304313896184830d04fe33aa711c1d10c5d0e4624483911131388618f818f06bd387e3bc8777063e0c7421e8de48f3b1e7461e8c049beb162c3c4878d04ba37d402d844f1bff179c2f88179033137d60ab815b1bfd2d1e16f874f15920b3404f834501c9121e1a3830686ab37d4309426783a21aec35c82b70576056c02d42418d3617d437084870f32090431b88d5182e2c04478877906aa1c52120c6e1090e1e6413383310f2e17d434d824111e223bc62a8c1716022af43098b4716761ddc3bc81d7088205241228beb136638763a78d0785be0b325f5c02d1c39090637084870f2e119c120802d0f32099c0b785f50d3636e438987f9112e2fac3098a8f12221ddc21e848897d7119c21d8488890f1b842fa869b123a246c48f8c55182e)))) (q (q (ReplayFast.packedGroup 6 0x2674043802f133226d43e087cb15ba3c844de402f936a00bc4ca80870f8226f419b80890f0e0234027899d0a4217a42cc87cb1362014c27789b9062e1e6c49187e90476264414b83571e3a30e44c6423b810e1f2c4d8804f133a14841718d0f1725014e3a789b4805f021c63780890f0e0234027899d136a14842f48599005e014c4d0806d8f2e377448e4053809e26742588f36805f00bc4d6808700a626f43e18f2280a731d4017c02f1852021a017c04f133a1b6c0178c13047626f2017c06d00a612cc25b84b5084e2abc017423b89b63142043c04f133a1f9429089b480d70c7c2b8877a80d315bc1c484c6809f26d403589bd009e136c0468089010e01a4036823b0a5e17a41758109016e1d3c3b18331066e26545a982cd0b9a1d242a884bf061e06bc01747638112013c297808700d626f411d808d0bd21664175810701961e6c48e8b7d1ac22d4c027473782160c22308c28f0fdd01f635182950e2901ae626806a80f70b74167406b809e1f9429789b4809f26d403e89bd009e1f9447b849f09de26e4046808900d601a4036823b0a5617b45db89990b322f6403d8d17093e136c5768b010992131c748877706fa0e341888687135218b43b287e0811718441c9407d809e1f94046808b01121d8c4d887870bda166462187970db61cdc4da88f7131a255c03e89250a56190432789991352264476183bd09522202621c8f7011a022402787870bda16643f2849f123a2df44da852b1e651e1e11d89b48ec726d447b804f0fca127c0468089047614ac2f689990b322e9a17fc1af061d014625f8748809f13bc4dc89b50f8226f43e589b10e9e01a4035806d0f0e159c03d88f709da131437082410e1a26a478c8991052e0b7c0278cb50622310a027c9b909b6014402786870d1626b433f8c430e920cbc17f8763059d3c66045808705c63c6278ec08b010e0b5416b8991048226a478cc1d10c92083a610c803118616aa5eac0cf0b4e13c2549c4c115252a360e582bc8f0f1e1c61489b08f0f31bc3c38999151a26d43238b939e5626a2546c8f7093e023404389b5047614ac78c840107fe0df41d98a8c8f0f01a4035806d0f0e01ec47b849f131a13bc4dc84c509b60f5464189b5135208ec5ea8b9318421ddc48788a3106e131c1be863103a206dc4c88b75806e0b5c5ba4c2189b6014c343868b135a18b41d484bf084a30842ab4bd584761d7c78c8ba68f0f31bc47b80890a6a1e1c04684ed00da01a43c985cd0bd216744da88f7093e14ac3e58999174e26c247bc98d09de26e4046808900d601a403689a111ee26d428a8f1d0e9a17a43e087cb0b3216b44de89b100f63ce44d484a10ace2d543238649133226443708797123a247c4518c1711e63a342638dd51b760e241bf8bd49727247448d88a31602131c3bb837d17253cee5a18e8c9e733c743e58f2b13613cde3aa84db0e913cd625c8c7c9a6712f406482bc98c7117c235871289df13bc3e389b498bf06dc15b4c4389b6013c15c87490982032258dc4250aad13be4da8f350d0e02340448c630bda16643f285150a4214ac4d0899d1332127c6998c43177622bc54b8b1b09de26a258dc3bd18be1adc58d89b0988717d44d486b7188534ce3f28521133a14544d0849f0a56266479a8687011a022463185ed0b3201a403685cd17e634cc4d4838d1d32127c0358069118e2ddc27880cb064a0d445864d33937a26644d08c5f0d6e26c469989ac9e6b318c3c44f3397762662798c2111e5f17f43334bc9864a2f22796c2bb013e326a791c6dd13613c7e1ba83ac87a30dd41e8424384860d5a0fdc2d303f60b3a680c18d06b1136e26d89b4990304c41864c718d221852619c5d70e692f66035806900da159c2d8807a97671a6c5d944db9866136c5ec466f8d16320226dc4db1352180c4d6866f13621b74029806d0c0a10a4619823b0e8e17cc03580690a4214544ce89a1093e31c41de8c570bae1f042ab8f1f137919be26d89a90c0630cc11d808d01160224035806900da317c32089b90cde1a1c29087cb0a2a17b44ce87371342166424f870f17762edc455807b16022fc62b387768cdf0234045806b00da1ccc39c87bf0e1d136e619852109b626c43078c33011a021c029899d1e5219bc4cc85190c9a2fc2337c4db136219bc327899118661d7c1c685f3011a022c68087350d0e184c46788890a2a14bc4d08ec3131934063378c330ebe17cc36d8c718476023404485150bda26845dac5990daf127c62c466f89b626c4619808d011631c44d086d7176a19bc3e58738976b023404587cb0e6d136e3078c3304761d1c0298f2317362ed44ce84e909b602fc3058609005d2ed668089b90d3609044de8f23133208ec2f9806b00d201b47958bb50ace2edc03d4bf197e20dd41fd4f238a5630ca680c7110c1e30cc11d85f300a2014c79587890d0e1b4c3378d01137a232c2cc84ee9a0308ec795878d064a26543c4868718e2268404580870dc2316c48e891f182e23cc5a08b3b180a0ef40eb89911332194c174820c98e31454619c74704763c8c4ce84e106de1394619860b017e00ba619cd0113523cb44d880530e8e08ec791899d09c20dbc1d5837d0fca1d0c4d686890dba30cc4de87b91372254459688ef180a2c7c4c84c339e5a26c436e8d0113521a24029874704763c8c4ce84e106de) (ReplayFast.packedGroup 6 0x338425d85089f9f0f2c2804fcd868e1eda379c6fd053a1cca378c6f30de134c63758d308a0f030415c45018a02141a7e5c5670a7d3f2603c807700b604d42118fc7054a1b3c12f4fc78e5a1c9412f4b899712156a7e2c4b317562e262ab8129083a016a4c6cb89131a2e2a7e1c74d0a1e3172676c32719d93b762c58edc9f831ef46744fbf8ca614945754fbd85b6376a7dccef303c600ca7a5c78b0f12164c7194a73836a0adc12882328a6f0bf417c82a905560c6c18c8a7284db07143184119866e046211ec6eb0fc625b208cc1190f323ef42588a2716661f2c3708a248233127425984b11f7228a418b8a1f096e12d445c819b133e25ac49b891d1236305c58088531e961a1c7df877b0232168c2d0856b0ada14dc39e82f9047a29f4532826d04d218e27dfc74709623ee45148fbd144e12dc25a88b91e720b7c59987cb144a1a6c51081cb0c66135c15d4119943e15b42b5891b10a62c0448e899f12d624dc17b884b1b2204646144fbd896214845134fb98962289c2908fb90962289c3a287c70ed53eee0e182b69f7312c416f8a268d8f1e343c486c71c653ede0e586329f6b247448d88e110960bcc3334fb380760fe2114c22900153ec62c58ed29313078c32e44d589aa0cac196898889ab0af47d584d516061e3a7d7c72b0bd53eb61a1800a9f57031c15e4fa98e161eda7d3c78f1f4b0ca4193805a9f47101442349898e8e016c5818988928b01dc4a24fa18dba2892595c7c916553e7e2fb8bdb0d222aa2121c24904853a261228e889f3b08841834f9b8dbe2dc2257c6fb0dfa0022017c02f095d3c0e0178f02895700bc2554ddb805e376a783c02f1e0d2cae0178b2a9ca700bc7294021805e0082719c02f1c6537e60178df8960700bc5814e43805e390a677c02f19dd099e0178266962300bc5884df5805e37d2603c02f180d35c60178d70901700bc4054be3805e2f8a4c0c02f1301325e0178c9692fb00bc4be400b805e002a004c02f00110036017800c99c300bc6704ca1805e3282368c02f0da12e8e0178ba2993f00bc64f4b51805e2d42678c02f19e12e960178ba4950b00bc5424aa3805e2a8a559c02f156500ee017803a807b00bc01e4aa7805e2a9a02dc02f00b52a060178a8094db00bc5364a83805e2a0a76fc30d060e05f476f4f99946a3ac452a4f97805e160c2bf805a9f2b055c7204f8785ba03147c34c718bee31c27bdc4b10ea22be42db850b01c2038c3db84ff08fa385c7bd8281061e054409a4f938c0a181c4584f91805e38cc3c58f8f84b60af26c0c02f001a36027c6c7b11c6a0b4a7c5c02f03a2388c31884531bb53e263a1874509e92c9e3e58b269e0b00bc7824f879c820aec7c2c25902be0cba15fc25d04b60afa7c1c02f097e016c54284190aad3e0623c8f7f897215843f785571efb054c78c4f7b86920c1c14087b699e7061467943d987b213ca7bcc4e509d2147c1d54f77805e16242c6805a9eeb003c56482df013e23ea3cfc79f18323ad27b9c6e109de2cea7b8c02f0012003476d4f6f8d0619f4140822e90c300bc0058009001a218277ec67d0d02182c63bc27f045d241601785850b0e38cc67747f7805e3bf43c444f5805e0e946bc862d0c62241422a825b00b5108663b84f48223004c2108230816329f43e980b102221fda7b6c0e105a53dae00880e49e3305ec78c4f69836e097a7b3c15503313d96094830c9ec70f2c27f4f618a3e12642f44f5f862e3a427aec31d052a0d5a413c827037d3d6e2dd8f598dfe1eba7abc6510e713d5614d87349ea7243c4518c029ea306040554203805e080c01d47d585561f527a7c09b02353d3662d8f4b970639927a4c3b317d13d1e28a84fe9e8b0e345784f4392361e827a0cc3517713cfe0d3821a9e7b1bac5784f399a26399279bcb011cc93cce1c68f2b877a2bc2791ce4d0eed3c862b0855702a604ca78ec9f50d3627c278cc0a502653b0e01787b31d861eba70bc02f0012385a6bacd7518553c560f282cc9e1f0b8c18781af03d13b861a68ee09e131724776c7030f5d3b8638287b09da30a1c3854ec7805e002c006800911693b0e0c08aa69c6b0a146214e1b81c6140a621c02f188537be019803105a5104e30484129a6712c46994709805e053c02d47078e0e01e43844391810a0e426f1c4a11bc5377600d8ed09adb00b471a4d3f805634fa209c4131e2935862fb8f0e92f311fc4bc4be98bfa2fa26a8c0851c3524063aa89009a57182c7844c838a1637ba63ac6051a5531be13e8d6c8c47188c7764c5f83563b82237c3fd08de1002626c0a51d8d2cde0178b369887002c6a84c398e9e0b946e24c298bfe29ca609cc7905992f660708ece976f0cc41ab4b93801e072c64d4b5386da12c41d44ae58ea22b762588748959f2bb460149bd806e0b5c0fa49b98ea60d1c16649b58eaa036c16e82d09363326c796800f1d9d26b606289a985ce0aea4d0c2db056d267629482ed13331d3c3b64995893e320a4c8c49f17612636298865892af06ac0ea4925864a1e3a47bc22d0cfd1fbe25c8ae48fcb078c16647e185be1da23c3c00f0352326a3b1c31d0ef11ac62fd819d0c2913be60c879e89b730dc3cc438986761e6a11dc2e501c9023634885f717b618541888c5e811306a40ea40878d3e1fb2029c6df159e3012027c6b10f1100be27789b9009e)) (q (ReplayFast.packedGroup 6 0x2eb42af907907ea0fcc83b87cd0be205340cc81331e3202844858104a1132444732508780ea41e413c828720ee0df439a864d06621e9c8225085814a03947d38108a10712fc2608070a10328fc5238a7f149941fe486877892cb29544b2895520fb2984732507b8482292a4aac95514a941e601f83b1002223fa83bc3f1089a0ec283ac44d0e6941b602b8059065d36b61f38369007d070683681c11b5a41bc7d65073838e097a838c7610eae2462836c1c11b5a41bc005827f166e41b43038629036941be0c2817d17554176486905d147d41b6836860b20d141b603a8dad0966004c007901302663e9c830c057204341641d54dad8382004c6d690210c0e18a4830906b001604bc0c2855d16c6107411683a90cfe190c386506b8506419611381b4a0c30d241a5800aa04336b40e08bad204206147d6505d948e1a2452650218aba04bc7d64dad8026003c81087470c3e0ebc5d680571b5a155a810c1c120c20fc41f990650c5241745b190692042002a834c28704fe19fa832c1c120c20fcc009837d075e2eb482f805720ba06dc007800b02660a1c2ae867d0b32416c83286530c9a2ccc3e38d290662419c3cd891d12363154580861713e228e451f8a3b062e338a833c9e714aa29044fd8a49149e0a5c36e83171875419683187890f92070c32b506386624112830c013007e0ea43038629088e417682e905f830a05f42ae505d80162cdc13f81b4a0b70d3c1a6800aa04b27ec4f8824113e93e9e0a78132838301dc0e080791f4e0d425f2ca2b17ca28327d3cfa70966070403b800f0b8a155c72484150266053c812905987e61392812c4b300260eac3038c509f4f070403c807700263e9c3038629204a1054211846d08ee37041d483f30c96190c82c8350a05f12e481750598bd23b4c82a9057856e0af416e8f66a0ab0c44525905393c6291452882970dba1a2c65a50518bfa18e2827ca17093e2892826c4b918c140960e0807900ee40941a8504b93da127c4f5423380260ea44c482328ab3004c00784b90eaa15640998057075241261f983e709fd08ce0da8059046540960e080770026003c2e282c91f9304cc02b814d07520fcc1f885e89f4f070403c80770026003c1d78bad00ae04cc1a882c98b8a15720e0d0251c9212cc18281c10c0e18a416441c1a04a12cc0e080131f9219341d58059088e11347d384b30aae11fc72483010c9e01e415087350ec20ada823ca391442280c1de8be89f93409472483010f1e0cc41be83471f9211dc6959045969e294a7e4c1c1204a3924180878f02520c142598013001e155c20a846d0756016c1f986510bce071c7e44b4f948a28f45288d49169e2542821cd270f3141066948d7d208540d63e185e6a04b070400990250c9a190401f50258b5e070481280130c860ea422380570c52003c2ae8301204d40962d7801303822eb481a837d075e015c6958d290662157481283010db641040db8a5320871e6448e8c550c2e28f2820c00f204d40d62e286ff2049409e15b82bd05ba03220e0c1c1204e12cc81a903f8c0e360a81ac5af206940f61748fbaa0770ba415b4f3d921a293c5218a3b144a40dc79e50358382409c2598e49060204a418280130aae10541d5805b0ca63e9c03c82a504bd409e0e090350c8e16bc8134e4b944a293c52190370dd6392a81cca4f047a290a81bc3bd140d40d61a38013075e2eb401f844d07ce16bc81a4d298bea34a27d3c1ad1b050b260da82c90e9107060e086070c523e9c72483a5060a26240da4fa78b5e07041a3902707e60f9c1f88fa7206b34ac819c7070901409e819834700260ea481384471a561c1a819c6071e693e9e7d385e6a05f1d5427f41c1a05e39241808129060a19541d0805b0cae070412f8205840a3c1a818c79b169e184a817c5af068e2eb40098d2b0e0e4092816c5af0aad40ae15b82bd05ce0322814c55d06021e3a813c0130752111c22683cf090140962ab84b3075e00fc22683e709013e9e20a8013001e3e9c2ad8305060204a43c787cd0eae191c3298749035a3f227d3c4b3075e191c7d387cca0470ca402d50218b6605dc2f443ef87de407e22683a89ca33944438497d80b610744be4f659e0a3d9280ec18102f60c3a80dc1091a1e007a58dc4bf1635406647088d4a02f1d1c282850308f63c7a80ac1db0dde18e27f7c00b1fdd35d62fe8d748d930cac3645013896639245b1855ea0231bec37e8e16a01f1cd43978275049a1914150500d9806131c2508a1ea01701d403b870aa0130aac3eb500785561faa42fc1c5156114462888f168683217c1a04d8b818a362a4d2c113134940162e585c91885400e1a785bd0f6d400601982d29fff036c28b850119d21fec1a78aa68f771c043dd4f638a1a3d8a7fec34d069e00327fdc1e505953fe62eb85d309c13fde2dd8e6c99c300341e68ce09feb0d340f28f6c9fe3109433e4e899d123fc27f9c2790e693fc60c2847f050e3fbe004800d11253a2623f8185050e002a0face89052207d26b9c18f1ae53fb607084bd0a113fae2128f6e9fd30a5c65a4fe782ae06627f2c00d0012002c45c4fe382ba03227f0c20d041609541514fdf85b63c527eec05b074e13827edc32f00ae055c0af82a70bd13f6664d80c900aa07527ebc5231eee13927eac1cb05753f4e00f81069fa3074c6ed863299c3) (q (ReplayFast.packedGroup 6 0x29445d98a4a8f5707042bd87aa98ef01e41a84b87919e1f9c50c8c03144d1eae0e0845107620f4c83b8bad06fa1eac7448185214216642b183312086193432990671a5231dc5268b872101410e5288279050e16642b183310ba61cd482e87771b0f361c5294e89838239ee5d683d300221c8c25f856098ef417419888b59a521ddc487890918aa2b9c4aa861320851eae0088723097e15843d4c5c51ff91e9e5968b010eee4202391c15302fa04ca0e0c1c10f4e31dc45a861f0c5241a473d839f096641bc1d283a70f521c8c23b80731a1a1904153870d0cfe089402d8b6514fe1d6c6f884e48e471ea48348a931f8a2eac0398225060219fc12f87230e191ea625987a90f561d223d4c4b31f8a089433f87a916c939ee3d388b50c3e41a463b81c11cf6061423b8e890c8e0e644584e899cf6061463b87a7116a187c83490bf038242e4846847f001a427c6864e7b8f4e22d430f90690c5231dc0e08b1b1526373c77e8073083a37046c04dc39e0a0af245acc7720be12cc45a878f064e0ca41808dc300b522d685f905f20de31dc86290c908ee1e9c0e08e89072e21c444988b51cf601cc6c04e89a0de11dc2cc84b306623744846855f0db611fc7448305001a1a0c4398d0d0be61d0c3d0891d182e2da484e8fe4a1930d0c63b50c5a0be41bc2598c770f4e070458d8a931756155c038887100e60c046e8878f1d8e42fc4498241002a19346c050bf868e31da83dc7a90e91417e63b87a703822eb482f8f251b9e41ec84687ad08fe003401f807311621934386508d8cfa1a043a383050abd41ee1438a5f00e1373e2ab855d0e8e0c143414c779b9e41ec83787a70c3e41a463b83509a1b00244584c77a0f641bc3d38dcf0c3e07041d283a70b6212cc8348bab1a1a04cc02a814d18ee19fc8468350a13f1904386508d8aae108c3d286f9054e17b283dc7a71b9e187c83481c120f606144bc800d1a22191c0c28009001a22c283dc7a71b9e187c83481c1163634443238efd116234362608d0d00113bf60be806f0982156a688d0b91a220ea26e7cdcf03821e9c77e906f06a207043d38efd20de16c482cc4b30aae156c6e88f7520b1373e0e087a71dfa12cc143890b14be373c03883f3157140a651e8a5320f6294277ecbad20be242c81490790aae25e423f8f2900b23bf2814cbad11fe00342af83af0e8e344602c8f6e92170a1c6888efc8f4f0704485909f211a1e243c78301064e0ca4809805b088e0e8c1ce90290b321e9c85f508d8382242c84f861f211a0e7c259901302621d243a788b0a11b0704485909f0c3e4234324864721723c9486250c798323522862c94d0e9e1d2425f90c380622b22469c2970dba1a2c469508d8382242c846909ea1832a4c84d855688ef002423b8f24a14316bc006508d8c3e18a41a3908d0b32428485e90bf07e60fc41d186431e0a1f3482b85f0a17f187c79a90b91e4a34c285ec4bf073a42ee3a482c31e0d3c962608f249a63224c45b88b9111e34c4439508d9526426c84650af940a277c51190af139142de827849f216d34c624f8d30a173111c1b583a8a1671d2416182baa13f428484f835100f22d8c0e09083121618a485982c30abe3dd415d50b78d16288a85aca49141a293c51583bd093e17f436e8c56a167427c0e0890b0c3e42841a890b1a1061d22857c3bd1b3942b679682d0a157294c5228a09144e42a66a483bd214f30645f450a594921a2c52750a38966314284fc5b1213d428603b8b6320bd34662fe8d191a91427e48586290c3e07041a787530e92130484d855d18033dd409981510579242e48584b31802070480981312136155c180878f20de40c62cc833106fa0d0c1a385af1fde0034818509d8a1e25d284dcb6306d601ca849c50b211d40c67638871111e17dc3489030a11f1d542818c5d1c2e03841e6803498033004485906f096607041a8908f21361484849509b896619541f9839709ca02fc038509985c61daa849d09109c9423e485906f18020d441438279211e30cc8098f7516bd30ce2ea8c32a1233dd4809508f921612cc03c908b96c6155a830c3f30ca9408605280e49803242c259901302fa3dd460085c5069a0034004906102653006485901302fa3dd42598557088e0dac810490b98021e243e3890b175a300484581c106fa423c81487890f4e166482f85af2122294a847cbd11803242c0e09093068e423c3a79099097e300284cc60d1b06130484a509780623b3a84ac8b51ca2224a849c90b2116423c5d6905f20ee1934327803f076212fc006836f00b2155c23f8a7f05421cd2847c3470662423a848c00d0012223c4388df70029423e1be9044a11b155c25f88b0a1170d0c48550879492293c4aa8a2b141a231c5618c1a94ff1d5c3a4490b8382242c5d6905f06a22eb484288ff14fd42162e2855720f312fc260807294ff16c42ae48ff801a002447f83ae92172eb40e090830abe242c03a8a7f0e9e32c45e5cee30f1d29fe5d681c12106242c2ab90790b3209e4143907706620df45e58d2914a61e6c48e8c55147a291453f8a4aa0f31e9c3c4490b975a0704841855f0aae421c4854f7581423e9a485cbad2106157c2ab834d00ea41e41fa83f30b320a0c198837d1216194c69490670b5a1e6c48e891b18aa2c04840907f06220b7c5648f750572039407a90849217) (ReplayFast.packedGroup 6 0xf4c1d7803f20ee2eb402b805907e619f43418f6f2202440e2d990dea20304cc114847f0ab93fbe2578fef205143fe50990e7a1ce286a878d0fd083a256433f821f21e143f633e82810d053fbe2a485b12176155c2ad83f307e22eb42f4817320b139460048e50989729042fa8c4a9ca33b1c0058e511fdd43be0f081b4a1670794144508d92b201c2830c0750e1a39ea7b4c12d00dd2d76257837d20ba2d7425984c107a60ebc01f9077175a015c1f98d2921be16642d890ee9de33bc40f282cd05a60b848104b5d895e07041be90b3211a2d748308f68a1f7073415b50f98b5a317287bc7cd0bda05cc0cc4b5d96ba0ebc01f9077175a015c1f985570abe366c78c85af206207943e68dff05c20b2a877ca53189e1e5c48e8c550c2628f2873c241142d2d761be8b5d211b158c8464b5da1ce41845ae50e787a62eb42d885569ed33da480990dd09c942ce257865696bb3da480984e50b8e3dd2257cb5d095e1d1c25983d3075e00fc5d680590cfa1a0c49e8f6f0df643d411449758a0a027c4ba49598c1608a433f44af8a922d7487390b30ca2015c02c8447007e42ec2af90eb1b36256400784af0d0208bc272829d186539ee091812d1cf6016a874c17b025a0b4c0d7806ea1cf2d7432d83f3038243a41d084e521de439c38f90f58b664362873c5b321cd43be5ae865b07e6070487484e521d6108c1d090ef21e71bf42578d80a1e3016c11780bd00e143be06380bf00b6356445850ed8eaa436c3a480e10c1600c2875c55721ba157a874c3af175a015c02c85570abe05fc4ac8f19001e12bc7b786810e8631bc16950e78ab6416438480a11cf735640374b5d86fa39ec5ae84b307a62f4487150e58e8a0b4c16682dd1261438e83d8a52a1c30b3c166803103ce385a86fc55d1c5204ca5aecb5d20862f426e3d0131b8e43760bf8f74a1ab196c16d8e9b03f20b2a5aece7b21aa0df45298599147a291452889510dd62d7286dc7550a09418e3cd87970dd6418a4aaca41149229544aa8a61177143661f983f10bcd43562a490d38aae3da45d650bd866e27c285dcdd1075611442ab509f866e27e283dc9f7066e4112831c33713e539ee0e08e7b0e8a16c475150438b020f4a818c00902653da62ab905900ee2d8a73dc1c10ea63a8c2e385c51cf63142778cc431cfb385c1694e7b8c1a06cc00581b10e021ec439682889933427c3bd8bb91931313e37086eb14850706778836f038212fc6c14b218b5e12022a4c4510aee0eba0e0cef1038218a45908548970f28645228a4b144e434c5284b2186de42f245ac3431cf907062a48ef1116a3da462781c0916b0dbc1b584bf0d0641a452f83050ac2061473d41c1838215ec45a4a8b970e28f45228a8b149522d62a48ef1097e410c0e090771ed20dbc1b4836b0ac60cc41be905d2062418c69488b50f4e29345908a54a0c712fc1a4800d20f61202820c613151e2cb448888ef0e2a29345dc8a42a063418c1a485c500193da6778836f06d615240e090bb1f2e433c0e090bb1f2e3bc41cb865b053e0df42a4836b0b0212fc821834700260044198903114a61584820830506023da2867c2250d0542ee85d857b038142ee2a48ef106d60da483b90bb097e0df48678561060a29dc83150cf8a923bc41b5836920ee42ec1b7837d030a418c8348a5f0df6003285dc349069600342e286ff09013bc60e085771de1312e5208a4f18962952859c6450ca20eaa821c185208542762e0904d154e1fea681c5c50e06340a826c5c120993bc60e0854908a20f4c30f86290afa42ec26089799e0a409a3d5d069044a1ea633f868308461c32391c1811c2d15260e084510f56187c31487a920d21c8c2a48dc10f5b12cc6c1472380261c8c4bc8185001915263d687a90f56187c83481c108a23bc42598549004a19f434186430e1a41e411190c89de307042bb81c11de21eb43d487ab0c3e41a4314802507e2190c84e857b219e42ca84ec5450cfa11fc3864ef189b23bc23d6c7a90f56187c31481c108a21eb4391909d1b821d2c5b347ad8a8a1eb433e509d8f521eac30f81c108a21c8c2be805b18a213042a48683044622c2391c4bf0022109439143e7804a3bc41f3904c8f53070484e87a91b0f174c2e78b328f531ea43d58d870732435486bc331215543562d6909ca19315f402d47a99b0e1ea484e4d87838215dc84e81c10f5618a430f845106fa37042d8857b0a8616642b185ad06621d2416182b705760c4405690c91b0e42fe50d849f1451361e6c38c0aa13b070485f8011097e4272869c49f0cdd43460ae815f057942fe0e08577217d432e5238a0b1452306c52650bf8f5618a430f81c108a200947788dc107e2192c32190bf0af6432c867c7cd0bde05dc7b38351050609fc05b90cd836a01c2865c57d0f9a17bc0bb90c5033142fe2bd84511b8215f485f80ad0ac60df43a98749093a130406482dd056e0c44864ca510ef6243c45184cd1431431616e82baa17f415415e4e7b88fe00323d5c7ab038239ec2a2890b030a15dc22883d31e52004c4bc800c9cf707042bb8e7a9d1328f42fa8e88a14306040be80ab00dd427e58589f08f5707042bb87aa9fe70a1c7f94e5b9cb61daa84ec36b0e4542366948e888f4f41743d3506f981e1c8a82fc69121122a3c4a847238e461582821c07702fa2d8c2b04e89947a))))) (q (q (q (ReplayFast.packedGroup 6 0x155c2ae85e90bce04bc0cc871f1642431407a905692fb3c944be893d21fa1bec8308d80a137190c1d4844d206b16c481a4bbd843e2494314861f03820fc4792837d1d5a19741d48057089a40ac188909b1779434e695807322052ef63e690d30bce37fc2cc85af135202b45de9103189e1e5c48e891b182e2c048658a4b19c62912881c67d21fa1c3284dc21f03820fc47928ead0752015c226805903820fc4792865d0c5240ac18889250c3e16c42ab855d0bd21d14097830303321edc34182e713523fec07e82a3040e075c5228a4b20872944671890f182e29ea756c62907463c141848129204d0fc62238bad1e0a18a418383091b8604c438482250442426a10fc21f0f5a0fc48218eac96bb2d7407250df896643ac27243f1843e437c2908b5f0f5a152425983f10c9a3f221f8c21f21be14845af87ad0a9212cc1f88fc99ba243aa733cdc71d9d0fc610f90df0a422d7c05f80c709661eb42a48f1707420fc47338dff0eae404c7e48fa9128201c472850df843e1eb401f83f3075e015c5d6907707a607043a79103059e2d7478c855d0abe16bc26090e0a16b228c265502da16a2872809c4b321d6404c5b180771ee91eb610f861f0f5a087c32386410c52187c73381c11b82009481690dea2071d841728dfea1bf113432390b9004a187c02b8d830c821c1c3238745097213041e78b212216437c8819108a2171d7c3b2906121c144263a290e10cf20b944985107898243aa33bc6770e91441616f82bb0e9206b447d5101852e30ea733c21f03820f9a257c2bd056e0bac06443e78e961f04733421f843e15ec10f84af07ce190c2bb80249a27344c5854f539e9213fa1f3c3e7043e294c52586e114a227dc2b18e6e9def27dc737cb0b1706316a1f3c21f06fa15dc2d883e70aee28645138a5113ee34d62b185599ea62c2a152cd3518b5087e1528559095e087c3c4878f046607043e4865d1cde1c1c31490b90752113487483cf16423a6c16d90eb0e8a130471481fb01b23ee22acc4af054a087c3c782330c3e1564322902d1cdf0e9c71945598f121e3c11987c90cb908ce1d18e32843f12bc73786450c8608cc10f81c122023bdc2d683a900ae42e43aa84b90ab2157478c850905a60eb403c81e8a2030a942578e6f043e190c6b550f5866e27a2879c5231e2d43c62ae81330982155a848cc431c2e0b2a5deca1d141a28ac2ea8bbd099511ee281847b07593bde8488ef6a1d312e42d68556a1b31a2c38a50d38f9a16b42ae85e70a2e43da737c4af0c3e3cd473750cd9ece17aa686cd0d149539be152821f1cde35ae6b58a52a0af130433c5053814a00c2737c2a5046612bc31481c107e60fc43e685e70be216bc82b81571bfe431407a82dd016e0b2c0198d1183ce310a686d05313ee0c5c5284233843e12bc314807716c608cc3218d0d1a2135ae4fb83372155344603b8b630752015c83685b30aba04b48134233843e01dc5b182a5095e08cc686c4b31b3530a64f989e9185227d25aec18316b92f8e4fd8a55214a39925aec17b0ab917566b58a1c846701dc5b180750c52187c2ea864b046601bc2608d9a8bab19743e690f4843f12bc30f8d111cde18a486984b31d5243cc33f8959043e2eac2ea84e521e234322eac5d70baa433210fcb5d17c6087c81850d3895e34441d390a31cdd4336807867ea14716cc5d58e7b02e61c8638f87210bd934462578e6f0c86187c85c83a91a2219f4341893d089a1bec11490618b6615740b985ec9d53108c7544e7d845239f2753c4231d4d39be8308e6f095e18a44d0865ca0c339bc15284af0c520fcc1f887cd0be2179c2d99056a05b42e41d48d110cfa1a0c87e8057001e440403b870c9f933ea42d990610ab53ea6211902c9cfb19fc71a90cd0e1939be83682a50f9a12bc3148e6f075219742598e9b09ba43ac0ad80c508460a9c6ff4e6f8c52187c0e083f307e243642f885b30b5e055c1978dff04a2431416e867f01ea38d41654c29983627b247fc83f05f519e63a282d31886434c01942a59da612bc314861f03820df473e80750b8e39bc7d490e9093a1d1425984c10f6e01bc36d819b11fe0fcc1f8864b074617a415286790312064c0ba8195036a016c0eb823504be0b3c18882d514a2252c4bf89b313c6286452589cd052e32d41af86a110ce21944518c171602132c31c806b015e30a217dc2fb05ee09ac10d48ff895e187c0e090b911fe1a0a33cc67904461574091805a9f53171c03a807716c6155c3a28fa89cdf171c03b81c11d461d14737855b088e2d8c37c8e7a9cfb12bc30f90a3095e18a430f81c10b6243a43a284c10f6e3fec7e4855d08f238d473e50e9895e187c62850d38e8a41660f382d29ff726148414b5d80aa049c038822e91ff43a42ae44af96ba410c47f84c1096641dc5d683af00ae00fc1f99103095d3fbe14b89dc895f2d7447f84b3175a410c26083af00ae04cc2ae8745095e07042d786571c530b6c87048ff96ba410c47f8d9b1ba20fcc1f885b31c52156a47fcb5d208623fc7f7878f0f1241642eb8b5f21d610747194fef91fe2d7482184af03820ebc5d6805700b2155c2af8657026616bc2d6800f1ede1d0c7784dc7813e00c247fcb5d208612bc0e090d30b5e2d8c2af8dc7075e23fc02b86571e320b6c7fd4dc79b8e175c3c44b5d96ba3fbc3a384b30982) (ReplayFast.packedGroup 6 0x2f3452f86db1ad7294477b8a52979b15846b581531e322f327cec54b1c553d56038870a9bdf33a42f0904c9a233c1425749798e9a3d1a01fc29908a2070401f805b0252057c184403f92f20e6401f49799f5e0a64228805507520044314897899331bfc3da872b09012f2e3a98ea28a9300d401885008a87190432683b086df246c4be421f843e07041f3836e88432dac1de842086df0a642bd854319320a642a285990ac60df42a4836f1bde43f44aa8d2912fa1e9c48d4543843e191c14c854308a215dc5e583a89933087c14c84510c8219342bb83b0970f09f4688421f853215ec10f45478e023d5210fc37d0532158c2d68faf043e3e745c3421f853211442be805b0ba2174c10f8def1f3a158c1be829b0e6a1b6c7e385470b62166452889550f2e246c5808c989f8f087c6f782990ba61744228857d00b60a6c39a82811f3a16c42d68faf0b32158c314839904be151c52889651212302a2a3c29908a215f402d8547038238aa7d7c57705313e7610f836f0532151487e8dee843f0a640e0821f08a2151c2554ead8a420e72754cc0513c938a63a791049bdf16bc2d9800c89df291c5058a29213e1bac2778b6a853300fc14c84bf17970dbc6c14299807e0dac25f82990aad0e767d785e8853300fc1b584bf00220a641ce855f1b362f2a4b2cae716ee418c5068a2b0baa2eea1cec5b1007e0a641b5836f19a60e741be90e287e325944fd439d8c5200441b584bf0abe366c77190eb05790a6601f836b097e157c0948299073a0fc41ca865516560a626d6c82f03bd0fc601f836b097e157c09483f105310e761ce83f0853316c414c4d1184ee097a14ccd11205200fc1b5836f19a6344438384bf0abe04a46cd81c107320e7432e85af00b6003414c821d2165344601f836b06de334c25f8d9b0abe3444094837d1b5a0c4448b839d1e0936b60e08a53060e08446d68d2906fa29445228a3d12a21a4437588c711be199a6d6c629073a16bc02d800d043a3f1a688c03f06d612fc2af8d9b06de334c6888129038236b41ca805b1e0a0c1c10e824d1bde00326d6c1c106fa196c2d7800d053a36b41838311122d37be238847f0e6936b610e828120ea016a688c1290c520e7402d85af001a087414d8f0504bd340e60b8b6899a712fc6cd8ea921fa00325f6c74b0f7e324a589c3bd0db62bc233dcf252129154e2a9867a95532c4c2a980f9061e0894115805b02b622c45548476977b440c2a983089627157c18186829553060c05541ff83c60b340ff81b4930b089c2d7800a92fb313c3cb4917948a29444c28a3c8ebb155c2ad84470252016a1f8c05b064e1e3a1f7cbff0dbe2c4a1e9c22103690bfe3458aa919c50a8e470866681f308b4187403f843e070401f80f908a2137c7cb82639e0a334c6e140f9807e03e42908b5f017e031c0e083e7096643cc10f8263124a0a8c6e890e916ba2c32151c3a10c9a3c1402d8f9d2129098e30f8629074e1d243ae8f0681f3070401f84b3043e03e41f984dd04c6142c8798dd11e4a2d7486a42638c520e9c6e140f9807e087c49281c10966139413180bf1e2e0a8c07c8dd10cb600f485d8d9b0b5e078403882db212107860e1800b044e078414e83070562081a07cc4b309ca02fc06383a101f10a8e13180bf018e12cc32a83a11e0a016c1838225044242542d890c084c702fc06383a701f33c1402d8307044222c201fc21f038200fc22883d3004a3c1418481311d5900fe13183f3007e18a410f81c107e23c9407c87650a5e326a07cc1c1043e0fc4792826307e600fc1d480570c52016430f83ef054622c47fd80f90b5e175c48b40f9a1d214cc2ab8745218a0b7407c82ce854743a42998925079e3c9432e902b05ce26a407f82a311623fec17f87071642002c0f08bbc85ff0c442d8855d0606291452581b503ae410a151cd2b21fa00cc151820684c7087c0e083f112fa0ebc01f90771b5a016417f864d0ca63c9449283e71ff64254695870716423944113826303ce0a224c2cbed12a1245e0058bbd130a09dc39a42ff92fa0ebc02c821f20ee00fc0e083f11e4a0df48748ffb122e194481a8d031a220bfc3a187470c1a155c0d885af21c20b4c16e8b5c9a2334a40db81d5011206ac18382af147a294c30b88c715ce34442ab85991afa1e5a688c74505990bfe10f81c107e225f41d7891720ee015c6d68ffb1e4a0bfc2ab85af221a22c217fcf250e8a409c6f790e91a22154417f90e49a233fec2ae85e706061c7c0da8b211a21340e69588b0922f087c0e083f11ff625f401f83f5075e016402b89251b5a41dc792837d0cae245c84a8d2b03861c1c5908d030e8638a27fdc12f0b661572681cbbd03c2394248bcf25124a16c42ab855d0bd21d1c3a2812f0f6e066468189170386420c842870a922f34a482e82e70db61d1c7fd82a3040e075c48b8a3c9a07340c87e8d8092fb087c0e083f10c3e18a44be86410c8e3704226910887b30ef41ec51099e4a0f9c8698d8321d20f3c1f3870716423c9488585b32211443e8418230a2170f9c3a290e9079e1c1c5908f250aba179c097876121c1426e6208ce2a0cb29545278d3193ce292485286dd1fd12ef6832800a92fb087c0e083f1177a3c9431486430752015c84d844d00b2187c874897d221616642d785b31a624436005822703ce06d2885d0e9079e)) (q (ReplayFast.packedGroup 6 0x119c4788c1717d1122e741848b03ce1ea242ec50907d6140a18dc68710b90b16529831b0d5e180c32181ff0c4a18cc0e981cb1ede1074212805b1956286450489f71162130409380bb0e9202ac0658f35058a289c15c83bd093e057c279855b16fa16646af4cab8966031c83d4c7b824e156a1f0c803113a0f8242ec85d123a0bd43cc821118f5059e0b68166891706bc741416782ce03c21f0c3df07c210ec245431b8636294a1f9c18f108d0c6e52881ff0c861914312894b12fe26cc5228a0913ee1bac2fe8f292156289c5b588d5152e2c04470891f0f2e383c2cc82f113ee26cc4bf894b0ef61de42b18687088a1a646928571143212cc57a84e90aae02fc1f942f186320c6c1788cab1a493ca652286eb13c626cc4a584b90eaa3bc43a482d505ba3e4c4e6808f18b60c5c19b891d1246305c3f4821f12da0d641dd83b7031a34fa778c4b90eaa2d9e3a486050c0e188473382ba8c4b189401f41ff8532189c0ff86b91c8604a478290d10ceb0c3433a8f250abe12fc186822d116126162ae8675061907fe4c282990c4e187434381ff0c962d9c02b844b08aa113c52289e314a6292c14b8f2907dd2d9e36a8f051b863c1c02a825305ba320418380c905862d9a0ffcf350cba3ef42258455089e3c9482490ab0aae3bc41988745097e07fc4585077989e1e62824c5991496294c5228bff123a305c8244fad982e306a778c7070aba155c0978745097e0c141e78b211de13ca62cc855d0f9a179c29690f6930b0a6431386af0d8a1b0c36881291e523c142a18cf3130a0c32794c7270e4a370c86881550bd93a9e7cb8baa9b5f055c2f6447788ee2a4a4aac9552109336e2e28f58955336bc50547a7880619b214cc2990af624922a2c3451f5910ce2bd878e853300fc14c84330c061e9c2a2437b897e0dea2a2caa91d4e15145ded069030a3eba3d3c6031a5608b43d3841d084619fc0e4805b0e1a04a483480f895532aa425f8b85898222c2554c37b170a22c22a2cea7220610942a78545083a2aa45de4b858262400454985610f5641a420e842300b63ca4004437b884a0dec33e847d22051e9e695822d036a108c33f82850e1910ce52982990a6a313c3d385f3170a16644be891d1236247c60b88e111e6252c4bf8a4b14a229147c9821f047a1a2c04786650cce1c4c22d843306ca10340d18d14970b313c66d47df970a1e623d3c299189e0bbc01f85350c6607443d3859912fa247448d891f182e238447989e314962944522821f1baa1a2c2fe83ef0cca199c389823708b610cc1b287de90df21bc42247a7807e18cc0e581d30532292c5288a450d161e9c3a284c10ab11e9e52890771162410483b88b10ac61e9c2a6877706f6243c1d98c17043d41ee7cb84e8a0ef04c43d38a92a0eb0f241bd4cdb949629445228f9320022a4c198856319b61e62831d02b0cc941265048a4b148a306c2d68a26a08712fc820c55b0aae04a420c805aa06b0ecc615502b8ac6100c2ab500182622a4c7158f189f8f0ebc8004a6994d201ca255cb0119c50a6614c86031cc62f34322803f09563ebc0978185030603e40f483090c660abc16544ab8532180c7318bcd007e3ebc31981d3039612aa794c1811e513ebe0048d80895712ac25f84c100dd12ae0978b890ac210741a284aa9eff3c645c44f2982ba02aa731c6fd1cc53c662bc90c89def0dc42844e47801a385c7234bcd88461bec33e429994a62f3414c85990c8628245228a270dd632663f18b6a988315dc2704bcd8b5a0a625c3c1d31b8522d63aa8fed11690fce7c9863303a6072c1f9870896b31bac62b4955883e01ca49ec41f001922d63a183af0a111e9e2b084491e0a150e45a830885330a64549803f0a8615667c987490c6612fc0e588b08a872a4c3a187450c66155c2ad812903a6072c02d83f3883222c21d8c3af0e910a6601f86450c8615e42be805b05320ec478281d3057a18cc30286071b8e156486b82d2876300fc32185790afa016c14c84b91e0a074c3a482bd0c0a181c6e3850906e22d6401a43af8c0a181c01842998e860a260e98632843f2fa452241c1897e00340978560807f0a642bd81c1127a0f9c1448faf0532114401f83b1127a194c1d784bf002600441f99077175a087c0e085610afa3c64099807502e607a42f7876105950a2e3a6904885133ebc14c8451007e24f42a183af097e41dc7948bad1bfa087c2b181c106fa15842be812f00b6433c3838481001a0874383905d1a5225543d38c4f11aa23bc31c81d705120a2c8208715147524f67d7803f053211441d784bf00220ec41f99077175a087c2b1837d0ac215f449e8b87026605cc2f787c31d112e1e0e0829908a23ebc01f83af097e087c6fe893d1bde15f402d8bad0ac23ca42b1837d025e433c5458c990f86003438087b4927b0a642288faf007e0ebc25f821f0afa2eb42b0801107620fcc83b8f290ac60df45c3813300ee05cc2f78bcd127a440a5e6d07b12a92e1e7d7829908a200fc1d7857d00b600440e08f05060e093c81347ad988241422accb8703d100fe14c821f007e1eb425f836b0ab2192400980110ac2054c78c813300ea07a45644559853215ec2ac4a5f9c66409a2acc03f0f5a0da41b58faf043e0a642b18a5f1efe0df45288a1913ee15645134a5f807e1eb41b584bf043e0a641cc83690ac6) (q (ReplayFast.packedGroup 6 0x321c299413f8ca2070c5e6819302460e742ad84b91f69047639f84a51cbe06740cf8eb50f2a1bdc17e82f50fe604fc08e4bcd8c162f347b2cf6500153f4600986091fd531ee2608c7a9f6b14cc06089a89ecb1bf44ac4f51896601642bb8af51636428c7ba8f789b5f0734260855b01423a6a6c0c609084a2312574c1291e3236bc4c248a7a0023d44004481b8c1210945e68e630381196e7b2805a83fb166410f803f03fa081624b910883fb196c0fe820484bf0c8414f825e8cb73c1412f805b1e3204a458d8a9317120c343a2822d09c700c401988a684bf08940e6825e892b38cc3c6421fa136125439281ff147a196c29a8a51043e38142cc902b1035087e10f89f714a207fc24a8687147a196c6788f390272278c2cc84e314a228644fb89b3129644747328d81121215bc5738a7d15d1087e52881ff147a196c29a821f092a1ad467886b302523c6433acf050ce9125684d81ff147a196c29a8a51092a087e702881b096614d47028599148a1bac7de88d5043e0ecc7da4e05948a1bac4d9894b15561e5c60c821e903728640ff89e30cb607fc51e8a51148a1a443758f4d13ee07fc51e8a510b3214d4177881b1c0a289a40dca3d148a1bac528911d0bea26cc4bf894b0b4a169c24f881b067229944208fd1043237540d388f911a93f4634886671f3e238c18f8c551fa1206e52286eb147a17d44d9897f208a35241c7891d1236305c42588e112da40546ea881b14c9381652286eb0972144c7de902f11aa373e1d9821e992f320445886091fe12c1e0989001160e0c3c2e1822b001132063058c96977b0ce4759449583fe00fc32d8c41092929de37a83c30c6d12560ff8a3d092a196a40fceb50a93075c16644959432197c52885f513c626cc4bf894b0a6a447424a8a7713ee3ce44b48d130d4a247448d8571182e01343f888950a92289c40f841108c61bd431b45498b5a152240fc5f5093e216c15582a90fae0e1c1e0881e94ef12648088f05222e29dc2d985af1f5e2ef4115860b0c12320445844959b9e12548084dcf94a228642cc911d0cbe26cc4bf894b14ee27dc19b83171b0215c42b78a7d15d2247448d8c172226373c2a48e0495d30cdc2cc89b312fe2ba43cc86f714ca169c2a48a26a23b363453087629b9f2cb44298d8d0fea29f44228a6502d60be479f82f69b0327dc18b85990cbe17d44d9897f129614d43bd8e6f121e242423586f718aa42942a48a270b4e127c53287eb10da0aac15484110fa635b41c3881e94ef3c1488b8a7715262c6c6e788b10846182c1168e63061a04bc6c04a779e32089453b8c81061a22c42a68d2a9f8b3e5c7e25073844641ca83ac609084a41d288dccab00b53e9e1558d6c9df70204041835c9cf72eac58d837b1cf239ec7d344e38966147c2bb8af51df60e747d48b1b0e4a1c7c0a68173007e3ed40cc895909c602e401a511588ba18da811d11519da408a88cce330f1d37662b88dd8a22f3c1488ac309060e04a488550118d6600fc8844fd1a14a29f23b1c6a70ec5152624c85130eaa2cbc07190110a921ad43928fd08a9312e43aa902f0a060f2c1e480e112b21522889c1db0dee3ad2888c4450c25442e112805aa2131acc20e90f78af2115a871c02d005618ea86bc3390f31435620e8456988312cc28f8c40983b0df460e803e92af093c4ab4eb380d63aca855c5711cd21dea852c38f0d4a184a84dc57b0f921b1a69cc4651ce52aae3cb891b11c22c0448e8c551e8231c44a88bdb15561104122814908c634e4739506b965a2c04046481b90da210440d504982e605340cc481b9036000c20686650cda1a54713502b8aee3bea7e8cf190bcd3ef64708b01177240ac5554fb589662bd424c851f0aee3bec1ce872502e6053401f819907f203f427144ab92363ed42554f3581c20f2401a4d4d92da290a652c0591fa119a67de906d134110ce5268f4d13e907fe0ff8a5286f702fc73c42998d6e10cc31941ff8c4a07fc1bd86b70c0618cc14c84338d6e10cc12c86b70c06072c719841d1edd0dee522829913ee0dec627833718b6247448f8923182e23cc3f4896d03ae19a432581d121563a6c25c87551e6a2a6c565c8a70c0a371a334ca4b03fe189432e89e3052e1c5438c8687090610cc1888e3306ae0d6c2c2845705aa0b5c0c484191cce27340e582b50a5a040c06a88b085330dec0ff82990d0e1adc30e8b030d96189c62781290b0e0ca458a8e25061a0cc483582111596002c2d7855d080629146a486c10cd12b2e03b85b3183d1b06472891e86f707fc360857b17a107fe0ff8a52858b292485286dd1fd107fe3128acb03fe0b6c85941ff83fe27dc52882c51496278c6a689230fd20dec16a831719490dee6a689230fd20b140ff89f713c62b2c3018a4b0c4a357c1bd8e6703a6072c7b788b1083a130402d80bb024e0ae4055831101aa273414b833705ae0d5a6a6c2c503fe27dc6a68a4a95970b1452586e114a2291486a864b141241240e882db056e0c4484d8c1b1596289a86ac2c514a207fc4fb89e31496291434586e11fd10bc658088e105e2338a7f4c3171fd143262938a58a167074430182670c65421606a8030a0f7267c4b585a89ccf18cc15d87430c0a181c7334f29949a1b8484f8798959712e479a8acb1169357e31386b91bb534962ff863694b312cc52c47a998c6) (ReplayFast.packedGroup 6 0x289a7e8c28f0dca30ea7e6c6cd039218ca7e2cf750ac13ef60e88e9a9eab1ef42bd8e7120163ef43a284c117e61ecc7718f551da13ef62bd87bd180d3d5623c855c94e7130425f90791ea9138e3a28fb509c60b6c3a381c303c629ca7dcc32b190d3e0e2ad87531f0632c47718133195a1e3a7dac753069a1eda7c1c753069e1eda20fc0770022107c09985609cf309640a8805a9ce315ec3de8e71180d1e9638487a509721d1416d8e790ce9037e42e8f8301be385a7c1d07500622172220c44122213e065428785190d3dc616e80e4885341b42144f51838a06d2338c577198d048e72186710afa048a77ccf190ab50fae3818423118a3c641f54ef78bc22cba685c7031a15048e091855c9dc311f47c04c2f814a30bc2b084490ab53b1e20189609d730f2c8264cc58c063312759c1cb00dd25862fe8960918b108c4624ea7a0c61dda751c14d21e139ee21188fc9cf3424406c81fa9cbf2a04128832e9c0b05dc0c081069b9f1a6c7324daf8eee1dec18b8f1c87d7123c03b8481059243c41f5814d0bd133fe25c8751079633fa6c2c7511ec5356602b845521e12f2e08e85b1179604726a5c34f1f5d346e1a5900100dd33f60b98f7499a705441974cc7975639e40be8f74998b19fc62f863297971f0c5e58cab8ea60d3c1a68cdb1f5d325e3a88cc698f70d347d74c33840a265a5e1cbc314052f363a98fcc9787284c6db8a20971327b44f4904b17752e165078bf513f92d3e1a79031001a2f0a5a5c75319b62d2a450c5b1097233a43a888a10b82427466d87010a26391a5a5c7530f5e3a8c380834f1d8d17062e0818102fa15843a8885d1ded2c1e1a48c8100e12ba63a98ee0955712cc2ad8f7509d126166db8a1a920b18242128cd2917b015465548a18b821fea06bc0d70061099654b88f30dca3ad41328714823b047452941ff8b0212cc3c68789064a38cc229844b21d639e208ec1ff023a28f2435c86b1a91206e536858715061e323aec5851f4a1e2a390c13100e5196e2c2878888cf096412b820684ff29b43c742019d72247208ec1ff023a195c525875d04fe0b6c233813f148a1a2437085f50caa080419289f718b6247448d8c5511c2307430a8665188206dc20182bb220e326a100c1ff023a195c4d0811d03fe119c3c78cad0f1a292c52286890caa195c0e681c30402228402d85d70896155c7c18b8484ff047452586e10bea119c0ff86550cae15ec390805704fe44644fb868718b6247462a8615036e196a3aec1ff023a195432b803905ce292c37085f508ce1d745228689103622f419289f718b6247448f8c55182e23cc66248bd9496291434480390f1e32b429689a1114317d40db81cd0c2a016c463849308a62b0c6e783f8903715ec233475d8eba1c8232dc32d134109fe2bd805722320cb402a81292046196c4c2827f045a16bc2d98f708e4315ec536803f0e421e3a3aec52d05ce03040cb8cfc8e4315ec3fb8e330f06124c86a4709920a1fda15fc2bf1f2d119e08e81ff20510f5e2598467018a43241eb8f968aeb013445e85748ceb12fc2608fb88a6f182c0da415582aa055c15c446b944a090451444678a4e3c5a1ebc2bf007d0c163f682fd9a96401c53c411d823a294a137c27f0611087e20182110cd907f600780c8823b426c08e413f950a16147198c86823b07fc29a811d027e28f47028a5082df24bc4cb8a050dd61e5c55590a6827f087c3288a09023a07fc51e85f5027e05bc1378a2703fa27dc4b4891d18aa305c60e8b690db615dc25984e11cf2031c678805b1cf60a7c619426f8aee43a46e8857709660f5a102c08500fe36144cf41fd843e04fc12f816f1f2e445c32d805b060a32ac33a803e827f04740ff821f147a294450c81fd13ee346c50c85f513ee1944504838d165a2c04309868712d224745be8db7144e16b440d813e83fb29443288a0903fa22ac48d87970f361b6c19891170d66325c6db8b07144d07f612f8651141217d453a838d165a2c0455f90a50c26091c34381fd123a2df46db8a270b5a1c820fec9b312fe252c0f0c7970f361bdc759416f8d6600fc102411d83fe087c3288535147a282408e8a4502de28643758a510d2207847a689f683c312cc3758a51141216647de88d512362dac3cc8a27066240047da8f971d4e41043ae85571cf204bc4588d8b0e1200f420a81e082df29143758a3d14a21a444d9897f071a3d145a789511e56119c0b788c70b522b0c137896c823b04742598599043e19440ff81fd1f2e2c6c2ab90bb083a446a0fec21f0b3204740fe81ff0d6a3d420fec25f1f89047610f86510b320bf410f81fd0b32047409fcfd1007e3c6409f411d83fa294411a89f7043e194450481ff147a28641c685f5136625fc4a5859903d614d440d890f121231544518c1710b23be455f811d098e212c2b882a90715047672f84a3033a067c75a879508d614dc0b5811c903708d44fb8651141228641c689b3129607ac4508b1b1b5e399403588b10d4a1fd40cd8d5910521b6c0de8b4b18b50bf639287270d6a0bf46784721903600fc1028f1900b62e2454981290e8e22c407c822d179a05dc390867e83fb087c2cc825f03fa1c943938ae919e1097e35a825e827f081402d813f18f622c27f5c32121f53ef625985990dd63ef27dac321190f07344d042fd9e32179c2f68197029a)))) (q (q (ReplayFast.packedGroup 6 0x1d2430490951fda03841b883ad1592158403b81f91eea3a6a1aac25106aa1f3e25c8c7b01bd09461f880df0a6a09444a789b7149a28fc50d8a290f9e1d2c3e087af0db604745538a0a8f9f28fc1f88a4d136e253c06f853514aa1b8408e8a0b0ca627943e7905d148e427c029411d893e0e345fa8f2b11aa1a7c34e811c8f9f0fc45268a550dc2037c4f28f29123e31ec4798747180a1a1c5ee425187e20944367905d007e26348128bc114821f3c7a64aa78a562cca4c6c0df0e960f9c3e087af20163b44553847308f226341748abb0cea1d248378556931b19644c6852b1f652f0612883f101be2f043298cc70482439c503838d1e79331e50e8a0d071a421a5e0c25106ab037c1f8835520cd094606f825114262f04510849f07e228ec06f8a41198e194c50183bd174e0ee42d386e113e2269c4b9893f217a0c5c7a68c5b1cde2ca435186a1123a246c2b88c1710a61fb431e8e7505e9331e1f88a3b14821b844f880df13ba3fa43438bdd0e8e31ea128c0df04a22f063a583e70f822d0e3d787050e0610ca538c9ed1e6627a2219c34f1c6a385c564425181be29c432983f1204a094418dc69b048228745e08a0c84a30fc481280df14e20ba432985f5144a293c50b904f140e40dc1c68b49062e0cdc2a48b430a5e331c483831b05522ca436d84330d0e0942663c2e901aa02dc56481f905750946836867f1cf609447ed4b438e9e0ba401e867512821d243048cc721423bf4056856317f62d0c6d74cc785d219d41a881e51592119c8108ef88a931d3c58680cb0a9129c61f880df0cb214ac53887c11665312e7f489d694e3037c1f8865907aa40943eac5f518f61d1c24e84c1097e42540cd8bdd0d0e10cc12089e712a6261c50e8fe91cca1b8c487891118aa212c4798c4b214a0aac454838714e21222219c5f5144a293c4a3897b135e285c2198f391cca1bdc37a85a7121e299462a884b0faa184a5eec74f09162b24683818120d20d4256fc0cb15bd2f0683e8bc0922f06dc5ee435585be090440f8a4286370d54425831a87e3037c48b83f098f71d3c4a84c638a5e348a1f8c3f101be190432688c30f96193c5e5c74f16660b7c4a8852f098212fc5e589b09877231c55f4b49871a0ae415b80ad036e2d225e5cef3169f06a4019495185be250488287491d9e18246e343f187e21f2c06f481f8e9e41ac46a891b12da35240eb83311a0d1c9e6a089b087e3037c1f884b30aee14842f384e10e4e00fa32dc38d20bd0fc606f86410cb6193c3268535118634a45a583f114522954523894f136e282c51f849f077a367c1c68af10c6e1a4c34a88d5023b2bb408e8c0287e30fc45028a0d13d2207c50143f1969634a41f88a4114421f3c82390bd093e0ef446a88a19652216a1f8cb4b0e9e34a41c683f105be2ccc29789b1215e06dc760888287e31a441f88a2b13da22847a643f1871a25444638ac3077a2fa41f84b4b943627ac50a8a13143a1e045a5481f903e2d2e3488f4c922f12cc2bb8af50a423ab467e84e48a93152471e411d823a132a461c74d0a2a22fe25c8b2f09fe0dc42d548a19a5a28aa40fca050dd628323e7cd2714811e0650a86eb14391c7603b80570af21054878465b81be1efc3a58d1f19b61ebc380871d007e196c2598cc70afe160c5a7465b81be1efc3a587af0e021b6c66d88a11a3e19043268b4b069e416c7fe8fe5001221cc438888f116e0ef43488f4489c712cc2c08c0687d71d4440f42998d96196a08ec1470ae9037e08e8bcb01be0a6452589f7148a0fac271864b14121e043a88a4b148a294434586dd0bfa1f3c40fc7af19d23b8476847cf89721d444fb8e651222239433284030f4b43a42d58ef68f03294434586dd0bfa289c5b583bd11aa2c0447086650cce100c3c084b30f4715dc2ab478194a2286424f8ce305e635d22d5c5571efa15822acc3170f023012271cbcb053234341f5c29917963d5408e429981be1894301829901be18945e58a5109c61d1426085ab07d61b6c4f189f714963fa4343855887d70fac2d5c0df0c4a138c30184bf098222c40e286331c8604e4343864b141212e451384b3143212744fb8bcb023a1e4c29a83bd14a2292c4d9897f1296422473288f3121e228c5be8069177613cc0b68c630b5622fc4618a7d10061b9403e44e3823a04fc06f43eb81be180c5e5811d07d6197209fc60318a1037e5e5865703d627dc525811d0a6a037c7aa87ce81bf037c5e58657023a1c0c382813f0f4a04fc06f811d0e0a1c0c7d78bcb0cae1c243d189411f022c6c7b4855a827f037c51e8bcb0cae27dc5258a510d363994487811d0e0a1c0c7d7834f0ea628f460b86db05b6207a06fcbcb01be195c08e813f097e1304271413f823a2f2c4fb85351496195c0f580df0f9e3e0c29a8bcb149627dc32b81eb01be04fc3e7ca3d148a1a2436e85f514a2399418b8c3b121e244448b82ff052a315447988e5042e2c7438989610876116c7398895105606f206fc0df1ce2047206fcbcb0caa047406f874707d70fac33840df823a037c53586718ea6400c63d87b681bf28f45e58a4b14a21a6c2b187771d12243c08e8c5114a228f45258c55163a0df44fb85f50cae07ac32a897f129604743a1860b0c121edc4588671011e3c6450c8235070e037c6a982a90f9d037e458811d19fe3fd406f4d539aa6) (ReplayFast.packedGroup 6 0xd347ef4e7596ca31ea14cc8ab15da2c0414c885a9ce707a40e88f2c9ce3075c70e4e67a17a2884501879b1cbb2b4c6db4e5385c61dc260fc64f183d2e663e5864d09322e62728c27b0e71341614e8d0497fb1d3c5fe4cb18abe32c477148b78012003400588b69c8f1b7450a4bfd8ca62ff26fac7bf1e2534163278730995714b424c8d0497b31d4c65587b2917b1d3c45e4a5f8f8e37d2364c4b914bd187e0078bd887e3187c1f846c789423f2a128c71104a1186e3e486c9193e1b1a1c8c61b0721387e0428e1e914f04c44534e398ea63e326fac5211be92dfe1e18b7e9b9b12c48474dc58962424a6d1c00d1ca1367e6e2901a9b1f01647c841dd8c020772091c5b3024510ce143843294d341e4534426380b2098a6b8c1851df9356e25f90569ab317f480a4d3b868e3dea583c705160d22d63a388b49a73142c87c4d2d8ea6400a670c75119c1349e2588f629a1b16dc7ff4d078eaa3db24c0c60b130133fe3038fcc99fb16c47384435886a34e266dc7551fd9334e3a78fbe822301e40884cc9886a39ca498c4df1e1913f627e893086d70dac773402f84ba00ba663ca7d0fda29940ee8a788c730204041835e83bb1b940ee8638998b0ce473f4b958c061adc3168b950c5d330e3a384bf1561302e3c18cf51c652a1622586d294db1d3c28c85031e6a13fa2c3c587150a1d3453685150972140c07083b08533302c14c4ca583a22682635c1cb1ca52a160588a8498bf14bc60f4a858e9e0b7c3f08c4b14be1db45428ebe98971d3c2978e5c983f0bb43b84bab83962ac25cad0b921fa317c3414b5d94aa293420f8d3b168129b6536874d0a2a02c45aa4a6d81621d3c5ae82df0eda17842978a6c96bb02c43f0c74f0fc12d0e3a78b54952b05d40cc4a8581920ae415d906d1cf129ce12c805a94db297c2ad80c905760ae488281cd19a5297e26084bf1de62d3c64d493784f61c3a064c0a1029e0322405c2ed0ed90a6639f8a950571037e2fa89368163037c05882990966202c2c0875f09ca2eac270814f007e29b48094937871a19d22c2c2df13610a6606f80b10b0a1f1c2bd8bf305321e2435b8b0302a2055c60f855d08da17b23a0cd71053238ca384c5311a4519d63a084c68b0f1f1c2bd8bf30f1238cc225844f20c235622c2c0df126e0ba405885850f8e15ec6318675180d161606f874f0ca602c425c88bf19861d7c3848c07181e16142c38a85039a297a4c6c25b056d24de06f80b10f8a1964461c7c7154d014e34480528f8b1f143648a850d8d22f632482df07e21d22459ccc91895228646a8b2d0f9f3074206461d9b9a28aa2d5c46b0482439c50390371e8915265128a171476264450344ab998e2902214c94f136e293451f8a0b1452047420fca4d0dc229521bdca3b0dc22902128cc4f0dba2922058c0b10966037c3a782df04a2189432488bd07e232947cb805b1dfe0dec2708529065e0adc0e58ecf006210645ae43f18c421874733425181be0b7c3a780b109660fc412884290e9212ac3678c0f007e22f420f860d036206b45648d0705760d3c06280e4883f1d3c3a4841f06f23ff42d58b0c89571d3c259894118f624e432990bb09561d7c27380bf1b8e00cc56444ab8e9e2d0c68f425184a2129636784a3807e10362598577067f1484270425185be1d3c259894118f624e432990bb212a0dec05f8b951f2d02c605880df0e96094432483f105be0cfc3e08abb0f5e26c45c98a7318d50cfe31286031abe314473384c1097e072c84b40b181be094432480b105be3bc219ece390c6d02c63e780df04a2191c1f880b1149a286c5148a0b14aa291c865849f077a236c42684f3058b032c42e40b18f9e037c12886490c8e18941f885350162293c4fd82c513cd0bc60658ece81631d3c62788a1016224bc4b1899713fa27a44ff8a05093e17f434584ab0f32383c19882f11a0e23546ad40b19142313c16f874f016215244f6893712d6283c4ec8a230bfa0cf448e891b123e12ac60b88e111e612942518be91baa25846d187d707762244206433d8f2e1e6419e87a9067e41ea2a4c2df077a3d344f9904b0bfa35d42a48331165102c662786870d461a2c3508e6713e6250c4bb89ab13be285451181cb216e0ef41dc8ecf019613cc45788b316fa2a5c48e8dd516d21e6439e85ff0162363a450cc4f05be2894521904f140e40dc5b585fd0a92235419888a090bb2b2458681d70662431c53d47cf81be09441f883548e4f0bac29780c1032e406a2e0c6e11e99122e301863303a6072c7b7842321621c3466243558c061924312874f05be1d246af84c1097e18cc24581cb218509461f880df04a21d3425c842906aa29545268a3f14361b842e0865314161c9c82e8f4507663d1a393c429131917061aa8a3f0bea0fc452682510852295437084b901be1d3432c87cf0a32417427f83b3167e23545968615036e1d3416f872686ab094421483f1204a0d5451d8a410dc2037c2e08653118517061f8842914821f3c82e8f4c885312e406f874d07e210a432988bf0ebe347c1f587fb0b823c241438e46885312e406f874d07e2196428c885d18c216ac1e583c91d861d243b08bdd0c1610a48384bdd9b8e23ea1aac3f101be40941aa865317ba417418d8a43149e1bac7a64bdd86aa26341284bc1871a28324c6c0df0e9a12e44a0865307e2)) (q (ReplayFast.packedGroup 6 0x7842148a9d1b060de419883430f320b7c48d8b0120fe1ddc18885631232155c49e860c86f3360c23680fb184a1d74255853503c210a41bc9095036606c418782d31e6a2e321bccc4f20ba0de42ab85630eee243c60b85ab208d11b629a875d01f60784214805108da1d1c2609095045a15341988ee70846434c34286870db61b543cc891b05be2c04364877918961eae188903d0cb11b565158a0d1e6629022a6c4c1212a387416f81e30d921964625446d80a2250484a8131200215842118ee681f71534236833101f63c642bc86d50e8e12fc260854b10e608840e4830d005e370236ac0fb0af2153454d82df1a0a399a236c0fb1e3240047ce87aa81f715347a380fb15260cc443984bf079e1d1c383854508da04a42aa83011642123402d81c9204d11b6549875d0aba42e423684150daa01540e48d108dab016c36a862d0c6639540d58157061921ce25f849d111e21cc00a88b9112609446d940fb9e8e15343838a9d097e0f3c54980fb0252155466186791642123402d83a904420724183825d1e0119e687086791e6b0b946264cc3897e41e479a40fb95261574715830f221e089c0d581af001621c46618b8d08da039407d8e549e8f2a4c2a68f459536360c3d5860506623cf64478873117242a444947ab9536360c3028fc68a9b180c79e857d1e32390c86782250f5615341874f3d8c062a4c58d8b651e7a04a42aa8e4321a53cf65b28b1b1526180c54e855d08463a0679e85451d013cf607c8f35806219e2794c1d305793c561768d0e953b04bc1a2830f1c56400478c904300de06bc70e475d8f8e15ec5f9875d06523e942278a9d0bda179c7fd852f03313c3e1a387b2981f23ec3a48c0f1fb13c3630287489e13015c02a86d893570a143424943928625dc4d588469dc324fc4b989a7108d3a2622a86d49c5300d40188508853b1d3406d82e51dc23622106c29d03ca0832137c26f0619350639c872f04f60a8230fc4b90e9a1d246a082df0c3e26c40d680330c0a38a44ab80c91d1136d61758db49dfb2b2459b8b0c9df30b8c65f476f85c61dba2c2c1b70b093bde1a18f149de7431c5f44ef18d123012773c343068a368a771c4b909fe0dc42ab4b9781b62e5a6a0c74d1a82036c1728d890b7e1514767481b90361d72770cb3705a100ce018803305a13b662fa8b489da30cc43cf4ec183a240ea75fd06b12353ab61a387e49d533aa45264e89856a0c32740c74f1b4a014476c4cb38d8632ca73ec05503a62aca733cf051e0e0ae40e980c90a8536fe79288929b670ef45948d189a4b1d3c16f8cd51b06369476784bf0061346e345829707dd34161758cb099ab19241748f8a99633c1478382b903a6030402d4c438c6600fc31748cd9886385c4664c679c5608c261dc2e31a1d2e363a782cc96970f046924b078c8236a24b2c5c712bf0d2c3d94935851e1c52495c02d005200ac71e475d8eba1e220e0c34b038122de45b81311d01070609780f900ea171c0e08d1a901714c4329880a838310940e048b78e0a08ac5838609084a1a12438c74f059e3c3c16947c58f361e5c198879d8db63202028c60900a11d063268cd489170b94298874f1b7d0c6e2358a2083c343fc50e416f8b0e16c42cc816f13da27ac4fd81e1063627d43708797123a2df46db89e906ab1d3c16f85fe8637153c0f0c5870b6227ac2d78599063627c42fa89fb132624ac4f6895f13f240941aa89e91b6e30344558b7d0ade29d4580891d0ec607821aac64d0f8905be0b783550f8e1d021aac5870b6216bc2cc879d091617f42a78969123a246c5be8b010e9e0b7c2ff8871116e36dc1aa8a2290e31d3c16f85ff0e76283c50b8ba713f9122e3ce85870b6216bc2cc854f12d2247448d8b7d182e2c043a782df0bfe21c445b8db71452289418b8e6519c61a1c2458a22916f281c50583171cca338c3438a050917122c30190b9220521c65078a17171a27f23eac6491c451f163e5852b09321dc47818e2e8f3b161c2d885990a9e1d3c16f85ff205a0d561aa8b6518961b222ffc52b11d5153e3e584ef8c821f820b7c16f06371f1c2bd878d1c662a743fb85870b661d3c16f8c630d9232c20b7c5870b6216bc2d9859902de28ac5148a211fca3ce423586870d221f2c51186fd1a0905be2c385b10f3a16bc2d9859902de17cc39e85f50bfa17fc3008d29147e29044d3893f12e60c5c6898f39066e25a42b1856f0ae21a1c48d89051602214c6c882f50fe2013410887d711d21a0c04786a90a9e21c43888c7b038639f20b7c79d093e161c2d885af0b6616640b7874f063625a448e891f16fa212c4798db705560aa4277894f130628fc5058a4d083e2d7429583c307822c7c3e989e511320a5c602865b8e321a7424444ef92d2246c580891d16fa0b7c3a78da3062e41fc49a82831b662b2218dc74f0b0e16c452a8a41149e0c5c18d83d50a562c7c3ea906482df1e742c385b10b3214d43e5874f05be1f846318f130c9a2f2c4d881b70cb6399c2778965187605ba32dca551482283432d8a488f3b161c2d88599141e28745098337116e1f142bd87c70f12285c34386e118ce1e741de89d717fa27f245bc5870b6616bc45b85b1143a166450d8b4b21fe3ce43e586fd0d0e34166828bca9cff192c7c54e379c6e1d2249acfdf059e365c5ee9083126936a63018da89cf3) (q (ReplayFast.packedGroup 6 0x3ae445f4bf38d4239da214ce1f11510c062d884290f6615ec67e847905920c045f94c5f8b620d1c5e6847908fa37bc8744c41839618ba61bc1b713790d262d88349180f1d4c1a687b294df33a414387fa88531d142d8857b180d0d2603a85b10f861ef453784b9148a2944525868b069227dc732891111ca0d347da82851a0e25842018f20869329bc3de8a510f86292c522868b069210a464b890f12221b6c2fe8c1711ca199420190e9206a37ba537c5b11f6a0a141a6875300ea01e45374c2f8e86310a214c5b118a6338c2b183110851171e3a985c718d930a638084e2916722cc50d400da1a212ba004c00900192a7621187430e8a23143428a9d001e08ba600cc010591309605b8fbc981f314431881cb20f12f2e0e88634849f093c1184b63852a1a3c38a4b219b722c3c38a87131cd6184203dc0d900f52bd601680291d5625aa149c68f05261c5256cca09071a28f2560cab3039e016a537ca6f05a613046174a6f859a3dc41694a698e0a3ed2458c02901a51ca673289ea89c71d4c64643e794de1222096ca0f142e306c4fe400b825a002c2d887c32055053639482750cfd04ce0f182d280e308c4243406f8ea60d3482c400b8b6204b457a851f001602845af400b829a16c457a812d1bbe138c259857714d62c6c03883e7001601bc2598ac10299002e00588b080e301d4382813300e2182c5344aab805e3e3a551cb3f147d2a7603b84231e4104ce03a88b7026529a602b805511fa1b64212908c84db192c136414d825a12cc2bb85b10a3e2bd46ef84e30aae1b3c5348b63007e01dc24784750bd20ffc0a6819901fa2d7a534cc4102592966805817d0f6d25960e58f00885310a474548cd8e861eca1fdd1191c663e3a1bcc657038300ec1fd413f83823eba096c12d096604fc1bc412d89660de42bb85b116362bd4466812d158201ba466c5b1096615dc466896506f123361bc8577096629ac4664965963642ec555493d83a632a248cc73f05ed233645b8753119923ae13a87329173375c74f8f5c86f316c425985770aae0dc41bc87511a710de625985b10aee155c20184e307ce28245228a51144e0de452587c317b10de62fe86dd0d160de460d41c98c0e0724317430386062a8c3c744e38f7a138a453ca45147a1a4452843e78f820f9a449cc4d05a521ce60b8c288cef0cc466845c58172139a15fc52909663c5c06282eb057e14a41758a59007e1db21f3c5c50e962ba41f38965068e3a9446643e7896617141f3874b15d20d3c2d887af0e06002433b8f208c4737443408dd10c461a123d1c2e91fd5171643985c50e9612cc3d784790f45223e311803e90e712cc2bb840d0b62422a438c64715b1206e7ec88fa8f5701d436a475d986e1e5a36acc67061d0e561ca8a168d93293c60289e68d83089435a867e8cf70f942f4467984420c32310cd3d13cd187e13788a68b0f1b7c34485f70aab19943608798878f0e344ff400d801a002c71443958dbe2852128c2eb157500d601a85b10b0e0d1c1f3416f8f96193c62f4035811a16b42c3874d097214544bc874906ea00d458f861e806b16b42c384b912f214543a68ee306e215e42be8f190ac23c1409884af038e00d2046c08d02dd03d611d89ce811b023429580f50f96193469740f58c42023429588c30e9e0b7c33d88eb072a0cc41a18ee70b5e123c2aa870720ba0f1c2d580f5149e29044f38a4904a2301483588ee81eb0b7c83b891b160241fc3bb83110ac60adc15c84770bd22d3c5a380f5159116ae52a8a3f149a27940298a468aab16bc16f874f18f60144211874709821b2483c90d3045a16ac15b830d057206a42a58ac901ea17a21cac74f011a14ac16f876d11d6230c16682cf0aaa3c1419085790926022479682bb01aa03d472a85af1b46438433c839508321b3c87b43c7891e0f1c49e8b208cf301d403c874f0456014418781310cf22504038467b8b662a72310c08d0a9b14ac255407394d20e6403944ab8e9e2c7a1e9cee5041d023604687cb07a612ac2a645ab9e0a0c04017844b0ab915561848307025204c44ab84ae8aa33134187454d8e9e318c5e582df0d9226c46c181ad181d12ae046846d8f963c4a214ca93044e0874821807087a7153c046c08d02dd03ee34583ee811b02346c380fa875f180c1128e430d0502361d780fb0b3214d41e9902d0956078418d842912fa247448d82df18aa2df460b8b0108da023482344ab8f8e0c943c643d38e9e0ebc07d85af00a212ac77383d30aa6182c33d44ab8f8e206a1d7c74f075d11b650a8db714090ebe1d780fb0b6616bc23684ab0a9a3d1479287e1217222f22a6c4bf098213f46ad83310a8a3cf2255c0fb09560ebc2eb82df172626c43b686211a4912ae1718ef90bae343a1d7c0fb0a5e3c5400f852f0b6616bc69182e50bba041c06a83af1c2e360c1a18d97210511b630183d381f616cc2d78d831b4a01442a88e8086f34064332423b939609044e340fb8e9e14d43ae80fb03c210a454e846d0e0e41742558c4f06f212fc260909504760cc43cc82df12361b245808c4b0f5641fa11dc4c1047615542a583d284770c3c11381af10e208ec5c643d3897e0f3c2608747189e157409486791642120c246805b04420c1c188825920fe0f4c487891103ae305c47987131a990de6236875d01f612ac627905d0a6a) (ReplayFast.packedGroup 6 0x6040f48e1c8ecb14743b2850f17261d344d88ecf0c5213ec45e4e4789423a342638069016602bc74b4af7897e2bda714c22d0619387e3e187451eb509b625b84b51db61d1c1d2826c9c2f3ddc7ee4e138c5e18b40e983a700b537c6063858d09c937be4e889c51782270a5f0ce8d0ace2f826dfce05166d263626084bf1db51b4e4c686d29b6728642b38a329b5717b42f584990a6536966fc85089b0f167451a4d818a1613fa21ec43d1151356e528875d14a52f5e16e8d88977f2efc57c85b70b1a038c5eb4d4d818e016a6a5c51f1af134e63e185b70f6934de6f88dfe8f230ac43c84d2589423c8a68aceb115a63aea5accca30b763bb2438c59d0dad16c62ce8b588567191c47a83a50b6221c478184010bc636ac27587470565344628a80229a170d3c6514d078f1a16446774cfd9c8e285a674c45309c100363e3800c99a31b845e042538e9a12ec28140a185be0ae2006c3250f1a0284006858100690286192878b0f1a1154661800f04a633bc02d8e250142363a129c05502ba3b5a006c3250f161e3422a8cc31dbe094c650805b001a05740d58ed699870c943c5878d15b62c0c366815321a2072c2a14a6f8b6e29ba65cc03707c10c063de8ed306021e2a4aac955064d328e6448fae9507166462b495595062552644ce171df92f0675d859d1a6d2ae63208bc0809f162c02748f58b6223d2496c493125924162c584e490f3147c2c58d7889fb060c07284fd157120261888e908d5300ec20045ef9c5e01dc65181598bce17bc0ac81988cc711f41ff4249815a03142648a1c828b1d3c61d40b588121bb43324095920a36fa045c9a3001226ea001cb0115da12847488777098e09240a284430fba0134404887911d2198c05a8003012a022a331caed0942131c2218855071a1aa405a80950126216c33186c698db16742538ba68c4b18942064c5f88a21392629c52116bd2f660d4881b91f6027c40d45d58baa00243f7cbd90fde283a608ca2d146a1a445174c0f9d1a132c600ca0b071a28fa5ecc7ef19711df618b877c97831f2c6444bbf8b6e179a597ca55083e1e5a54ec50f09621d347098ab48b8b14a425b85c4810f1a740434a6b806a28da4d5c7c718c525563c686bf193d23160e9805a8d630edc1dd8a66847f2af438a86b1047e07b41c548bf89762d3c15b43ed87da007a45bc5b51f9d0c9e3c58789064e327a459c02f1e9521d648b84ca87e70d5c1ac828d07e521be63789aa905709045184823949629ec52247ef8942127c50f47a5863628aa390c1c303c6082a38eca410baa28740918bbe8e2f1e2422785f08ce31d3c2e3c521018e0b7c5aa82bb057218a40af84ea8b63191c2928f888213031c17585291f2a0422224ce831c390fae2508a3686931f1c3c587890603163c71942c9898a00d20b1c6031c8618cc0e981cb1ede112402d413f891206f4415889c824728745e08a4080172b6450c4009801600d400440739166285a004c5b1001601cc32f894b12fe286400480790e06108c0b18cfd153a1edc4fb871d14a21ebc19887c307d6292c51383170692127c487890918aa21640588301147a39ec2fa869b1fa22c743a38613109606847d48561070e0aac78c810b0fb608d417c88451e7d00263a980090b6201cc3d787b30e0a352a004c7530f7a04fc4fb8a5100161f0c50c80730b6219c453480090db602c47d781610b8e048c16445c7944e0c5c52589b3129628f42fa869b1fa242243bc8a8f152e243c58e86371aa606847d3413f80e622dc09f447783a618ba1f5c5b109721e921a4ce6516161a1c2b18d0b0e8e29aa180c1630b6201e43818a9d084601dc3018b651a16231460784c10c563c64600416388461c0c2d88aaf20f23dfc2b08d810e4100262d88a690ea612e40b180e300110b263018b65097e1304759862e82c71d442d88b2f0fde144c2f08b1b075901ce2d8807302c62f64525416380e616c4388816318ce0faa0b1ca450b8e01cc388830114a21a2c00586dd08b228644d9897f129616c429a8a27093e1d4c63387af13ee058c73282c905560aa448789110ac63c6462a88a3182e23cc4728c1b180a25844f1871705b6073443a8c1105750c062d883011ea901ce2e38a450f861ef45258a510d1601cc62f89f71cca22fc48885e111ca3b1c8744073948a1ef452887c314961a2c36e807313c60a5c6028fe9196a23bc4fb831111c23cc42434073929626cc0058a19148a171c3e18a4b0f7a294451381630dba1a2c22c807712fe16c429a8349121e244462a8c1711ca306c4b08f2f1412100c0d3807313ee0aac38b82db147a39fc7de87471f8901ce4a589b30016286452285c70f86292c3de8a51144e058c34586dd069224444728f2f034e08444878c17183628244b08c5508b216c429a82ef068e400423b8a3d1f2601cc0f18f5088ef23cc74c826500fa3324437821886931d4c3de8a51148a1f0c525868b0b8e01dc1a48c531cca158c4fb82db08ee3ab44aa47179d322d2c68a8cc882c71b742fe849f0d16116447c884b1e46235447788e3121e15c42b78c1b1e5e338c7328c6d1c3e0c7483c87170fda066c41f82368277058c09d8822992f120c45445c786923ebc2e387c3069216c43858670859311cc23c80770b620b2475185ec991b1a5c34c87f098db16c47534c678ea63c3a45fc7510b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28945eb89b505d6159c3cd8d13123627d458083451d220a7418885b515b622fc6b245318b3a3974758403385d6293c00a8a17006a28c425080d5140e0cc419b8b0d13ea2ccc06580db144a0ef42ce84f715a600ca1f6c3bd058f129c2fe85b08213042402d40158a5203543a782e50eda0b1c2e280c507ae139c25a80150396296c32c42c78a521d3c172876d058e18a41ebc0c521890b1e4d582e5157628ec06a83ed144a0df45038a4f058e41746278f2a858f0354294874f05ca1db432c82c707ae360a1f6c0db15390f5e4838b9b0172317a163c4b7096a135c52d801481ef0c2c48d40d58a6212ac384877307da394c51282e50e9e14c45aa83d71462129c5c58a7f01b2032c61c8a3b01aa0944527859d0066247448d8b7d20d613dc52183b318f60b1c47d8015018203dc1b6813507f222442478da2858f246c8358a43123a305c5e281d7058e1e7475a4bc58026247448d8c5520d6290c483822d1b2e2f140da4a7f85ca1d3c1688ecf035206c486280c5006a130c53f4e5385ca1d3c29880db17ae3b3c45b854487db0fb41288a4e87db0bac298874f16aa0fb451883d787ae00d21f6c7090ee630e43a7853113ea2d541f68a2505d6167468985630ace285c0628e7709d60fd408443ed85d61e4c298874d1b6a036c4da82cf116e3b3c0f38c9d1dfa14041f68e048e1329343e3870881ab003c06a8ece9b2f1d3c4838edb14fe08b46b4867f0e1a15146cb4cef8f1a165467749999332193c01a85210f96394a4ccc03503fe1b3c25189989e972f4c7a58be893330b8c01a852113313d462908b429e9716641d98fc298cf015c656911894b70ba452d41ff8f8e07fc01a40a5868e319c3d8847f20161c2c71c8281090e0c3c19480a502693d1e3e38cc281eb03d44e84a899ae615a4544880c9e8b1a8c18e8e5698ef172437f87fa84532e141148c769e7f1c0c3828ca29e7b2dd426487e710753cd679a8d110c061d340b1876117263a0279ac74d1e6312c45b24d118e9a344242fc60710bd10262048fa294bf186c52f4e3b877a38ec5dd4f2583ae08f2790cc290b793c3e51684a114253c0651584a7146d3bb64ea8bbb13b1398603b80750e1d1eee73087bb1852342a757c33713dd02ae0558eda8f771eec2de8eae9dcf1ec40c287ae81bb27a45d889ea8063037401843eb87d62872771c2e9057138267048a2c9967190c659430b960221543bd853d0622042c18549df93be1a444ee4edf84fa07a2300c60110b6069431d4a6998a229a45c290e49bcb116c6f24ed78db62a02549c32d15251b4e36986269d8f0f6432c4ccd8fee341c01783488bbb1454666451d8a3a308c3a682eb0c9230b406d89b517ae357c76781af1c0a2cdc2ee8d690a052eae009860717553ae62da83ac9d6702ec7334ead89862a6a755c7c706921b341968b0288f7191c725409f9fc6004404f847b12e9201e0ed828d100d3a9e5c28c7c9d4b0a843994ea386622c5274fcea306560cb45818e9e9d471ef4366478b81821e2a74fcc9f1da52b6e05b878b85ba0ae20b1ccc30d6e1fdc56d802102be058a366c78b0f1a1b3464f4e9781763b6a1f2c3e5203d16f62dd85bc8c4f318c3a782df0fc20d2446189b10c4e1962745c8c5056d20e616b8297062e0cdc41c8b749d0f1d34740cb850e9139ee00983771edd16f62de8ca29a5f14843e58d2e8dfb1f2c5ba8a4e8df71bec37e8ca29cf305dc0ba82d29c07380c3bb4e6d8dc6445438944618e221b244f38461115132f63cc84db1236159c5808a31197a28b21c2c7d3070a29f26b4c7470cfe11e43414c778e8e12ec25c867f0d0a112c2134baf85be0adc15c8957061a1d3406484b112a12e1625e84bb1db52b563a38f050562139422884e691230d0c743475b80ee31da1f7c7c70a5634ba11bc5f5070e0e3c00e8c1709422cec3708b411096438c3cb81a51236247c42a88e111e6381c29d8db90136118c3eb88431122103c34483ef155a2ebc11b471d834a17d42b28569047e393c1c58616847f1a7c11f43d98a4200d4297875b0c921d7c17486d30e3a3cb40fc83d91cda280a38ec4ed0c9214843af86d3006a1fbc3ad864f05d21dcc58682d1066207e481d82bb1c6602b42c787f71a521c746278ad50f4224744518b7d182e2f0c5c28d691cd91c765278a4114921a2438e4ad58b3a313c49d89a3142228c473c8a0087b313b401a87ef0c9e192400682e90ee642b470e8ac9039a0cc40658181193e0d4407287f700f2027c2e682b91fce39542418ad507b21674627893b134628445188e79823a28b21ecc12307b12b56276902d09e2313c56a4e6d8c9e00345038a01141a167437090f51ee62b7c5e046d38eb6193c17484330b7616f473c8c8888670d243ad852f1cda1ecc219870308e632b42ec8e55005e163c3694c4b940e282c1208a02965f2b4c7084b1b8e9e3be2549ccad0f1523f62e58ca2915b2ec45d040bd8a42385c2728d77017a3b6a257cb1b15263b6a019c7cb12fa312c29787cb0e9e00cc01a879b0f2e1f1419886db059a0b3c6c480cb01aa1fbc76d860914fe2d441bb827d0cfa07a43438d0f03f20c6c47e8057095e0c445978779115a243a019c74f12721e6c3e28331006603541674e77a18a0ae447d81c7065d399e16f8c6b03a222f43a78ecf1686039427d8748917b1d3c16f8ecf00ea) (ReplayFast.packedGroup 6 0x26fe3e5861f8e9e1d9a2a7cd5913e109463a789e90c3e00d44f789eb01ba153c4fa82510ace27e43e382df1d3e26fa128c54f13ea1d3c4f4861f006a27bc4f580dd05be27cc12883111d2227e474f87c7137f27ec3b58c6d0a2a27b2128c2df0a9e27d43a789e90c3e27ac01a89ef094203745f382b91d8206dc0e580ad13a63b3c79e89bf04a2036c4fd8c6d13d927ce16f854f13ea1d3c4f4861f01ba243c41b8a5913f61f041288ef9137e27cc4d84a5992122b9c487883705be153c4fa89e90c3e00d44f780dd0dc22c643cc89ed066214545868bd7028a3cb44df89f393a621ce0db8b748a9f153c06e461f81ba187c3018c470f8227ec3a7852114d227d41598b4313d218944f78c6d15ba27b230fc0dd0e9e148453489f5188e1f044fd86e10f8e27e430f89d3052e27cc86c82b311e2296443945c18e9e1702534c641158d187e30f80dc91673e2c7de8c6b0693181405f40dd81ba0d243e08c468fef33bc45987f693e30ef42538883115613cc56680cf07c1242e2598b5f081a15dc7e4434981ba14842e5902513f211c406ec74f006a03744fd89ef13d627c41a489e914d227b428a85cb204a27e43e38e5b00450d2629583490b971f2c5994349a04a230c4fc40dd81ba0b7c3a5852b1d6d037601a89ef0b9603744fc85b1069103764f584a113e23c742b380dc8b9727c401a89ef13d6186c4fc85670f7e27a41c6874b09422ec426386870d22227c4f98b7710a22a9437c85990f6214ec5c484031216172a534c59d0bea303436b85670dc229a44fc4a718a521db2238c7c718c6297a153c2a700ee11c486648cb869a1d4c7ef47bb8f7a1eea1a4c9f706923a7c4f8434986921ee4465834d0b790d2630d89f513e61a2430787bd0db60d246568a990f1a38cc128844f14be37fc4f5852b0a2a29c254cc3490c1e2e94017825b17cd16c63a985b083771a7c0dd8d5c90c32e144da897503ca37e22e5c5c90b96218226ac4d5039604d23ddc7530f752a2619d8ca694ff1ba486b400395da000c74645b18f7a16c45748a6d8b7a1eca534c61b13e9296e482858b01860f4c5818e17039202e208fc031023e02aa52cc8f111da305c5738c2b17fe0ecc2cc8c5c92eb145c6b247b98f7233e2483c1350e910fce8718cc6847f0b5c1f9404b809608fa052c0090149240e0598a88813f2e1404f49018bea39b204ac009012923065c28da4817b04d405e485f82fe2962260c135098109ee009885e816b17f405a414d84f605323d5c12b0f5522fe5c28974916f2634860408d80120232437cb8514d91c962588d84896f002469d43d3896a35da09ac4b5026902fe05f8eda824b049476d411f823e3b6a095c12b1db503860708eda817302e476d40b7816e3b6a098c1311db502a60548eda8147028c76d4135896e3b6a053c0a71db5023e0478eda8023004409a400f801e04d2072c00f01c901ce4f58cfd00e50ec625e875507a6172c2e48b3707610f4e25e875507a61c941d8c2cf12020ec20f7c9d505ae07ba392c34f166d0f4e3928b9300f20f4c1e58cdb10de326a1e9c0790e4a2e4c73983d290df07440f4479d949a27945ba8a0a8ebf276c2b389d687a71c9401e8079172612f43aa85031d9e074415b879d197e37d43af83d28f3b074415b83111f7a02b40048e9f146628645288f3b1d211c9625e875517ae036c4da834f069a338454d81e9184a3b6a25ec7550e8e12c425e8b8509761e7416882cf00de2d3c1a3905b200a3bbc45f8c6b0a3623043aa872513122a64836451b8796146c280472595620ea44c486330e4a31da3cecb850962036c5c947098eb60d4414382288e07030c2c68b908dfb14ac0a2468595ce2c62314c5150289187e29081448bbb00544e545c7815a3a322e2c0ad019604122e0c46f0b632ba41a78b588983163405e41b5839606d2237c7c10e96347c3d887050b7908be48189391db502ee30180bb0e961d2466a86bb0d720b7c6af8ddb18d622f476780a71cce3b6c6828377045e0d344378a68845f08bc64487030d0902ee72186b90c0602ec7828d0505be2f9c6af8eb3057103e6295846e817702ec3a785c71c8502ee3a786b701f2390c35c86af0d0e180c16f8d5f1bb60b7c2ee85ff017612fe5268a55145228d46368a0a8177335416f87690bfe1db429785dd0fde06dc6358e671d9e02ec06582b906221de4487883716fa12fc2608eed16f2279a260c4c113a21bf450644c19d76396451244bf9462276c51b89c513de20e450044138eaa24043f28eda81f3057c35780f91495049e0938eda81f3057c07c89f70012057c52986870d6e057c2e08a50853b0714877415f8d763c640af800f09820a720afc6bb1e32057c76d84bf053b02f401a415fa07e12cc01a40f981f2390c09485b30b5e05764488ca281f3390c094815d01f238a40af855d084615120aece4302522bdc35d84af053a3b6c017815d0982187a14ec4af20f2108c2b081530262016c2098eda84a7144c45b40d58a82368420740d38e860b440d88ece802b14bc4d5801480671cf41de84a1115623546db8acd09e62da431d859f013209c40694015802a1f04691401581aa281c00a8a17006a28c452780330a62289452680db136a0a742cc8d6504a614043a38b8507660dc41d6847d035e3bcc3428a42853b03545038015142e00d45188a4f0a62)) (q (ReplayFast.packedGroup 6 0x165415e45c1873e18ca2cacca103a6165458184df0c6633fc1a4451d8b7a257c65144678a2a1d342338e5b1a8d119e28a84b11be2138c01e874d08ce25e428285b50b723fe465182df16aa19640f28fdf04f2081c0e681c300b60e6c07044678a2a2d0c28a84b109c600f43b0851d1ff213847bb8ab10cb243ec23381e503c6371228ec4e31bfa0da42c4844d1d7214542588df1156a2a5472a44e38a2a1d345c582eb1b6a138c2588f171b1603142f285d30b12367c6fe8fc289c714543a6807309c63c54393801f0a3a0bac06d8b0d136a1d6c6df451d806a1d3428a8f151b6a2e2c3e382eb002a01cc06d8b0d068a26d4616851d1d9e0cc400781af03120c3418885c114aa217452345c19a62313c83b84db12461d7c3f4829706b5161652a8a41024628dc2fa84f18ace2eca271cdb50e9a0bac32c8b9710c111be4698c1a815302a45fb4433850e1c8a18cc7af09c616f2096cff71dce138c65140738f822ccc28a80730a42283c0048a1f0a5627fc27880dd0f2617543e085c114461f840968a290ace1efc58d864113b228947d0868b0ab104b63e085210fc2186c74f86d280e711bc3e0874b069a16f4039861b025a2c6c17184330ed104b63e080730c361484313407388de0d341a78ca30b7a1f042e084f10a2a1484295852f0e9604b47ac80dd0f2617543a5800900e60c6450589cf149a432c4f288dd052e20f42c289bc8633187c5768b01161e0c5c33188ad1462272c4bd89af0632290a456cf5f19c628ba30fc883115623bc61988ad0c3d243616b8d3c915b1f8416f865917263b3c06584f3077a275450287b98d16351230fca31139625ec5038a4309162782096c45901ba1e4c2ea8009163634a46fa905d0f72220c45588d50c3e432c5e1812d1776281a096c12d1cca243c4848c5511462c3c6198613071a258c5008a050ace1b7468e47b9a0ba34a406e8b2d1e6e286c60090808c3f417444188ab11aa432c18b8d290f2617540048deb0c3e281c497899713fa28045018a051fa2167c2b38c2b0dba3e7c79187fd0782085c804461f8baa37ac69483bd09e605b430f8bf519fa30cc138892b1841187e51c8c1b147513c61a3846e825b04b450a446f8a2a14bc3e0874b08de13c43d888ad1a3e402c2de85bb0502187a331ca0519c6281a30fc5511c7115262b38e4689e3187c33187730a921c4423787930a2a14842ea852f0f82002470e87e105be2c340eb80cb1e5a07e40d488bd03d23dac1428dc70f6a0ae42cc831109e201cc45588af16022a5c53d8e91145d198e2a487110c3e11bc3c985150a42175429586632196282c46d83bd109a2d5c27946638f821ee468f86630b79152606e890d0a56281c0048a310a42285c2378a430c3e14543e085fd13f62964526905d0ace152252cc7b91a3e1b6c5da49fb88de290c2fe861f0a56281c4d7894712f614bc4e580091462148450b87930a2a17543e089fb06323aac52649fb940e22ac46a8bbb0b322fe43da43198ace2bb458088f90552391c18c86990efd24ae10185671321243629785210f821d2c16f8df50ed226c470e8b0d0c822f6230fc46f0f26145429085d50a561f0400489ff143e283c48685670f7e187c2778a24915b1f045f688ac8c3f14542378a230f821d2c36e861f14d92436237851514461f04514861b1a3e3e8430f85bc915b16f468f461f88de14542908a0f0012287c29589ff0f2617543e0861f144a186c514856709de1efe49588ac8c3f145430f8a290f72198e1428e1c8c3f145429589ff08de288c2908a0f0012287c3c985d50f821d2c345856717622e8477c89d90c3e1ec41408307052e337230fc5150f821d2c29589ff0a42283c3c985d508de288c3458009143e159c5d88ba11df227647f480dc8bdf30142a7cc3d1dd1122e01b88d50a9d080e3b9890d14b22a944538203091627ea101c0e714b22a944868773114e1934343861f0bde14643e5849917321dc439c872f0406198c38745ef8ee6229c48687cb0ee6229c0738a59154a2434343864d093214ac39c8771040617ba30fc773114e24343df8a590c3e2a92563c4a70b3e033c278410580721c8424c852d195610041b480b7210a041255dc5b51a4d2ac63aa85b91c3509c631d82710c6d29663b9892b114d277e16e8e4092873c9c3bd492b928624ac28a8aba9287172c486492b85be1d3c1de84ed1a522b7448687730f96274c7898b3313f6277c52c8521006e2ac401a87ef136230440db89031256166c2cf894303b62dea495c5671a5224ac5c78c0d1b6e38ec51c89a71156076434c8ac691fb172447e4af78d322f4c6a48beb17d12ba63e18c930b7a1eba56ec6a50d2e28e256dc7311a121c3a563caed1c8d000e2b380028cc3198429d4943958e28e43538942958f1a643488ee09577288c3488a20956328543488a12954b28143488a0295331d3c52e4a5994b22a644534a9d8f96348254cc74f20ba29763e589d294b329644ef82d713f529664f282d7139d27ee4e48691138d27e62de87b482f727e40bd800e93f3414c0bd8010867f1d1419f49f58e860b3a4f9c29f1ead27c622883aa93df2d3437a8e84809f1f2402749ed8a2e29721c4c5a3071113d613684f4898318bc70981d3039613024f5c18101c927a64a080be91a330c446849d38a5e2e2a128c5a5162d037606e835504a1) (q (ReplayFast.packedGroup 6 0x247448d891f182e2c0442a88f305e2253c4c189b713ca28fc51a8aa3052e301433887190d3a1a7c22e8489112e22643fc8a7d0ad2043c70342f180d62fcc12089a7145a24fc7f78f0f0ace3d1438c8de50a750a660f080f9006a00545188a4d0ace344c06e846b0db6313c14c874d175e0c8c16f89b112a2255c3a38a808533078401a8a31094228ec2fa8a4d01f21e943a782df12a20a6426182f088d7293407c8d1301ba28ec00a87970eba3d0448e83111486305c0508baf1d6a075c5a341ad86aa078407c80350b3206b44bd8947135e278451d85dd1462293488e85f505ae16742d185a10ace11ac31086710ff21fb42ea87950b5519c688986f70672235a310c6a514c642922eac18f063e250a0d6c59906aa03e401a84d7035a0d540f080f9006a1b841208a2d0ace16ae73780dd006a0b7c4378e530f0e38741988cbd0fbe0c445d7905c835b14ac3a6835505be21bc2ea80dd1ca600ec4d8878712ae06b470e83310a8a16ac24783cb0e922ebc1fc8d6908a63c122eac2df147e1d3407c82ef066e2d742d583b309fe140406d80e30f0e1c2470e44d78f4a38242ce84c1848228d2230c82b146908de6fb8237123910de5c18bf08853159c2ce8d1287fb33ec5074293923a247c60b88f31ab20a4c42343eb941a28ac1de8ac316ee2f9456f84f287c70314313424995de0f8a091ce910e463a3207cc18b149e1f2c623818b149e172c50e818b149e186c52a87cb01f2145429785d5006a28dc3a785670fc20b7c32089b11482048c0db88d8831703e40c58a4104921454290852f07f9092612484290e22085c0c58a4102c6180c07c8a0d13ce10dc0e5862f0c661d847ea82b7015a0c440ad83eb09ae031470b89d1044600dc16b81b503ae302441d8b09102221a431083311b322c321f5c6030c66004c6e090b91a5641b2124c4290e22085c0c58a410c0610dc1f5803504910fae09a86710982385c3b081d30c4e18cc1cf80be849328dc3888217031629040b1842914aa180c07c8a1d07d6159c5a187570ec2092474083fc84931c4410b818b1482058c52a80f9141a138c51583bd1d9e032c27988ab15da2c0412486d30ef510de3888217031602ec5204429988e2cd407c8c63031629041fec74f13a2279c2ea8a2b141a0ef416f8b9313623b3c0db80cb16ea2e0427941638f8e058a0c5c711042e062c52a87c719990f4632c8b428317183c3b980f90e2219647a88a1d006a1612086c37d0c1e28341158b130c4503e655387cb149e0d5452087c714aa1a6c4f383d512a603e45478b2d122223bc230842881f30d5455387cb0f8e261c4a989bb13ce0f545208a55149e085c32f810d0d3617d42958b1d1b1a184c0db837d03161de418882b70eb21d841758f0301f20ff45d783d11c6d062e4f38a4f052e295434d82171376254c4c38911122a23cc3f484370e36118436d86e50876122444b88990ff229f40b0813903160c7c1af835b05aa0b5c19882bb13a2387464080c5016e07a401a80111121043614b869b0bea037418b8e651fd23f44487891112121b8c62a88f310b22c746c686130e3606e421d8489112e226441f87f914fa086c19a810d05f11b2612089dc8c8f159c30ec59d0eb9153e2a7871887df0c1c19fc3450686328a10bc217122223cc5248a4f0e960cfc4f383ef14821a2421b43ef87de13143a58a49042e243c48888f30e9e0cfc4f38355141a187441b8a4f0f8e274c4e882df10e626c230ec61d149d0fbe527833f13ce085c48888f314921d2c1f7861d94aa1a2c21bcc05149d0fbe50e86710e9e135458185210f8e162c48287910ed50cfe5248217121e305c19f874f1876293c29585150c390cfe1748217121e31545248a4f14820cfc65d8a0d1be6119c50e433f9492085c527874f121e305c5158c1b141a14ac58f42178c8e085c50e85210d921d146f883ef086e29545248a4f14821a245f1877719c61e8c2b1831100b60cfc272903d073602fa364c3ef086e29545248a410bee085c50e874b0c8e3efc1748a0d08ce41ac51588d516d1191e21b8a55149e0fbc5248a410d121d2c36488ef05be41aa21bc21708e228721f7c217143a11c410b8a1d0a421d3c61d8217143a14841598a0d149e29543a78a4913ce11bc5a18a2b09620c1616f8b66819f033c0668a66842f13145248a4f0e961f043df8a55146e0fac3e383ef042e192432389e7141a0a5c3a789ab103e274210bca4f0e96290452482171186283210bc00d01ba17dc4dd8953130e37cc1c688c7119e237c3f38aad1ac2131c1098217086e102c2b48304903f0b7c59989b10a2a06dc51589bd15422daa1f7c3ef1a223aac5158a491482293c344874b1e6628323e0ca49149e1a2c26287770ace29aa3dfc00903fe29523d7cdb1159e22aa14cc56705323aea3afca8915a62f5230bcb2d15da21d430b4171819e05c23a5c74b189e01cc527474b989e1b740398a4889471484251876c8aa70b7c40f405189661d3c4a08553095e01447cb81310e4f0894190830c8aa715dc2a944af8e9e0144257455398a61484259874f1282437c21280be895f12cc3a78d83128212bc09888910abe39246518d710aa51c8e05686d386220282331c3890ff21bc470546278576074c58882b88c3f166c2cf87fc8403080458c459599420cac2ca43498c0e0d222cacca103a6) (ReplayFast.packedGroup 6 0xa44b582df16660d8c57e8519036e259c55f896286a7237441e802912d625fc3a6808b0056009c77c895d06a607c40db836398461d3416f8afd13610d4e045802912d625fc3a68ef905aa1da43b2876a85db16d44ba42e38eaa0b845cb418b8c6218d430386050da23a5c15e41218d8633d2045c97f011625cc03989870f9625ec12087c7130503ce540822d1cbd03b6550863c811702e4045895d005225ac0158027005a1f2c4bd86e10c7a237454b883d123e30243cc82d706622f5c4ad408b805218a44b5402183a2008431a40858f96180c05d8b070e5e12441b5867c8053022c4b784a7010a00ac0138029005a25fc07684f7115e221c54b8b3d0c7618f44b985f30bfa1b6c4bb80bb0c5a0df403989870dc225ec3e5872f090612641ee8962811725fc0048987010a00ac013802d006a12cc290840d0aee0df4045897b0dc218f446d888903fe260c12089731af23832045cd2f00690216015802d12fe022c4b985f5167a235446d8b2d109a02144b380f30f9e25ba079c97f005a00ac0458973167a236c4268029094e13dc076c59d017301cc04a408b92fe19044bd8649005600a4016807303161b8431e88db109a02144b3862512de129c2ce84f6810b13b457a40838e8e181c30280b881030d8c43b886d07261a44207407f8dd63bcc1b2855480c308b4112812b0242106c02d405f80ee0fba02ec61b146101166c38a28808702547df8c4a802f010400b8027108d01060218041008a017402f8061136621d44db82e31346022c01a807f132e377c176885880ff0b8c4d189b3006a10341be8c53015a1484041886f133e017402f804300c2010402280ed131e01fc0408085077a0f6c441888b165a204c07982d50e9e05143b68ee10bea3072171c875136e21bc4cf89b301da263c03989bb0b3a0b8c290852b1336265c2b38c6d181a26bc39189a685db26cc076846d131d0b8e4d9807313760b8c4d980ed131e193c44242e3936601cc4dd8875136e017402f804300c2010402280ed131e0b8c0a287711dc21f2c41d4083936603b44c7898b010600d44d182ed137605bc44242ed80e626ca041c9b30e120d4c4d980ed131e0bb404189af0c9e1d3c5384353936614a4076898f05da21d44db805d00be010c0308041008a022c1a98771183e192442c4353936603b44c7886f133e334c3e5835290eb26cc43a81ff134521d643a89b2910b26bc041c86f0106267a43ac86f0c3626bc4cf80ed131e01cc3e389bb18da2ff44cb486f936603b44c782e310de26cc3a6805d00be010c0308041008a03b44c780730f8e1f2c28a89bb136e26bc68782411dc121be63f89b290b33b8441dc241135d207e3a38b85035218ba408c52314b51f562ca84e9074e38cc15e451d8f862ba464986ff0a391f061368d788f7f0d242744125824a016a3cac56718051e461e58f2d09fe070c5c2474185b6192c45942b3856618e64d681c302690ace06289ad039a3f5a102c971125903b64d9870901da26dc30d89af0dc208146dc89a711da2b9c62d8f471325081607689b70c3626bc3708db911da2b9c4788c171676075c63c8e1c81071b8404180850a9d03b60f5877301da26bc10280730a5626ec08782410566269a102c205133e03b41a9c9af132e0ef4041807f010a01cc4dd86e11b72153c47889a3110a00d4206837d07b9081607689af010601fc102883705be01cc4dd86e1048236e44d388ed173a2b9c271879913160cc416b8e7103e5081607689af0106021447887190dc21c22076c083010203b416a82d713161d3c3a08997153a266c01a89a306a63a444878915110a1fa41ad833117ae08121a9c2d713160b540f5831106a60c5c5f389930f220d1c4dd8531133e189c0d489b481db07ac07686391df60c4418b833113261e465f38e1d035207a403c827d07dd03b64338885106e203c041807f0102359c0f981b703ae1d3c16f8ac90576032c05680ed13161d044da8c328b0b0e5c270454d8f8e341a23bca3519ca28a2234c60308ed0fae6ea81d9167a11a41e24217842e15b42b587f4842f1dec3bb831f0d4a1fd20afc51f0e8a2c9207cc05b1eee2c8a04ac0f90a9a03e404a815f0f96085c30180bb0fa9057e04a8b1b01f102563a78095145614543c88a4f07d6057a04ac74f01f202543e58c90812b283404a8a1d006a28dc5208a4f042e0fac2c28ccd14a916162b3899487d7025401a8a1d0f8e161204ac74f01f2148457587bf0f8e295407c8649148202543ca8a4f0d36085c07c8779062240f449c80bf1dc502563ca80f90c92119c04a8a411e0217d41f589088f7f14843a7815f82be1daa3cac5210f2303e43b0c7cb1d95057e17180f8821b14843b040958a420254520810d02be085c3b0c74f14d1043607c8577021a14843b08c2f14d2085a086c1c5039e02f204ac40d096615dc29080f90c1e26646e88fa921be366c8748c89145604343438d2b01291b4e2dc8ca2820717f436941018202040c296801e8ec3180c62146f98f861be418c47599426159c516475792fe252c53343198ea60c62391c7cb16351c2603989ba8da70ef4375833c8c4f26d44a68d888bf724e405f44d989be136431345ab931a22dc6a7855e88d717ec178c2a90fd50a6662d8a9f16e902e605c84e6835b1a5c57b410f86aa0f5407c803503c206b414c86e10f2e)))) (q (q (ReplayFast.packedGroup 6 0x148409d876a82c702740118163001a28d44ed8a2d0e9e082c188832308c223ec3058941045a130c54085150db61dac3e591011461118604e802304160c44006874f015a0ad44d882e9942202745168a3500461d3c4e987cb1462043c271869b14021fbc3bc838d216a243a105c2b9056e255c186805f0192053c0078011016d058e517800d146a025404e8553145904766f088628047082c02e877302c6284404e874f05d201cc011852b0a2a025408e8a0085d30ba4105874f0f8e4262174c6531402082c02e877302c6284404e80730a2a025408eca1f0dc20472105c073012a28d404e8a2d048211b45184163813a28b4039809502c61f2c3e3846082c714843a7909882771f2c41540ff97263a1a05cc74f03a230ec105803d01fe26a204ec0b902c602743e58a30813b192417489db131e28d43a7893b0e220a5c29786e1013a0b542ff876d1402138c1fa83f1143e28443f7846f1e8a28bc1dc8ba70176169c09d879906622e347568e8282770ef448e891b1146305c5808069215618f431481db0ec9027638886490dfa305c61c82e51402138c50f83bd0c7a075c04e8331171902764c78a3505d2276c14b87110dfa305c3248c391402138c50f8b691e8a0ef431e81db03ae1cf439d8b4b1baa039c49d8799123e248c47987e90e3230141ab835d028610fc2428311027618a456480a10ee2032c056809c8dfb263c17489db052e28d4478890f123a1c646028dbb087e19244c78a3512761e6459887f107ea2842324c2e913b6263c51a81631276271416b87cb14620a5c370864914fe1e643cb86fd161220dc43488f11c42301438c8dbb0d421a443ed46fd938a0ba44ed816306aa280401b87cb14621b84324879906620b5c7388c088c93058c4c782e913b6271416b87cb14621b8414b8a351276247448f8923106e305c47987e91baa30146dd8e210d421bac41481630f9628c4307874f037e0b7c5ba85ff14010ba60b186fd041f264c01e87cb0417074432482e90416083c13b8ee517cd264e3a7852f1875263e3e3816380e602544ca8a1f131e28d41aa8a01077a264c7578ef302c628ba4cacb1b00e6263c51a861b06aa280402e89db012a1d3c6118f35138a1d2c16f800d15fa26c406e81b70531264e4c78f471469263e59a8b1b13b613bc518835514021d3c50f82df166611bc51789d30a422e4c45e8ecf1ed6262e0538b64930f1dc442c498389862502139c1a5034e09ca4bfcdad0ed1102610a8213081125ee3ce89ce92ef0b7c0e98f068bf725042fd49738a42172a4b7c8f111da305c5738f4a8aa31544586450f826a1d3c28782df028a25ae786896781c23b3a4b1c74f045a241a1fac52905d60f8a084c74f05d629c41d083f50211239e4a283508d571bac47386aa92c304d4274495d8dc217ba392c5c90e49256e2588dc892a712c463e494d86623bca49fc1c31d35224e1a38893167124d605f84e487c703141f18fd5026922ce32282db11650d361a68d0a925f142c5df492d941628a45548b6916b6367231ac65d0c690a2606383490512016a495c7471f6e04d2482c1d10c9635ea46cc7651bf5235e15a863291a7190c6bd48b78a4e13aa458c2db03d11ea62fe86e10f521e5c48e891b182e238431b846312c116ae09885aa915b181430380b69117222c651412183a20b6c0908f0691170d1436a488584061dda43bca5117b628f243ac2d1059e075c768486f8dca24d229bc22d0a6d216634c86970c51211e3b8862890770e3455f8613048e0e2a08ec93b023a28b2409c8d5152e2c0448f806b0712200e3b286288fc727544f089d918da276a26bc7a50b3a135c5184217808a107c55487e31545010602082168eaf01043ab429380823bd2013c02700820a4a30fc0270082187a001c0410005033e0138041019d06b602081ac8917009c020848a8cc7009c02086628813010401384088067009c020803280970104025471d804e010438e40878082021a1c2c041004e0e12358c02700821ac22a4c027008215223fec0270082393a11fc027008208fa3fdc027008232e209dc027008204ea1c5c04107151fe60138b208feb010464647f3808222c21f9c04107e5184601380410c210476020811c85fb009c17e4575808215d22d4c041004e16a23f8c02700822ef21f0c041004e0f823f6c027008226922fcc0270bf11bc601380410de112b601384ac8953010401384a88fbb009c0208ddc8fb7009c6a847d9804e01046f147d7808235b22b9c0410ae50e0e013804107051f4e01387da800f009c00347cf804e1f4a3d8c0270fad1dc60138a788edf009c0208a648ed3009c02087fc8ecb010401387f88e9b009c02088028e47009c02087f280cf009c02080668e1301043ee46eb80821fd2026c04100991b4e02087f08d23010453e462980821fb2283c0411a7d0f7660c8bf4811b15dc04643db804e1f621c9c7011a710dae39a8ff30541070629681c086c70b444f582cc86a73ddc6a68f7881173ddc6f6402d9592387463189ea8057141c02d40298b6a1b4a013c02912d625fc3a6808b005600b401385f30bfa17d44bb897301760d4c31e86db06c6261c3708ab912f50d8e3d887fb20d223f2013d0e306a625cc46d8889005225ac4bf808b004e00b41b1876f05d2258c57e8d6f12cd0d8e4bf90e306a625cc46a8b2d0116) (ReplayFast.packedGroup 6 0xa9a011c073012a037419b87c7012233340ff8a0500462ccc5cf82c51a290246039809501ba0cdc4d587c70c361d3c666874b03fe008c59982df0a2a024477c8b931d9e26c406581b71a2a37bc14c89d881231f1c6668b330a2a1f84039861b0e96025419b8097123a02445098a15141e014c1ec89d6812f316c04a40918f8e2ccc28a8ccd18aa02445108df3144502463e387e11666186c763408d80e6003406e8045007e1f1c30d8a07199a11c450b8b350c3607fc01184a114861d2c04a8337144a16743d0891b05be1f8423d8a3b071a17dc30b400d801a00fa042c8df0fd6199433382a9081610141098846808b230c01fc08d137e02340228519095600fc0468073021d011601f803514520114039802314aa107c7744045945201cc52a891d16fa11dc1e18085147e00fc50d8a2900e6008c48e88a3019a42fc52a8045012e247c4798c55129e024406786908123021451f803f143628a40398023123a228c06690bf14aa011404b891f11e6315404880cf949a29544a7841f00960802066c38f0aca300a04bc91b10aa24744518569099204f429e4091945201cc0118a55123a2df475d80cb12461fa448f8045007e42fc5268a1b010a28fc4a780970122273a04bc62911461d7c06686110ede17e43748339109609cc3fe84cb01d603a41ae409180e6021451f874f05ca295420f8874811b01cc01f8a1b010a28fc52a894f141630040468023094203b407382e502de279400f8217149a14bc2718a29008a0ee406781bb012e15942b486910c52091c48e891b11462df430b84cb012217e2123c389198a1dba04bc4a11806227c5738b7710a20e246628ebb0a7a025c3f94217953203b2067c4a1118e033c467416f81da01cc0468023141600fc50d8085147e29542fa816f083e21c42718a2882df05bc076410d83c614da076c2df141600fc50d8073011a008c2508085180228fc52a874f0bea3b6430b88ab11aa384451480ed021a3a6c8568f2d02b607f40eb81e5167a0ecc460410d81da01cc046802314aa282c01f8a1b010a28fc16f8c01094217d430b88ab1c2228a448d874f0a2a2d5476481f9083e304a076c073011a008c52a8a0b007e286c0428a3f05be300425085f50c2e22ac7088a29106a1d3c4d881b70a2a2ccc3e5897a819f2ddc3f38ebb0b8a132a046c035007f25cc01f808500e602341ea80ec811b04344f28073010a28fc52a803f0ce2008c2fa841f011a273c4a78247167e375410b8a2914ee2d2c0678bc0848f29543388a4d052e107c54b8c17123e23c470a8389180a1c643b2869d1bf5085e258807314aa02146258525011a04344f28a4d052e00ec20f874f076631742cc8797123e23cc602871920ba120c49390ec82f31224026889c821b334c01f808500e603b623384be807f02143a7803f0d9e0b7c251403f80e62954042803f189610341cb8c5309661d3c4f4403f810a28fc2fa8073083e02344e783d508ce1034554837d125a2794578840d0a421d3c343803f15d502360428a3f011a17d4039899d0c9e107c3a7880b141629542718a29042e22845fa408d80e60b94294808514aa1d3c15f80c507ae008c47d81c7035226d45648e1d145201140658331094e3e6448e8b7d09ee2aa40848f7709d502161aa80ed00e60234042810d0a4205140bc84be810b01cc52a8085213e0d540768a291416286c01a8531004502360398a55010a427c523835501da2aa40398ef314a902160768073011a29540228084811b1d3c01a840d011a12cc1cf84af153616aa042c07314aa1d3c123891d17a6291c5b2807314aa2f4c52380ed06aa118401a8797097e1b6c320808488c303b41aa8073021a12cc25f424781da28a41aa8a0b0e9e2df460b8bbb130a12740868b65219503b63a78ab90a2a05142308a1b00e600d401184a106aa282c20f84e3139e183c52a874f13ca00dc16b8903048e1e6425a82df06620ecc4d88e1d036e075c076879c848f27945268297129e247448f8837182e23cc4bd8dd51d521c64123843f104e1b4a25ac74f0a2a01cc20f846106aa138c52a879705be16645c98b8509fd03c616b880f106e03bc0788c09015e063428344618a1e12c481f44339f7a3b3a17fc1a903d10ba61a38c8085c329445228a4b0bfa1b7417f42918c0a12ec747419185ae064212ec8410edd08160a8817a82f300d4259874f1ce903f63c1858b02b6097402d8717089e179c0bc845309c212d47f385e702b6016c07e820481070e940418b4482770b8484282d0820b194408240f39466027603980228113182c079405d8522200a011c023146201744b98a1080bb008c51887cb137e280402e809d145a131459982df0a2a1fbc76c402380ba04ec04a802313b602745168eaf00a628bc2a684c080bb0c44011809d00ba10cc1748e1d04b2022202ec13b012a3abc01189db013a28b402e861b0f8e26ac14b89c505ae0d5c43488f3199a28bc3a58ef0886704ec3ad831101ba008c04e906d05be0ba44ab82b504b223ec04480131592109c21984610f962ccc28a802c88c302745168a350046276c51886d90d361a043a58fe885d30b7c04a8a3502763abc01189db013a28b415d80ad041628c40b182d7138a0314174420b85be1d3c3e5897313a626c209dc2df0275058e34d82971d4104ee04e8a2d001a28d404a874f02c6)) (q (ReplayFast.packedGroup 6 0x1e8c7258f77041d0b961208094841f24e40dd810d8386043207fc60f007e25cc01f852109622ac43a78467157632241a18e1d1dfa09f4123403f807e1d3c01a839501fe260c10782df117a10f47b5898b103500fe172807308da00fc3a78035072a03fc4c18019141e083c0798ecf0196036484286090e920ddc1b684210df61b04583867d03aa1acc6ed4421807e006404a8cd1142d03fe039839508da00fc00c85150b960b7c07584e303c2180c07f439580e6083c236803f0032275c04a84210a2a172c1ca835503c10e5600c89fd142a285c1ca84e30d160a5c4e08c05196a23c4188883705be21cc15b4421806a083c236803f0032283c04a83fd142a275c2108d1b142d10863e58c630e9e1d9c4fe8a1505be10f43c080cb084107e61a181f8808b0114758420f841e11b63b9800c841f11b4107803f003201cc0f0420f828a2c6c295820e88ef0df422b447181ba27da230c09514a50336066879688931a0c33f847907dd10f616887871d9d01866408b510d5e0afc33e8061061110ce30588f6883f0b74719878b1d15105e321873287e71d1c2ca83a70f7d0f8e3038743115a421416e843287b33cb40fd43c797ae0d3406d85c90a350e5e3a982dd068e1e2c59c817b059d0e2630285c086832e141168d6885f7054400742eb844a327a164c38f1d3101f603e8974858b12642898158857f3c141d3863303960ad44b042bb8a16385a153c52305ba0f8a14cc1350b0a06ea139c22b0c062d42123c3ef040b0814187423b866237a2092c9ef0b51044624c86430e5d0186115822500c2328c20b8111024904b63a9812c842f1a94348420b826a2c140dd40b98c96074405c8f8a8403192c30184f483f30a041428891060e081416941f1840a0c1a052c7bd0ea616c405241ef801203ca0e7c6830cfe251423c8e34837704d449a416f80ce0d020b2c5f5167a09c44bf40838a4e020a09dc75118ee324c65188fd12bd048e6f38a1881df0d5c0b2835e81db1a8421e40d38ada15ac58c86e1123a246c48f8c171602214c42a88f3169637546eb86290fda20fc44687710a820aac56882fb081e1dd422d8712817322b415d40a18c860e9428f8499013a10040e7803a813b190c1d2851f09323ddc3e086a8812f10142b2853a80fb0b8c5c2404595a63392016c18d067621aa011c3891c2a1d9200cc0ed0e9e00b402280190a5e0bac3b6807d0046182c30480b70cb20aec0fc813a80fb1d3c00c852f05d61db4022802d01da02e41f8402380e602540168c4f098a008c01a801901da00b42718073012a01f404e402380e6025401680ed0032138c26280350eb2382404b401980e60254016802301da1dcc625823b098a00d404e8123123623542b384a1008a17cc050890f1146006460781ef00d2131c05980af14760dfc0468e1507120fca050c4c5006a027409188d505be159c2508073012a00b40768773189601142f98e91110a0c44305860905722d246e38ac906f62f1a046c2951e89008e2628035013a008c4878e9106220282011c4c501da00b405c808d008a00d404e86050c0e01cc04a874f1146305c05083111d22244447982df0ace128400c896700461f8a050c0450c0a181c76082df01a6371c050408d898a011401a809d00e602540168603189e03bc7744023944a27fc4e186e1004501f62b384c50fde01f45f8869b140e28941c68c151dd101f6487890911462b9c8068ee9078d0116262808d01da00b40b784e3008a1dcc0398095094206ec48789111212228c4798ae703e2280c51d89c7181e01a4059837b1c2a0e2453f807d1dc107c6076802d00e60254250856703df1dcc5f78c4a8377159c076802d02de138c022874f1d2222146d783110e922ebc81e8b8482df011401680ed098a0b7c0b78a25144227fc164869b071a02743f78bf10ace243c62a88a31aba245c266416f85be13143a7816f06620b3c065808d00e6025475d8123115505be03980950592027475880ef8246246a022c0ed098a00b405c8073012a00d404e8567008a167468980dd0246246c758897d0f8a0cc405d8448808b03b4022802d002a138c2628035013a02e40918073012a131401a86e113b20a5c477891b180a43643cc868714460cc46c18e1d09863a0a022c2df098a2e4c076802d017201cc04a874f006a26c4767809d036e032c0b789e11396281c4a382d7006e048c40688351106246c07789bd03e238541c480af051a0764022416f898a00d404e8123098a0b7c076802d01722e4c0398095106a235448d86e10f32316c19880dd1c3a075c0f4828504fa05bc4b68b51139105be26282df0e9e26c40db80ed03de131416f874f17263a040b7412395da2c04091416f898a0b7c3a789b1036e00d404e8ecf117a00b40768073012a1f8c7b58b751b8e20d40508b01101100b63e584ef02de1d3c3e589d3192213142e5851504160b7c17f8ac9005a206a0cacca30b6a05620b7c7cb166a01d403c874f0f96274c64884c505be3bf4072881a827b065406c8106821f31b418d40ed8ee61314039852b137e1d3c58f810e81d714ac039874f163e2c9c0874019803a006426640e9819238a2067c7ed07b5033637a82468127024c09e811a812f1d2c61a8884811b00d404e40458d621fea011cdd51b761522006c03f008a26ac006808d14be008a048cd37089a) (q (ReplayFast.packedGroup 6 0x344c4421b801a1f32107c00d13c50816006894a8407003452241ff801a292a0f8c00d141107860068a268377003429941b3801a28620d8c00d139906ae006865c82f7003432a414f801a28f2072c00d0cad037629d853f02d63d3a05ece4514c2363205dc135017e06ec4f884e6815300345138a091432264451e40719696261a037c00d182e208a021c0bb068e1d4c004804300ea01c4169806f04fa0c1c18780a902a20042038c04300f20d1c004824705022f342db800d0086002403c8347048e0a045e6827d00e202ec3a9851d0ba6176c2eb86cf017a1d242178a51001a00240798a27094e26e43a982dd09fa224c0ff84771e0902f60048079068e091c1408bcd04fa4392038c07500f20d1c00480dd1c720a041234043868e053c184831100e200240728753017a06cc3a48211008602ec08e86db179a23f4872414f80120d1c03880e5017a06ac0bd8057029e370a08ec00d14a229147cf8a3c81cb1b5407281f080e302ec1a3875300120b4c08e81e30daa06c442f80a900e2004208ec00d0ea60d1c16981d7017600240f48d29035e336408e830f062205fc5e686db148a32bc43b40bb868e1d4c05d82d303c23364243827d03d202ec1a3875315fd07861a3875301760b3c16d81e083ff00345228a4b1b6619bc50c41e1801a41540d8c7530a3902ee1a380090176081418340bb81760d1c3a9800901ca0a04574834703620c241888211037f003417041b1817600241a380e504fa26e41408bcd0b6e0b74626412b8c0a0db431940e58daa08c402a817a81770d1c00480bd044e02ea05ed01d023902ee3a9851d017600241a3804313720b743a98a9b0b7a2f3428e81ab0442181c65180e5096e13ec0958fe71e0a02f42288e890c6504ae59c80c91519047618382fb061d04260068a5081eb1d4c009834b0522314403d836d0c66074474189b9055e224a076c27301d716f43db40dd8ea63212069c7c30bd9033e1a686ff0631025604d840b080a033a048c4b118fa1d5404880ab0256328c1a182cf05a609f41f7850b15a902460d8854505a501ce00687cd0121014633384090cc900d635286a7123a246c2b98b7d10a6050448c8bba803317d47268dce802b0ecc19e400d80e6025400a80dd00a20cdc069800d003201cc04a803501e603ac28a852b141e02c44fe40eb801a00643b980730e9e1d8461d81e081a70144006801913ae005406e831700e6025419b89330ee6034c07589fd01ea270416b80370212285c0b18297117220e41ab886710ca21a441b8b0111e6302458580ed033a06fc01a882901e615b4375410981a614542e540f58e9e297427140d380a2003400c89d71266005406e8073012a283c07a82d71382318c3e58a17006a03cc1fe87ef01a503d6028800d0032275c07a82df141e01cc00a80dd012a0cdc3a78035087a03cc0658d1481eb003400c8a0f00e6005406e8317012a0cdc63187cb142e0a5c1ab803510c61a14079405192e60142058c3bd0089014602880b10a4200343b980730e9e3efc61d84670f4902c60288521002a1d3c7df8c3b1216005406e800d00e60254290874f00a230ec7df80f3066e3ac448e8b7d0ee63844625405181ea005406e8073012a0cdc05880510a421d3c08e810916aa189481b804501e504762768521168601cc04a86250fc504261fa8073012a005406e800d062e0cdc290874f052e2d5431280f30b3a129c75889230fd20d5c16b892901a71b840698e6e81eb005406e800d062e01cc04a833701620fd407a89d9144a270c14b82d7023a0d5a07ac4b10a421d3c1828b428163014429083d080a31484006877300e6025400a835500a202c436482d701ea0f5c4ef80c51f0a096408484ea8163177416b89e080a30d54290801501ba00343b98073012a1d3c16f876d066e01443cc90770f361b6c2cc80b109ae12c44bc8ab505160f245ee8eff0c163ddc2c481c70446376c33f4051801a01cc04a8355002a03740ff89e11476447433885f5128e177418b83370a42247448d8923182e2c0442987e917b641fc7328daf06b2014407984450ac606340208299047e21140cd86f5043618dc17c83bf0fd907fe18b83370d92058c14b835706f60a920fcc1e7005105160d5824e821f097410c40bd88fe11cc2f4403f88aa33a200ac03f002a02f42bb84ae817b0b7c00a81ff007e1d3c05e88f50a4a1db432684a4817b00fc00a874f09661d243a78521081a223c3b6407180aa0544038401580e6005205dd00b03062f32021c1af040a336200ac00d002a00fc29081450e9e29a41aa80f3012a0b7c1fa8b5507e2010c3a5810f1eee02f40e58fd51e0e0adc1d382bf1dfe1a1c5a380bb0fc6075c2ce85ef207102ee05d8a24821f01644bb40bb807e0fd416f874f120e254c1b18a23035e217480e80e4808700fc3a780bb12c6241c0e781b4802b00fc00a8773012a03cc3a7897306f628ec02189dd021e257460287a5096225bc4a88a38821f00fc3a78687040625443a3813512c610cc6b481f90e19010e4b98a3b012a1d3c669804308ce043a07fc8870ff5005607f877305ca083c04a860f007e0b7c4b9801509ae0c6c5218ebf12f90c6e16f860f012a00fc3a789510e8e04d44b183630aa2075c0e781a906621e7c7848ed7056d083e307803f0a420254079874f19a61d8426b831b094e) (ReplayFast.packedGroup 6 0x328c10e83ef062214d20c3c49f040a16746898471067e061c188831f10b2092448d88550e6e14f2124ccc50cc5061e2ce861d0ef6149c4844015802a054e30d825c802b0e5c343801502a6328c0718c9f0f921eec3878111030e1cd42ef8ab1035b14041b983ac830f095c36641538f7611843e48cc308e20cdc64f8235036611dc25082030b1e1dcc30785630e221a1c130829b001a17f40c385df0a26145c0a9873903e206c43d086450b42168c107874d11d21ab421f84430492131a0c3c7bb00ea0984230858f193e11dc3e485630d0e06b44ba80db170a061c2808cff072a3fca0d6c7c9198611c419b8235036612843b9860f0e2208140ac849903e2054c3d085a10b461d3447486ad0872110c33a84c705560aa445286b106ce0b820a9c1b3123a228c26480ad01ef38cc79440158eaa0e5c0d9856304061a1c08486990d2e16042bf8153194609841c984610bfa003416f833f030e036c0d88015059a161407b828104ea06b427f83b308a214e42f18730835b17842ef900e81ef0b5434b86990eaa08142c180f7076613fc28981f105b6083c01b8dd50866152454381ac8b0b328c5c28227036914e62fe82610d2e1a640d982050d0e114407b828111d503de73785fd09421a5c34c85830c7e14e407b87968a731a642d085a300ce1d9442288591c4e0c7c03580b3031e244448987ff11ca14e433645838942235440985a10615114610286430c6e07c440985a114e900562fe82610eaa06cc10281d703ca079c1078b85002a178427f83b30c6e08f42d08812802b09dc14281b102221cd40f884830bbe00dc00a84fe830f1d5416981e7050a09dc5c285030bc2177c39a41538d0e0e5c2c0857f02121d542b1820300ea038c0a984d308a2061c3e18193869a1eca0c3c1090eaa080c230800d05be0cfc16982cf03ae061c3d6877a830f0c4466b82db05fe18ca0a9c1610ac6081409c819302a621640c3833f069e11c423086f11cdd16062b1805900aa2ea42698581156217842ef81ef08c23984006900f0e6a0b7c12b805e8b0307bc230810909da080c6518261001a17f416f833f043a0c1c188875d09b61dec19d890f0b52305c74243978d0e11a42c5858d0b123ddc12e8083072e16041d681d307110e4e1a68392872f020c1018583054e07840f881b1072e11841efc59d165e1e5a1cbc7c3069a23341cb820f0bfa0ef401b8b6911b622240e98d6307bd160e36d800d08c20d343e187b48b0316242c6858b0eaa2ea46c0457f88da11ec02d457d892211fc397457b8bfa129c2ce8c5903e115e623b89248aef15240f845658b3213022b0c50b07da07822afc2dd18d61082018c03105a5157622a835482ff05fc26044b5887a1d5463e8a9b096a09bc445817f116a0cf41e5837084d7181c64a410f84d6043a2adc30505a5155e3b285408aa70b5c459820e8aa3158c263454d8fe235222a5c1310155151600682de8a831a3c34686288a6b00341484533871202fa297c75512d514ae336852988060d52293c8510cc112d609884b51e1912be03a814500bd119e1928f11162a032415c82bd05b6255a0bfc4af08ce328a09bc17f026d14961aa90dd01e5148619289de8a3b044c401451990aa1464205853a8a370f041c387ae8a33215442d8e0705521fb228ac20303fe1a240a743f186c6029c16841dd84061a2c0ff40a1878a21ec43f87cf03ba1d3204ec5fd0dda2b8a041c09d07e21b44041409d8142027436288d28a1f23f407180e118c20f3465144fd8942393474844fb8e2a10fc38c42838a2600a43c88ca284e326d41418bd6800318ec138897f00021fca03ec02900f913d611583ee81eb180c07a40478092011a030c60300c1037639f80dc81fb03f47d844ef9a1a24ba271c753112505c60c6817087f701641fd44d989aa1f521f1c60507c50ebe02a83ae89af14d42e644d38a6a165a007c535001d004629a8010898714d4261442d8a6a10b2215c5350855109e29a8426826f14d409b40f38abe03ca260c55b01e512fe7b480f2826304c40794127824e03ca25dc57f01e512e62c180f2825304a4079412f825e03ca25ac54b01e512ce2c080f28833106407944af8b8603ca255c5b301e512962d780f2894716b4079447b8afa03ca23bc57b01e511b62bc80f288d315dc0794423884603ca233c5bf01e5105620a80f2884b1094079441d883a03ca22ac98d01e510f625c80f2809712cc0794047808e012a1f5c00507d503f607e8edc8867128448141718b3e05c207cc51f01f10e5e3228ac0801300241cb40978942025a217c28711cd048632181208103110c040442185ba189a0e0c1c107ed041616e8104870b1d1c73d401d803a0e121c5c01d0ff9006e00d838a881b00a46e240a596560292204c32d1f55101616d8e7e87fb134c26c43f585b61c821f8c5270e050a76303829c81730b9c05c43e58b2638621e8c6bb08d104b63de812c836b181c0da439586d20f921bdc1771fcd0de61718b8513d90d562ab80f286971574079433d8ac203ca165c1e305950c6e1718860860b181430380e085f709e4169400d801a35f2091c00d02450b96006863485c300343ab42df801a35aa152c00d1b550a460068d5a85170034411400b801a002a13ec00d15b109ce006837884bb0034453424f801a354a123c00d151508c600690288447))))) (q (q (q (ReplayFast.packedGroup 6 0x341de80d915f504663a1860707c60a947f3837b00ea05d473c88b113e903666288461001a0cdc594409f96da12643218e7d1a8100c600a868717a209741018687002a2f4408486970d320564230800d013e036408c803081b3027c343801502b2080c5e881090d2e1a64230800d0e8e17f424880d90c5e18cc38f864303e20514258804b02e707847748c1916d105160f8845900f217f410281b321720a6c60b863716d60ecc0f0802909010366343801517a2042403c815908c2003424e8145039604d422a8b850366159c0f082df0c3a1674774831112360c3442a8c26813f1a1c00a815904062f4408486970d32118400680d90062124422c815917a2042423087470bfa081404f85ed0bce05cc0f880830c860bf4088852d036618b40f0847920920a6c1be834b11461e520b9c5fd040a05cc0f083ed077a2da40258ef311aa06cc58087f082e7081421e84b10a2e06cc0d882490535027e2cc847f0b6a1e5c08881e1123a340c0f8403182b211843a28203013e00c206cc15902e6118204fc599194606140c18f2505a500c60ac8461001a080c2fe80150d0e00c43e481090d321a5c08c8ca30e1e062c04f872b0c8607c406c84710e8a1d1c101807b030e05140958633036a06bc3d541b58e8a39e416985e901c613440dd4187836207c4230820500be0c3c18882bf025e06cc7488249121d027e084815908c21d143a382030bfa18bc0a2818708e212bc80e809e830f1d1c06c81f10932061a0c5c15908c21d1c19f847101b207c424c8643030f2db473e8ea482331f24084815908c217f408c834304f20a1c23880d903e2126420b41198f9204240ac84610bfa08140c3811903e1061e3a287470932190c316836d03161ccc13a8277030d062e3a28281050a061e16981b5014d00c60ac8461001a005410186870f12042434c8697006205ce0b981f10932190c728811082e717f4102811981b211c408181e116d22a5c60b891f1dd2383c025829b0365040e5c2822703ce06d206cc31718b6247448d8c1716022da40f08119087a3a440d9403182b2118400682030e8e17f41028ca30e1e058408881f100620cc419f879908e2247448d8c1716da083c5b48ef31ab237540f081190d6210f41558122806305643c4810908c200343a28747040600c4322820f01b2075c17f81e912da18cc0d788d5152e2c0448f8c5b08e2017c187831102e604bc74885eb09a206ca06cce7905a617b407180d9090607840d88037020500c63a2874715b618bc316825505420db40fb81c5006105663a287c31c3e30a41a68a6c81ef16e427c85e8813f0abc1674097828e15d203ec4a1066e1e8448d8855012e146200ac61b013e118400a800d00fa173c25285b5030e03da03ec09f04ba118400a807900ee080c00681590bc2061c03e84690b1a162407b8ba90eaa2a6c206407d8406005404f825d08c200340ac85e10bca061c0f885fd02121a5c34c845900f208140d9829b11462df460b818b0942212c1b581e10eaa0e4c2a481b100fa0b7406d8fd28727066c0d28b8519be18fa1b5c59d1b6d062e1028203002a116404f846102121a6434b81b30536305c2b1800d05be09742bf8321096a2dac0f041878406027c230800d02121a5c34c825d002a124422c8563040a1a1c041864303660b7c14d88a3030e11b42bf856303a60c8425a818b1b8607841be80ad093e13320c3c56305be190c03c818702420a84399847d05e30ffc1fb803b0746093616e8cb082b317f408486970d321184248845900ee158c102868702b206cc16f829b182e0bc40f08b6903e2190c0888d0908fa09340c3825782423502126c6430afe27cc126825703820c341cc81310c0e39f2178c56300ee1244230815905be0bf40f882f1087a0c2c3028607116a04c423a833c861710f463e42fd80ee094c06d82c485e3081422c81090d321a5c0d9829b0e220bc448d824900050bc610281090d321a5c0d9829b1a920cc4102824917ae06c214dc90f123a1532124c4a10bfa228c60b884b0a9206944b6415988d2020c07b8d430a16056207bc1f107be078204fc015092201e434381ef0f861eec2de86ff04ba27e439a872f022219141b58059030e09542778389079e10b424040158d0e00542e985cf0ba2027c234858b0b123ddc12e842b010607c407b82490a8e16f2124c1e10b32118411ac203001a326207bc599040616dc01484b108c20a6c39a800d05020a142fe8bd3123a305c31b83b318ea436c0da80e0813f00542e885cf0ba616642b18203040a1a1c0d98249094616dc3aa8029094211847f982fd193e163c11a829b0e6a1ce436d8281050a17f416980db013e053c34982f0813f190c0da809f01ed0bf63438ff308c2080c12e8109001a2f4c16f891b06160a048074249802a17442e985990ac60bf40f784770afe092423042fd840617f40d981e1093e166410286870326118426b800d1cc21cbc43881f10c8609740a786930d2a0bc65958471066e14647a14193840617f40d9849f0b32081434387bb008616f412e810908e21c0434c86970222146468b81f0802b005423087c30ea6064a10ec2f105f9061e02c805509a500561cb80150c3604240f081b30ac6080c0c3846d0afe080c08481870f26151419f8e2b025e328c10e8f0507dd092608487931a2611c419f8e2b025e) (ReplayFast.packedGroup 6 0x2a5c48f81ff052e29fc7798bd30e320cec22f88d880df1184317862d07463bcc19b847118fa3e946738b8480ab005428a81dd00de144c0138109006203c40718305194601542308471066e023a078c7550a0a0b4c28081f9170901be013801503ba04240188461189e1d5428a82030d0e07c4081820f035601bc0d889ed013b036c40f82d280df00540ee8109006207fc14b802708c2313c3aa84ed04061a34347820505ae00dc037833906760274478891d0e322f4c24287db0b5210cc348409d901e305c6b9809d0aad01be01b8ef31a920eec1db891d00de3b140784103806211841bc8755098a044448e8c5b0f2e11c42cc88b518fa2e14081827b1946038c0fd41118eaa131460b811112d901560818c7c804f00540ee8109006211846278755098a080c0ff868d0a2a0cc402a808f1a92247460b802712da0de4088c1d701b3074416d90ac804f11846a489230fd207c40ff8ef30776081410782970356157c0d882d706ba050c0c68026811f00542308c4f040607fc346868f0a2a081434383d50a26352448e891f1246305c47987e905162fa40eb8065041e0a5c4da87190362117424482d71132050c34840658eaa192c1358b850a0a0c1466580e080ab0ecc01883311de61182018c34d1f8100561018687002a00c40a98bd102121a6402a808f012a06cc03280cf8f86033a04ac9750eaa020c2858ded15620f4c27f8f67075a12442f4406588c2003434380150062054c5e880550406042434c808f12ea06c43aa8697012a019460b811120a2081408c88e501b20c5c19b8c5b12461fa45f483b3116a2db410782d7005a08fa08cc911123e1fc43cc40d986aa100c2fe820501b219b4422884304d2068c375882f00ce077c18f82d70059044610180150062054c3438bd1021201543aa8699011e1184006809500ca305c5f483b3077613fc28981f081b3389c29540658d2e1a642fe820511c6243c48e829b00d6316c3cb806508ca2164238866d107e0864260819b1e1a04c204ac46112ea06c408486970d32081404a80d9123a385414d40d9894225d40d887550bfa08144518c171096036455884ff0726328c1e5857681b30814289824903e1025608484610d2e1a641028261012a168c2d0829b0eca228c42c80b31d190256084856705be0d0c25084610eaa08145e98ad1123a246c60b88551fbe14ec703820f1baa0252047cbd10212080c10285990b6e128c230800d17a6247448d8c1710aa01c40d981230942159c703853b012a069482840718b6a1d54041850b1bda13841e9849b153622fa02ac15300aa01c40d9808f08c21f0c790408f83c2020c0f88599046901c6047807108c1023e262805503c21a1c00a8bd1021207bc3e18567032501c60f0849f0d0e00540a98bd1021201542cc82030d2e1a641028793001a2b440d78bd3123a246c5be8b0111c236dc03581f110b21fd424c8643105a223404780710bae044439c857d126d023e0f085fd040a25b453b8b4b034a077c3d8826901322f043e8407183c22f4c48e8b7d1b6e07c4321849900e231a423881eb17a624745be8db705e207c202ac2030d0e0054018815317a2042434b869900aa1f0c230800d01b201c408c808f0365046623881e1010607c41de81190305023e23081e102121a5c34c85fd040a06bc047818796d207c2047c10908c2083c038847103c21a5c34c85fd040a1a1c24c864303160ecc1e083c303820a6c1be83991146061c6a4891b160201ac3fa81b50f62023c3038c40836b127c0cd81450ace131a0c3c47108c2042434b8699040a0ce419d87f10eca242442c8ae7030e3ba40cd81448317081408486990d2e078423081af0c7e07640c58ef2835f2a5c60b891f1c1e0a6a0c5c46106760ce424f81090d3217f4102818710b22dfc3b2418788c20cec0848571063e01ac30e8291122216944728355021e1e9a038c1e10bfa081462d891d1236305c5808b6903e2020c0d9824f00d60aac154807082eb2d2c3b840d988c2078408482050d0e05d404181b3093e048423882df066e03642b88d190782216415582a90ee105d60f081f1077a036423881e1021219141358e231166329430281b30622191c0a240d98c8a316c48e8c170c7e075c7118fbd16de09ac565405584061a1c00a803102a62f4408486970d3203640ba847100aa033c230418585ae00dc1de84a70bfa2da462c88db11ba305c2cf859b111220f43fd821511760a340ed880480ab078410185fd0f26003462d891d182e32945b481f10932190c088809f0bda350473083e300aa06620bac0d917a2080c0218461001a05d40f081f1077a060e2fe86371de60b1c46a833111c20c1c10f835482eb126432181110bda179c730852d0332015412b40d983c22f4406c8471008611840068175077a07c424c81110bda179c730852d1fcd05d60f081090232080a0a2c1310981046623885fd040a18dc77988d5152e305c19c833b11c2247c7078ee905361dbc1aa84c10366210420181510cda08640cd8131083229cc1c440d983c2080c2fe871101b206cc04188b321e607c410781b1077a154c01b811903de129c0a287b50db62da462b88db11ba167c2cd8889107a0f8410a88bb100d05161a6837b0922034a067c753019e1eca08cc461066e3bca06cc1e1040617f4262849f0232314404f846103e2)) (q (ReplayFast.packedGroup 6 0x3894008807519d6017a01fc03f0fee03f41928e330f0a04dc2d88e330fee1e140c083e507420c943c1832d0656013c28f80f902be13ac3a3838505620fc463781ce830303140fd41378b621fdc230804f026e07840ff81f1030231b4025418198da107429281b4826f1d5425885fb190503f601f80fd0b16013c2d8851f0f1e09fc0ff8461053237c434380c7127e012c258820f12ba0782048c7550a1a24e44f490ed01c20f2c04880ab026e140a07ec9df036200fc0f8804f03fe162c2d8878f04fe365423086bf0d7a031c64182bd057207840db82db041e07545ba801310663de45738b19009500fe2c5803f018a14844ef82a70a46256c2388e33029e13ac0fd84530c3607c41808180807f001c0d8861b03fe064c719832b065a00fc28f83e5074203e427581e100960ac407e81f708c2083c62785ee807f06c430d8193043e053c1928471065a38cc0ff820303e200fc0f0818103de1d4c3de8fb1094e113c6ff85d90bda1664775418183c211846278c5b123a305c0ed403f807a087c0a7832508e238cc0ff87550962320c28582b50562082c01f830108c2060419b8053041d087e71984d50d960e9c1f988d709d1064e1138d29029e3b742308c4f03fe001c101819308e20cdc62d8053043d064e0a78edd08c2313c10181ff18ce064c1078ef100a6079e477833111c23304788419385b63ee44d081c30572064c2a184af0022079a115c20b00b5089e76e8461189e07fc00384d5194a21e410781f1180a23c441b8b75036e13642048349160606ac709421f923a083c62a8c451341086649c89e9057908566248ec318c1082625885108403070c0c041fb874222da0fbc74503ed07e63a98c5103ef12c409a863903d3078c1b1418183c61f941688207030209e41a841e7818e012c25983251fd615e43c6819300b6112c1cd8ff906a9076e0068bf483b317d43718ae2838b063c30841b58096139427485d7088e0d520d7c6451795066e10382090ca200f20c9cfbb017d062e20e86828307159c692415582aa1b420bac12902da2604098416d884a182433e4015840200520a9c22b0e0a19fa091d0fd1a56328c22a84ab06a9046621183af1a560272088c6e103fd040e24286e7187e0942061c7050f6d01f6258807d03c102762bf8455011f108c252835480df385c061808a80ab11a40258d4a802b09b443c864b04da0e944828a57069213a45558e88800f1a1c00a851503ba042400381b30b163ec4230878f00de015462782030b16078403e887903e22dac1de8a971de6247c19b897d1dd211c42cc8fa506520d542608415083204bc1818131053a328a03ec26d0af6012a037c687002a14540ee8109000e06cc101858b0f1e0c447d88461189e01bc0f084d503fe083c14b86871f621184102887903e206ac5b583bd1022237454b8ef303621fa448f833906760b5c1af82510eca063c2a0406f8b1601563aa84b10a16320c54d83d3017d009e1e08770800f1a1c00a851503ba042410181ff0d1e009c0f080551d3e118436e85fd0d1a0814037833f08e2001c2b184770b3a01f2003c0070f1d01be34380150a2a0774084820303fe009c74f84610d1a01bc23b878f000e15e423840078dba17f40f0820518b6247448d891f182e093c47088f318360aac15481f11c660e8c249845712da2d2c53b8403000e1f4c336889d106208542448c6503bd01be34380150a2a0774084820303fe1a3c01381e1093e3a7c23086dd0bfa08142ce8ee915a2247448d8c1710aa01bc492847100fa0aac154856902ea1502037c2050ac6163c03e8e0708e2042c7d2830880ab00540378461189e080c013805503ba0424383808f013903c63d8889a813b123c0f0849f0d0e11c4193809d0ac611dc2e9859d1dd2247448d8c1710aa14ec2018f49090102765e48470811f080c2fe801500de1184627802700aa123c0f081ff0d1e07740848515040a1a1c0478c5b123a246c60b824f10aa0aa488c83a308ae2d2c20184150b3a1f62047c2030bfa00540378461004e078424f81ff0d1a1a3c0ee8109040a158c23b859d0a320dba037c0150a2a077474f810880ab009c00a851503ba04240ff868700a9019623b855c80ab07840f8845900ee127c26282030bfa1b7460d83bd11b62a5c62b884d123e166474f84611c22015423b80e70f1e06ec7f38c5b0bd211c42468fa480ab1b742fe83bd18ae306c46d884d09e605b454b891f1aea026453f87f2804f131400a851503ba04241018687004e16d402a88b5011e019463e85b5170a004c0e28633217200940378b5280cb144c032408f8406005428a81dd0212009c02a85b500f201dc3aa808f091e144c12984ff01b62e1421e803b00260fe40ca83a30f7a10b4819408f802a145401385b5040607740848055116a1d5404780131d01023e00a8515004e16d410181dd0212015445a84c50d0e06ac31690b907520094037c44d1da640ca02ac3b308fa0f2c1e6812d08c225340f8846117d2236c44480790eaa1a1c02a820f035601bc0d88d9d06fa0b9431682ff0ab501be3aa809d05d9015616d8412804f080c00a81ff0d1a14540ee81090d0e009c02a806f1e3e0eb41b98c7c80df0ecc0188461189e1d540ff82030a26023c0378747060a0b4c28181d70b320a2c60c8bfe811f0f541d9864b041e11845f48c1711e2) (q (ReplayFast.packedGroup 6 0x32940ad8c0b16060082032c00f012e11840ff81e1009e11c403286e118b6247c49188f30fd2028437086030cbe11c419b82050c1e1dcc202820f052e25740a184fb04861aaa032c46108e20cdc01f81b303c2127c0ff8205000e080c6278de9123a246c48f892311c223cc3f485fd1e5e3014127820f05e602e4652835706b206c47198b7f086204da027c00f033a07840ff8461001e001c027895d00c9013e0ff8c4f000e013c48f88f3180a0196032820e81431adc23b8103008e38ca032c3251949013e661847720ee0cc40a38924808f124c1d18064801f053c01f81b303fe11841028097001e013c28984ed07aa1d5437085f5016e11c462d891d123e315460b88f316822cec1d981d7008e0354250884b136a02840f5829701ca00ec65b871881430aac25086e118b6247460b8b3b1682247c479891b10aa315438e80a0816f1d54289832503f202dc19f8ba30b6a094c27f80db05822e1407482b8814303c405085a3022e381a078c5a108c614ea050c2ab055225fc050828f06ca021c08980fc81ab10f425184fe816f07e405b8343005102de3aa81f9068a0d0c6518253091e0f2c06d82c109020a0c5d68272809f118404b83d5007e013c10281ff0366053c0f08471093e044462d891d1236247c60b88f3016e083c14b871909f617d45a58dd514ee216c24482ab01e102de0ff8c5b123e23cc48e8c1718aa246c0a7820507aa07ac2fa8b3b1696011c53b885b05520aac3b887d3104a225c41881bd03be2af4147865a813306cc0f0849f039d021e27d817880a71dbc3b28691010e0b22027c111007e06cc0f0849f029e07fc10282ef001e013c029859d123a2df460b8b3b169631cc0d283db01323aea03fc7d70ede026c43680d480cb107422b40538f320cc413a404f864a11dc2bc804f04fe19cc094830c809f0c9423b857904fe1afc094806504de33cc2528ca2801f00fc04b800f08c211c4694814f189e06cc0ff8203000e0f5419b8c5b0b0e014c48e891b123e315447088f311921854556871316c6116c0cf813e801f118404b800f0a260c9405b8097001e313c694804f09da0bbc1ea82030f52057c6f48ef300fe247448d891f078a305c47088f310f60a2c3338b631082389a0afc03f044d013e1928097001e144c02780b78d0e24942bc83270ba608d45c2875518fa13fc1ba860c809f28ec52185f7001e025c01f8707189e07e41988343068a155477980291946100c1d9848f0901003e01f8007040611840ff81b3189e053c0f080b7041e003c49285790ac6167411b8ee8801f32b4007804e816f014c0f38d44809f32b40278a85016e06dc0e18abd118e2b9c4be8ee904a902de19280b6809f0c9412d804f07f502de74a804f856e0b9c110400f864a327c23b8aab001e013c05b822081b3225c12e409783fe118437081d908e2316c48e88a3012e00fc06c8b950356057c0f086030d6e06cc12481d10942364c1be90b90cfa10bc0fd85511b2907ee35b860306563dbc171875504f5076606c8097033b180c35b8325124a0bac224415f83fe1b840f886b70366127c63683bd0476040c5ca847106220ee45d381ab066e316c2d381eb1652247448d8c1710a6180431e82f504d225fa04bc03f08c20364140814f0bea07fc23086e1012e00fc0d9827d03e2081406c828508e21e6448e892318aa305c3f48e99157e07ec75a8b4103b21a1c34f81b7033a075c1db82490942212c1558755136a42b43d881b105aa1b4c18a815e850b0c944aa82850af2249411a8c9f0bc2089418684490e8618248299016850b1b843438b711d31071e5c2878f193e16440e38d32812f00fc23080d9012e0a06198833704ea11c204bc03f036607c40f0849f029e09f40ff8461040a1dcc370853117ea3ccc46a869f0d3a2bb460180970995092623b8249083a446213dc2db03a20f6213cc755087a2d9213acced193e0c94233878b04fd09b62558ca284d7049c260417982f21c6212ec0870912184438d406588ee019420e84251f4a016c0a281291c51095e0e881aa80cb2abc032423b8c061adc08c84770206048c20e8fa481b3080c06c8460820711dc3c740d984ae040c11d81ff0dbe00fc2388c5b123a247c60b88f3000e30141078755051630ac0eb83b306f2036212bc10303fe07c40f086df08e2316c7d6891c84ab1664032423b820600fc0ff800708c211c40d9827d029e0cdc7cd89488207040c003846103fe313c11d832508c207c401f8ca5041e301447888ed106e2b9c3cc833106122f5c06481b110e63a52124c4a308ee091e21e83548477080c0ff814f08c2313c003803f036609f44a488c711be2ab41088ae704763c4211ac78f193e16440074227866207e65eb8466828f2c0c3c181f88207040c23081e103e2080c1f683bd028e3a8c77941cf97aa06c20a3c1cf0af1040e01f814f000e080c0f884611a5207840ff81b3001637cc6278103093e37dc12388cf165a2bcc2d381470fce23bc3fc422183fa0324712414588aa051210fc10b0ac908561df84071039082e1998e0083f71a745ef41f982520c22079c41d01e605d60ba812f0df5075633d84fe839f04a458141c589621d4428585b7042906d6251804b1ba60d520c9c2db03f1057e1ab8359026f06340e2405f81e6353c260400f844219e402f800e81fb1cfc29f404f8026) (ReplayFast.packedGroup 6 0x1b4407b858903a6370c49882888027180c13c8c7d170a0d040098965006234aa0dac24509d1050e0c78e6906bd04060a181e68043023c27a802081fb332433240f3868e1d4c6678135043102ee0fd8bd2812303f40da40438202010c393857e80f7012c07981011e0a0c341848957056e0b0c10c401189621d544a08091127202ea004c2dd001e0d1c3a982cf00f63cfc17480eb210a224400481510021091e19089de848b12ec25c88c51b8501be28b80c51b1612c403783a7170d08ce35786031cc60f4475241e387c632cc12641ad88d2012c879418185ba26d43aa8d8901b606b4119417787ae277c12c83230301010e0bb8455008506a624b85e88317128c1234177820208b4714860b1e0a1acc0c5414983ee1d4c392834d0fca3f7c28782ce828f11b42528415069503de25882ba80eb03144ef83d70a460a9c47d814904b206540d48fd700b607a43a2804b032e126416685e900ea3272060c03f0eaa09c45eb80db0a2e431415b802906a205dc70285030a0203040a4807707d2051c07b4001952e00020cdc1f70566147c14c8df103c6070c07c829f0335090e0fb82b30a162ac46f88227056e04fc14f819b03c60794206423d894a09b211dc28304a508de3218cca841308243bb422b960237620dec04b127a0a240de84e8844315b42b586290456088203cc45503863bba03ac07900ea135a104c5670e5106067bb818100b507266f880f881af044c2b483151d79022e28b85b70ea2031457c8d8b0412317404583690b12035c1d582b3155606ac0e4415f83a23ef40ea815f0a6507a629180c513be43cc275814906da0eaa0eac2db03d1038e3a9851f0b6e2be425880e31b9637b47b381d482ab24ac5b2409f8ea60b741eb89df018a072c0ca8ecf026a13a41cf9084805714b424c864307c60b7404f8cb31cfa05546ed802b032a17c211ac2c50a262ac2077c0c502b20f5c4ef82591fad033e07780ce81c3180c3aa8643093236a41e8862f0e660e640e582a104ee038417d4073854e07442028fbd0c661374039423384a62cda0f3d0490bd9053619a8d00823f1abc301867d0e9211540e589650c5e190c85c409d8afe09ac02d40478932190c30186af008e36a41e8809f0c5e0e6402d81cb1d2e115404e811f194605340f34231874e016430186b9046224ac07c42319c26095c319412d809611a40968425083a0d4c7bc86b513d2355c05f422b85561dc20bad0f3014a126428f80f90c1641cc6ff8e2f0e3e05d206ac4450525029628f82988147029405180fd08f633c2051c43d0eaa144c55880d501461bec1e583c912b20382113c1cd03863ddc11542218ad615b431487ed11fd086e53f8ed504a21dba10bc5b70a162ac46e641fd83c22b1c0d8412388da180c35c841d0232048a023c46d0d72011a0fdc59903b107e63aa8f30804300840478ca2802b147c00a41f58ea62d9400741e78d5e1bec39941df879233da0d6c3451d9904ce21b8796812b1d5455880e3068a04cc5c2407780ee16e455880e3035901c625880710129076658088e10eee19942b18528839f158c0e3c755087a128c047835506e2109428480e31eca03820e2c83f026d06fe3aa84b118fa2a6c3028305017e152a0dec4b900b506960078470833f1f0c0e2415d809611a4021c0210202023c0ae400f801e010a08ec00f023901ce00780728113003c044419d801e06fa0cac00f1f09062600782de82f3003c7c34175801e397a0afc00f0cd1056e00782308293003c8364147801e2ea20a1c00f043504260078108827f003c197413797a608f448d8e27054504be3538216825b012c234835481e712ec35980f28257052430a8441048a15ca088c00f021235fc30c41038ade1882080c12919e205d207ec43d0946144c24c85e920921302052c4a3087a25d2051c4a3087a140a04bc355084a051201fc27105fe26d2018c447084d00be0038e9d0405003e0078e9f029e00bc00781ef007e06cc25087bd0c360c042db8fc1156e29bc2d88a930d0e3434018834f08e606640ca85ed0a26158c032cbb103e100be007803f0f7a186c1808e9f0b622a4c0328c9f005e096c6c782b705ba07f4785860d01463142032c00f0c363a7c01f82050366053c2d8820306021a1c052847103de04b436d806503e203f40728d290f7a2a4c3a981e10942125422984930382025c1d98a8281fb003c74f85b10c361ef4549812d06021d4c0778c070e16123c04b8c9f005e321a077c7530b7616f41a68fde81d3234430a40d99f7a074409580a2816f1d4c16d81d1076226d485640a1870e0e2c3b88295062603bc06c40978bce17b429685d88127128457688550992024c7034065894217f4548838d1762184c1558569010a231a02bc38707161ec43f685690c3e381a027c1f50d21008609784ab0981003e30d8097001e013c23081ff00ca1adc301802100ad019610180070dc200841078c0511de23b44708ae71e5e1e6462d821106623c4423840578eaa015c3a48b85038e08cc4b24057883e108436583a312c9013e007809700ca013c050846103fe11c419b86e10f32247c49188f30fd21adc16a8021041e0b5c14b81b10e32107c24180570b1e0e8c13f8d9312ca115c18882b508360d6c84281890201028623081ff000e313c2388c5b123e23cc0108c05041d00863258fbd03a2)))) (q (q (ReplayFast.packedGroup 6 0x15c4348402d8212001c101814f0bea1d8c18e8911121204744728ae7047219945e984350221009e0848261067208f401340238002006c0218007002207840a781b308c20034799801f820a07c200dc109040a000400881e105de053c2fa8461098a06b40d8801b041e01ec88e867105ae080c003800d004616645e9801f123a00b462a812b035d008e0848469001a001c101804b0bea076426088d52092076c7b081f0803f2f4c09b891d108a305c5628066803700440f08001029e118402184690406003408482db033607c45fa906b11a9004600082ef029e1184276801f036200d400d820f002206cc10281090bea12842b3803f02060b5c338911d00ea019434886290da61dbc40a888d0046168c48e891b10962c0442a8e0701ba026c40c80051772103a03ac205021244742fa833b0fe21dbc3b4890f122a1a4443e88a3182e212c18f818f0166052c267809b07d6206201fce150dea247448d8c1710aa03c431b4029840a042419d856709421fc43b7890f121204bc45188510166133429d84cf01010046084814f08c2006c1078671223a00d4000850b096237c4084820509620bbc0a785f508c21d540088203000e003401f856d0ad600a431485a3038900fe0848203029e118444281af121e166460b8f5280530424102856d0ad61a44314876f107e168409b401b806a007c000801b0a1612c46f882270eaa0b6c04a8feb1dee3c1c0cc8f77005206a200dc1eb007e006a032c5d5021100fe289875505b6025477b80f4803704240d985670942053c2fa81f10016019406f8dbd19161a9c35288a30342243c035801a806b04242768001029e17d423084a3087a010c01a8203000e003419d833903b2235448d812517a5007e00084610636145c0c082dd04e2036c5eb8421007e007c01481070a020cc45d182b7032e0ecc0448ef3040500d608484a3087a010c1018007001a009e6a481d9123500060848205029e17d42308471066e0004107911d0ce201d40d8807903c2009c2ce8eb11e72344c48e89230d4a15b460b81710d2229dc3b7402780f2000403a803b041e11c40da814f08c2009c0d9804b08d200d404784990a3e38bc6f88cf11bfe1cb40ba40798212081403a81b1029e1184000820f223a11c40da8337062e17d43aa80910366040c03c85671d22062468989150dea168c3f4823e80f3042423881b50002083c03a8755012213b40d882d7029e11843388337062e17d4051800b025a1a1c0e38563031201e4689412d821238b47324091821208140d882d7029e1184338865f08e20cdc18b85f50a1612c4048812d0312344c58589430dea16642d1890f122a063c62e876f18aa305c3f4812f07660d5c30a81ed0c7504b6102810905ae19c488e8337062e17d42b1856d0ad6138431486d306fa008c48e891b1242248c62a88530fd22b840a681b9047e12b410a822080eb0424000820f08e2053c23082dd0182078403a81b30852009e084820503c2127c2fa8461020619c423881b50cbe009c0c48d1316161bd42d3890f122224243a6824f08d6225415587d705c210441c38366804f042410285f508c2040c0f08671223a15c43488027024f169c2d2876e81830b74060407992861bd40c685a8800304240a7812d000205940d98471036a0b6c03c812703c2009c2cc8151001600f40dd8d3505b6023c1aa84c1084a4124626839d02c208346514151893219440a885630afe062435a829f179d0546328849905b601e40478355098210940648c4d02c2328c3798cf102a20ae20b0c2db02fa0b2c25f4027821208140f085f508c225a479c8d13123a1a9c352857116fa093c3148db105560aa4013412785b60004096814f02ca01e423881b508c213b43aa80a3007a08040e781270ac615fc0c486b5039a0a7c36d86f50dee081c0b685a903ca104c0b08350824f028c251818b038e1304212812719e1073e084814f025a059423881b50146118479c8d130d0e073a0b2c1090366118423883170bea13f42b384a11d220aac15481891a26243c37a86f70b46228c74982e0800304b40d9846108e20c6c0f08109093e039c0f5814f0bea04140f883bd02062dfc0ef85a700020aa40b281fb04562352000c14f0bea21240008e3083f708140a785f510762dcc0b241df9cba25a2096c205021211c40da865f08c20cdc18b814f0bea04b40ef81e10b3a3c6c7588f391a260aa448e891b0d4e158c16d8b7d10a6066c11083b503e1077e16d8242825b11c40da82b308c211a401a82db033500d604881e1098a053c0f880350b3204b436d83dd18b500d60848205066e0c5c4b48f39006a344a048c4690a1602420dac10908c2001c0068f4c80cb01940d940df8366037c0f841af82121184101800d1e8105fe302823682a7012c0da4131818e0d243688e1281eb08ec65140d983de07d426180d881d7036435c8f05194a138c76f848681b307d43a983470c06054c06c8e8301d60b4c79f80f5014d02ae05583470ea6333c11740ab9e0a0c8c118405981ee0c840e982bd069212c42858ab100b21d5455d842b221a077c05f405f9e0a0c24183812922150086025812308d23c1401040258eaa10f41858a9b0c0a0c1409880ab1d2e1b44012852f056212d4137817e804b04840d7802500bd079e357801281ef12c42858df101ed00c62858df100e2) (q (ReplayFast.packedGroup 6 0x5c3bf890f1222242448a8b0118aa305c42588e508d605c415580b50022083c125848b129235640f8837d0ede147c273801d015a044c0c7814a802f042400086f9001e11c40ac800d0362053c0f7800503c2129c00382030e22158c2b6856b0022083c00b81f109162cb447c8c7112920aac1c087dc802f00043e184990a3e37c46ff4011819e0002006c0ef0001001608480010f861be4101800703de16dc09d8471062e00140d987790942159c487891112122454451880f106e23944288159019e343411a820f036207c45f08dbd05ae00dc06b8069015e0dfc006811702ce14f2006c205016a17f402885070dde01740f94005833e0002001c2db0a1a0522000c10908c200040028017002206cc00681e10b3a006c084820509421c445b0820f003e07c41b583bd0a622dfc45588af06760ce407f8002803f04241028b610c06197c2ce85670942183c3888643093232cc1e8823300b61b6c09c86471dd204cc18e891b0526215421c853a801b042400280110366159c00b82ef08c2007c1018007001a17f40998bf10fbe060c2d185a1121e24441988339114623945eb87230cce06c40d382ad015e3a3200fc01703ce000200dc007001a04ca008c005000211840088203001a17f404181f102e60004041801700de12c40184011802e000400284610c061abc5a281f1002207842ce83bd00361b6c036401b83c2180c3608f7700c20cc4022401782120814002800108c211c400b81b30942159c0c48337036a2c2c68986db0dea1bdc3578b61121e24542d1859d0ede083c45188370fd2078406080e1036207c416b803701ae01a4027401788e200042308017066e316c48e891b182e2c0442981b500360784008c0010c061abc5a2850b002201dc37d401788e200140008461001a180c3578b4503e20cdc00b80b103c1005e230800d0db6004600086af01ee074c654860300e2137c6d382bc800b04242308711000a0784008801f0366127c0218203000e00342fe802303e20ef45bf8b690dae3bcc46a88db0b4e0ce45768b0111120f84034806b0ef20c7400b40238212000432180050022007c0218203000e118400685fd0242078c011802506620d0c3cc85550fbe08f448d84030ac607641a5874708aa04a40e58ab2804b3c1418481290192098c02d40238932190c361846d074605fc4b281c112e2051200fc109002200140f0800108c2012c00f80230406001c2fe802503e22da446a8a97123e02ea012c643074a04c40a940238086004200fc01108c205740064011840a042400281e10002183c230871108e20c5c19b8011036606d432f801f0db6316c26d8f4d123a246c2b78571182e2c0442982931b22011c39e8186803f11c400881b500021abc301800503660784230811f0cfa05b43a2841d008e07c485c81df127a25942cc809c802311842388337000a0784000801118b6247448d8c171602214c0da801b8212081418b860f0e22197c30186af168a07c45b4873d161639946c882f702820352008c109040a012c2308471066e0c5c00281e100021b6c00686030d5e2d8433f867d168a083c108841d03e206f41de837d035a11a40d88d9d1106220442984a9043e0be2002c001000a010c0128001037e001623881b504f20006084820508c2053c2fa800105de00440f0801b094e167401181b30ace06bc32f801f041e44743388103007e001448e891b16fa2c0442a8bf100d6381c29d812f009a1dbc44a8169081e0f0427b4005821208142b381e10b3a129c5448eb1019a1da43f8886d121e242412788511c0e14ec04d840f000a206200fc109040a008c0a7801103c2118400d859d0366159c60681f100020bbc2fa801f0c8e3ba4099831d063e247448d86a50e122df41278855102e381c04d811b020a026200fc109029e00440f084610036167401181b30ace06bc32f84a700020bbc2fa86f50dee007c0d8875f0a361c8c3a68817112a024c081891b081e3ac470186a70051007e084801103c2118400d859d029e008c0d98567181a007a011c109040a00440f084610036167400082ef029e17d40118203000e00345e9891b16021d8c0208845026d008e10281e108c2167425382ef029e17d432f8027041e19c40118ee9123a246c4908c17109621545b48dd5169618dc53b81f107b601fc0bb811501a20cec0d8818d1001008e0a781e108c2167425386db005a008c2b18f7706420894186830702160cc429e884f1d6100b601682471eed00b629180c521e613ac09a822d02ee188a013c1e108c2097c1598f7700463ba448e8c1717ea07c408680a480470424016876303c2129c37a86f700461ddc3bd831f004d008e08482050ada15ac3488022805b07842ce890f12122df457387c5014a38440f84023836207842538022804f042410281b103c204bc011c75f0edd006e084801103c20004177814f0bea118400d81b30086080c003800d0046083c88e86710206009c0d785a70b4a00b43b74027821208142b880350dd62114093813680470424230814f0022006c00080430406001c00681e10366127c2fa802303621d7c5bf802d0ede098419c8027047a35243ef855508aa246c2b1840303862c041a58779019238fa016c1090366127c5bf80070406053c2fa886d005a00d4442890f1222228c47280fd180500d608482050ade) (ReplayFast.packedGroup 6 0x7bc00381b30ace00343bb89150fd22444479890f11461d4c1ea800316ca180c202820f180a22a443786db0dc6004c0f084c3002a00640d882d7029a39ac46c4019800a042400186b9000e002c0f7875316ca00340d985670eee24444798603080a083c60286db0026130c454848305ba357c7678ddb210a18ac1b981c0802b0014084800d001607bc00381b30ace1ddc48888f30006180c202820f180a1b6c14b875316ca24543f4867d1d060ddc0538ecf05a60b545db40139a5a1d4c5b285b7097a08a43db82c104a500360008109000e002c001868703ba0034238801301b100360008109000a081400181dd0c061014107829700161d4c5b286a10d461a2c34381ef000e06cc2b384a107aa3d7c48789111212245460b88f310a21fa40068719002a07845a580191baa1fb200cc1090ace1b1c703846507ce103a00ac109040a001438c831703de0f5425e83c705aa06c4710820b06ae1a4404387db08b614ea006c005021208142b384a10db61b8c372867d08061b1c29d816b0a39001e002810900161d4c0018741074a083c14b80150a3e001c01788ef1602003c006400796ca24f4003892a802b0004084868702aa0772005c109000a000c23086e1001606cc00a8f4d08e20064107801b852e301447788ed16022b9c0848205000a1b843cc8bf317e2000c0468e57063e1a443f8821b0f52078413c8202803304240d982db03a23ef46528e7f0172192c6358f07015a032418887430c063bdc4458be1028d00560008109040a001400581b308c21b841ea80030d0e07743518603080a083c14b801103c2127c00a80170ace167477486470a9e246c48f831f10aa23cc29d845b010d005e0918119067e017a00ac109040a001414b846108e2062418b833718b615c401a891f1246208447987e9010e0d5c1ad806303210046000810903ba1a1c13c80130ace0622005c001000a042423086e10006005402a83a5041e002c4ae8c0503c223bc6e580f71602158c49e877d00b211c2005c00102120e9428f868703ba24ac49e81c8800700040848005029e056c34d85f5048207bc00181f1001600441078297002e07842378203003606c416b803701d206dc00c847101e60c447e88779196a058c48786e302de2df40fe4019821200142fa82d7052e1a6c01b80e90372129c6e78317025a3fa400c89151fa20e0437182ab02e20b8200dc1ef001205e40f4401780020424002814f0bea056c0f780030016004410787530d3616dc25b808b08e206c418b8fe905ae19dc0b1400b821200140a781b3001613c2008c001021200140ad88cb05b6000c0bd81f10ea607bc0a785f50d360acc0fb803d07ea3f840eb821703c2129c1de8e3d167a032c46a82cf16020d1c006ce6508e1000e0008109040a00140ad81ef029e17d434d8003041e0a5c00681e1094e005c0d882d7002206cc2b38777017a243c488891518aa228c5be8c1704ca1fa40a18d5515ae014a008c001000a0424001820f002e06c416b803b052e03941ea814f0bea1a6c0ad84c50a3e0044238800f068e006c4878911122a315460b88f30fd2184c48088a91c4210ec1c8401b800a04240a7869b0ef21ddc1888563199e0292008c109000a1a6c6e780110259005e0008109000a08140ad81ef001a07842538003041e053c2fa869b001211c46e78317025a0064487891112123f4415582a918aa23cc4288abd1b1a22a40db843b07ae015c0d9400d800204240028003041e03940ad81ef029e17d434d83c70a2600ec00681b30ace1ddc5d9801192220df44798c97080100360008109000a000c107815b0b6e144c1e38753029e1a6c25b84b11576038c2388ab1069a158c2ac8ca30dba030c101400380020424002815b03de053c2fa869b00060784253800d036200440d9856703061ddc5d9890f12220e1c62a88a316fa305c1328abd17f6355456b81a1015e0b82008c001021200140ad8753000600340ea81b103de078425382db029e17d434d851f03ee37c405280f9044e158c87d8feb1d361ddc791831108e202fc4878911122a0aac1548fd102e20d8460b88f312020b82006c00102120014102815b03de000c0f084a711960b6c0f583d5029e17d434d80e700120acc01c852d08e208240d9813d062e04b400c8911121224546518fd1070e0e3c15582a911e6214410e87e908b2015c42b804905b20282001c8cb05b61d4c1e3800301ea0d3c76640079c863ddc06384ea800b07fc000c00103de1be41018007000a0784008800d0362069408482050366159c25385fd062e1de45f0890f1222242448a80b3015e228c5be884b11ca02140b88acd05521bbc1c182e10426102c335400d8212039c00881b3001a00040f7800503c2129c3e186f9040617f4003800f08e200ac18b81f10ef2243c58080331095004600087c3001a22cc10786f9040603bc0d8871103de020c0f8800503c2003c23881850db60c62006c10900021f0c00680050df2001c0f781b30ace02a40f0814f0022194424c8c8f0b7a003c16d8471062e2f840568e9b057207340ca813f02ae034a008c1ef0366080c003820f034a04241028567094e17f418b877f121e24444848c55182e212c125885108d625244648d590556015a006c109001a06c40a7800103de00140f084a70df2080c2fe80070e22003c0ac8471062e))) (q (ReplayFast.packedGroup 4 0xc23086e1001606cc046800d05de004c0ee82030f52005410782db03a23294783831108621de40ce829b1212305c573896d0f32068c19d810e802b042400080050026077400581b308c21b8400d4013800a003400581b308c2001c0f880030c06004475381e1093e31b45d3801708aa1664721847b012d004600081cb1756088c29b400d800a04241028461000e07c4005808d03661b84001847103120c5c19b8c5b1e9a15bc2b8891d123600443148b7d182e214c0f08db7077a16942d38b290c7a1d9413482f480170004084800508c21b8400381f1001611c400681dd0406004c1078297180a11bc07d88f103c2166460b87550a163d2462e4013800a0004001800703e211840058471001a080c15386e105b607447de8ca51fd601f478380c7069203dc7bb8e1703c20afc2b0806d089e112c2cc810106790036002800703e2000c0fc81e118da0082005c109000a11843708003062e0cdc62d81b512461fa415381b1001a083c16d82670015003648680048017000430182db00e60ff4859400782120014001800b03de1d4c00381b30ace00343bb891111e6004c238800f068e180c202820f180a1b6c0764013800a042400581ef000e06cc2b3800d0eee2444479890f1146000c00982030f72083c2e38fbc8027042400283170016) (q (ReplayFast.packedGroup 3 0x2aa002c109000a002c0f7800703e2000c238800d03663d7c4878911182e23cc00a820318361ee40f080b7041d00560848001000a11c400581ef001a06cc7af890f16fa20dc451856709421d4c00381f100062d94301801303c2130c1de8bfb1b7a13cc056837d01963ef4767820f03560b7414b8631186e06c2009c0010016001c00180b7170a06ac5d5400d821200140058753000e07c4001800d04060a9c00981e102be11bc10740138006002c57c830512a50036000810908e2002c3a9800703e2000c301822f15ca064c0e581e1041e027c0d583bd036218bc318868706fa367479b8882801700140008109040a) (ReplayFast.packedGroup 1 0x18007001607bc002800f03ea00240008011002603aa000c0010006002c002800f0c06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464240 : (runProg 6 (evenMask 217) (s2464240,get4 s2464240 0) p2464240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  intro h32 h44 h48 h51 h52 h58 h59 h61 h64 h90 h91 h112 h115 h122 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2464240 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z993,Z4104,Z993,Z993⟩,Z1851,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3652,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),Z2005,(R Z2750 u125 125)⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,Z1457,Z2218,Z2841⟩,⟨⟨(R u71 Z729 71),(R Z3974 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1696,Z2361,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3470,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4125,Z1035,Z1035⟩,Z1890,Z2571⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1210 u96 96),(R u57 Z2070 57),Z2767⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,(R u90 Z1512 90),(R u112 Z2261 112),Z2891⟩,⟨⟨(R u1 Z800 1),Z3996,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1730,Z2396,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3519,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1071 6),Z4152,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨(R u90 Z459 90),Z3756,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u91 Z1354 91),(R u121 Z2109 121),Z2790⟩,⟨⟨(R u6 Z642 6),Z3926,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1560 u27 27),(R Z2302 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z872,Z4021,Z872,Z872⟩,(R u51 Z1760 51),Z2420,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R u7 Z1968 7),Z2703⟩,⟨⟨(R u91 Z516 91),Z3803,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1409 91),(R Z2164 u122 122),(R u51 Z2811 51)⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1640,(R Z2328 u125 125),Z3096⟩,⟨⟨Z925,Z4044,Z925,Z925⟩,(R (R Z1824 u44 44) u52 52),(R u112 Z2473 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R Z4110 u60 60),Z999,Z999⟩,Z1866,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3658,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R Z2033 u48 48),Z2754⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,(R (R Z1477 u89 89) u125 125),Z2222,(R Z2854 u115 115)⟩,⟨⟨Z739,Z3978,Z739,Z739⟩,Z1704,(R u112 Z2366 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3495,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,Z4130,Z1043,Z1043⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨(R u65 Z412 65),Z3716,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),(R u57 Z2078 57),Z2776⟩,⟨⟨Z616,Z3903,Z616,Z616⟩,Z1517,Z2265,Z2900⟩,⟨⟨(R u65 Z821 65),Z4002,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1741,(R Z2404 u48 48),Z3255⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3531,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1940 70),Z2688⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,(R u91 Z1366 91),(R (R Z2140 u44 44) u58 58),Z2794⟩,⟨⟨(R u6 Z653 6),Z3932,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1575,Z2307,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z878,Z4027,Z878,Z878⟩,Z1774,Z2425,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3617,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1122 7),(R u7 Z1977 7),(R Z2724 u61 61)⟩,⟨⟨Z528,Z3817,Z528,Z528⟩,(R u90 Z1416 90),(R Z2168 u122 122),Z2815⟩,⟨⟨(R u7 Z697 7),Z3958,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u65 Z1670 65),Z2336,(R Z3100 u122 122)⟩,⟨⟨(R Z947 u115 115),Z4078,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1832,(R u112 Z2483 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,(R Z1876 u5 5),Z2547⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1174 32),(R u112 Z2045 112),Z2758⟩,⟨⟨Z586,Z3877,Z586,Z586⟩,Z1481,Z2253,Z2859⟩,⟨⟨(R Z761 u48 48),Z3982,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1715,(R u112 Z2371 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),Z4136,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1905,(R Z2591 u122 122)⟩,⟨⟨Z428,Z3722,Z428,Z428⟩,(R u90 Z1307 90),(R u121 Z2093 121),Z2781⟩,⟨⟨Z625,Z3916,Z625,Z625⟩,Z1534,Z2269,Z2907⟩,⟨⟨(R u65 Z834 65),Z4008,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1745,(R u112 Z2411 112),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3555,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),(R Z4165 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1949 70),Z2692⟩,⟨⟨Z487,Z3783,Z487,Z487⟩,(R u91 (R Z1372 u89 89) 91),Z2145,Z2801⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1584 u96 96),Z2315,(R u121 Z3037 121)⟩,⟨⟨(R u90 Z886 90),Z4031,(R u90 Z886 90),(R u90 Z886 90)⟩,(R Z1796 u115 115),(R u112 Z2463 112),Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3627,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u71 Z1993 71),Z2729⟩,⟨⟨(R Z552 u44 44),Z3828,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1430,(R (R Z2193 u44 44) u59 59),Z2820⟩,⟨⟨Z709,Z3962,Z709,Z709⟩,(R u65 Z1679 65),Z2348,(R Z3104 u122 122)⟩,⟨⟨(R Z975 u52 52),Z4083,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1837,(R u112 Z2487 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3456,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4120 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1190,(R u112 Z2054 112),Z2762⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,Z1490,Z2257,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z786 u96 96),Z3992,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1722,Z2382,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z187,Z3512,Z187,Z187⟩,⟨(R u6 Z1063 6),Z4148,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1915 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z451,Z3739,Z451,Z451⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u121 Z2102 121),Z2785⟩,⟨⟨Z633,Z3920,Z633,Z633⟩,(R u32 Z1543 32),Z2291,Z2911⟩,⟨⟨Z849,Z4012,Z849,Z849⟩,Z1751,(R u112 Z2415 112),Z3291⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1958,(R Z2696 u115 115)⟩,⟨⟨(R u91 Z506 91),Z3789,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R (R Z1399 u26 26) u27 27) u60 60),Z2154,Z2805⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u32 Z1610 32) u64 64),Z2324,Z3085⟩,⟨⟨(R u51 Z902 51),Z4038,(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2468 112),Z3323⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u71 Z2000 71),Z2742⟩,⟨⟨Z557,Z3835,Z557,Z557⟩,(R Z1452 u61 61),Z2198,Z2834⟩,⟨⟨(R u71 Z721 71),Z3970,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1685 65),(R u112 Z2357 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z981,Z4088,Z981,Z981⟩,Z1847,(R u57 Z2496 57),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z994,Z4106,Z994,Z994⟩,Z1852,(R u121 Z2519 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3653,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),Z2011,(R Z2751 u125 125)⟩,⟨⟨Z576,Z3861,Z576,Z576⟩,Z1462,Z2219,Z2846⟩,⟨⟨(R u71 Z730 71),Z3975,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1698,Z2362,Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4127,Z1037,Z1037⟩,Z1892,Z2573⟩,⟨⟨(R u65 Z403 65),Z3710,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1213 u96 96),(R u57 Z2072 57),Z2768⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,(R u90 Z1513 90),(R u112 Z2262 112),Z2892⟩,⟨⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1731,Z2398,Z3242⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3521,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1073 6),Z4158,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1924 6),Z2685⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,(R u91 Z1355 91),Z2112,Z2791⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1571 91),Z2303,(R u121 Z2936 121)⟩,⟨⟨(R u90 Z873 90),Z4022,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u51 Z1763 51),Z2421,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),(R u7 Z1971 7),Z2706⟩,⟨⟨(R u91 Z519 91),Z3805,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1410 91),Z2165,(R u51 Z2812 51)⟩,⟨⟨(R u7 Z688 7),Z3955,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u1 Z1647 1),Z2329,Z3097⟩,⟨⟨(R u91 Z926 91),(R Z4045 u60 60),(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2475 112),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,Z1869,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3660,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R Z2035 u48 48),Z2755⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,(R Z1478 u125 125),(R u112 Z2250 112),(R Z2855 u115 115)⟩,⟨⟨(R u32 Z742 32),Z3979,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1705,(R u112 Z2367 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3496,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,Z4131,Z1045,Z1045⟩,(R Z1902 u69 69),Z2586⟩,⟨⟨(R Z417 u89 89),Z3718,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u57 Z1235 57),(R u57 Z2080 57),Z2778⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,(R u90 Z1525 90),(R u112 Z2266 112),Z2902⟩,⟨⟨(R u65 Z824 65),Z4005,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1742,(R Z2406 u48 48),Z3256⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3539,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1079,(R Z4162 u60 60),Z1079,Z1079⟩,(R u70 Z1941 70),Z2689⟩,⟨⟨Z474,Z3778,Z474,Z474⟩,(R u91 (R Z1369 u89 89) 91),(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨Z656,(R Z3933 u60 60),Z656,Z656⟩,Z1576,Z2309,(R u121 Z3026 121)⟩,⟨⟨(R u90 Z880 90),Z4028,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1777,Z2427,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1124 7),(R u7 Z1978 7),(R Z2725 u61 61)⟩,⟨⟨Z530,Z3823,Z530,Z530⟩,(R u90 Z1417 90),(R Z2169 u122 122),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z701 7),Z3959,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u65 Z1673 65),Z2337,(R Z3101 u122 122)⟩,⟨⟨Z951,Z4079,Z951,Z951⟩,Z1833,(R u112 Z2484 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z4116,Z1013,Z1013⟩,Z1879,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3668,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,(R u112 Z2048 112),Z2759⟩,⟨⟨Z590,Z3878,Z590,Z590⟩,(R u32 Z1483 32),(R u112 Z2254 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u112 Z769 112),Z3987,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1716,Z2372,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4137 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1909 6),(R Z2592 u122 122)⟩,⟨⟨Z434,Z3724,Z434,Z434⟩,(R u90 Z1309 90),(R u121 Z2096 121),Z2782⟩,⟨⟨(R Z627 u69 69),Z3917,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1536 32),Z2273,Z2908⟩,⟨⟨(R u65 Z837 65),(R Z4009 u60 60),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1746,(R u112 Z2412 112),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3557,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),(R Z4166 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨(R Z495 u27 27),Z3784,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 (R Z1374 u89 89) 91),Z2148,Z2802⟩,⟨⟨(R u70 Z668 70),Z3937,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1588 32),Z2317,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u90 Z889 90),Z4034,(R u90 Z889 90),(R u90 Z889 90)⟩,(R Z1798 u115 115),(R u112 Z2464 112),Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3629,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1132,(R u71 Z1994 71),Z2730⟩,⟨⟨(R Z553 u44 44),Z3829,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1433,(R (R Z2194 u44 44) u59 59),Z2821⟩,⟨⟨(R u71 Z714 71),Z3965,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1681 65),(R Z2351 u48 48),Z3158⟩,⟨⟨(R Z976 u52 52),Z4085,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1839,Z2488,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3458,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z4121,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1884,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3691,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1193,Z2060,Z2764⟩,⟨⟨(R Z601 u5 5),Z3882,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1491,Z2258,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z792,Z3993,Z792,Z792⟩,Z1724,Z2393,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3514,Z188,Z188⟩,⟨(R u6 Z1065 6),Z4149,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1918 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u90 Z453 90),Z3746,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u121 Z2104 121),Z2786⟩,⟨⟨(R u6 Z635 6),Z3921,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1544 32),(R Z2297 u61 61),(R u57 Z2926 57)⟩,⟨⟨Z858,Z4013,Z858,Z858⟩,(R u51 Z1752 51),(R u112 Z2416 112),Z3292⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R Z2697 u115 115)⟩,⟨⟨(R u91 Z510 91),Z3791,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 (R u90 Z1403 90) 91),Z2156,Z2806⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u32 Z1611 32) u64 64),(R Z2325 u125 125),Z3086⟩,⟨⟨(R u51 Z905 51),Z4039,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1821 u44 44),(R u112 Z2469 112),Z3325⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),(R u71 Z2002 71),Z2745⟩,⟨⟨Z559,Z3837,Z559,Z559⟩,(R Z1453 u61 61),Z2200,Z2835⟩,⟨⟨(R u71 Z723 71),Z3971,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1687,(R u112 Z2358 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z986,Z4089,Z986,Z986⟩,Z1848,(R u57 Z2497 57),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3405,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z995,Z4108,Z995,Z995⟩,Z1860,(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3654,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),Z2017,(R Z2752 u125 125)⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,Z1468,Z2220,Z2847⟩,⟨⟨(R u71 Z732 71),Z3976,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1699,Z2363,Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3488,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4128,Z1039,Z1039⟩,Z1895,Z2579⟩,⟨⟨(R u65 Z405 65),Z3712,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1214 u96 96),(R u57 Z2074 57),Z2770⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,(R u90 Z1514 90),Z2263,Z2896⟩,⟨⟨(R u1 Z806 1),Z3998,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1733,Z2399,Z3246⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3524,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),(R Z4159 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1925 6),Z2686⟩,⟨⟨(R u90 Z463 90),Z3763,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u91 Z1358 91),Z2117,Z2792⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1572 91),Z2304,(R u121 Z2937 121)⟩,⟨⟨Z875,Z4023,Z875,Z875⟩,Z1768,Z2422,Z3301⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),(R u7 Z1973 7),(R Z2721 u61 61)⟩,⟨⟨Z522,Z3806,Z522,Z522⟩,(R u91 Z1411 91),(R Z2166 u122 122),(R u51 Z2813 51)⟩,⟨⟨(R u7 Z694 7),Z3956,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1653 1),Z2334,Z3098⟩,⟨⟨(R u91 Z929 91),Z4046,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1826,(R u112 Z2477 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,(R Z1874 u5 5),(R Z2537 u115 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1168 32),(R u112 Z2039 112),Z2756⟩,⟨⟨Z583,Z3875,Z583,Z583⟩,(R (R Z1479 u89 89) u125 125),Z2251,(R Z2857 u115 115)⟩,⟨⟨(R u32 Z745 32),Z3980,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1707,(R u112 Z2368 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3498,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4133,Z1048,Z1048⟩,(R Z1903 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z421,Z3719,Z421,Z421⟩,(R (R Z1237 u26 26) u27 27),(R u57 Z2081 57),Z2779⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,(R u90 Z1526 90),(R u112 Z2267 112),Z2903⟩,⟨⟨(R u65 Z828 65),Z4006,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1743,(R u112 Z2409 112),Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3540,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1944 70),Z2690⟩,⟨⟨Z478,Z3780,Z478,Z478⟩,(R u91 (R Z1370 u89 89) 91),(R Z2142 u58 58),Z2797⟩,⟨⟨(R u70 Z661 70),(R Z3934 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1578 91),Z2311,(R u121 Z3028 121)⟩,⟨⟨(R u90 Z882 90),(R Z4029 u60 60),(R u90 Z882 90),(R u90 Z882 90)⟩,Z1783,Z2434,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),(R u71 Z1988 71),(R Z2726 u61 61)⟩,⟨⟨Z548,Z3826,Z548,Z548⟩,Z1421,Z2170,(R u51 Z2818 51)⟩,⟨⟨(R u7 Z704 7),Z3960,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1675 65),Z2339,(R Z3102 u122 122)⟩,⟨⟨Z952,Z4080,Z952,Z952⟩,Z1835,(R u112 Z2485 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,Z1880,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1178 32),Z2049,Z2760⟩,⟨⟨Z593,Z3879,Z593,Z593⟩,(R u32 Z1484 32),(R u112 Z2255 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u112 Z772 112),Z3988,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1720,Z2374,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3509,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨(R Z442 u26 26),Z3733,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u90 Z1312 90),(R u121 Z2098 121),Z2783⟩,⟨⟨(R Z628 u69 69),Z3918,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1537 32),Z2276,Z2909⟩,⟨⟨(R Z840 u89 89),(R Z4010 u60 60),(R Z840 u89 89),(R Z840 u89 89)⟩,Z1748,(R u112 Z2413 112),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3559,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4167,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1951 70),(R Z2694 u115 115)⟩,⟨⟨(R u91 Z503 91),Z3786,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1375,Z2150,Z2803⟩,⟨⟨(R u70 Z670 70),Z3938,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1589 32),Z2320,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,Z1799,(R u112 Z2466 112),Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u71 Z1997 71),Z2736⟩,⟨⟨Z554,Z3830,Z554,Z554⟩,(R Z1450 u61 61),(R (R Z2195 u44 44) u59 59),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1682 65),(R Z2353 u48 48),Z3178⟩,⟨⟨(R Z977 u52 52),Z4086,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1841,(R u57 (R u51 Z2490 51) 57),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3465,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,Z1886,Z2568⟩,⟨⟨Z391,Z3696,Z391,Z391⟩,Z1196,Z2064,Z2765⟩,⟨⟨(R Z602 u5 5),Z3883,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1496 32),Z2259,Z2886⟩,⟨⟨(R u1 Z795 1),Z3994,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1725,Z2394,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3515,Z189,Z189⟩,⟨(R u6 Z1067 6),(R Z4150 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1920 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z454,Z3749,Z454,Z454⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u121 Z2106 121),Z2787⟩,⟨⟨(R u6 Z638 6),Z3922,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1549,(R Z2299 u61 61),(R u57 Z2927 57)⟩,⟨⟨(R Z866 u26 26),Z4014,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u51 Z1754 51),(R u112 Z2418 112),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3593,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R Z2698 u115 115)⟩,⟨⟨(R u91 Z512 91),Z3792,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 (R u90 Z1404 90) 91),Z2158,(R u51 Z2807 51)⟩,⟨⟨(R u70 Z677 70),Z3945,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R u32 Z1612 32) u64 64),(R Z2326 u125 125),Z3087⟩,⟨⟨(R u51 Z911 51),Z4041,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1822 u52 52),(R u112 Z2471 112),Z3327⟩⟩,⟨⟨⟨Z315,Z3645,Z315,Z315⟩,(R u71 Z1148 71),(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨Z564,Z3839,Z564,Z564⟩,(R Z1454 u61 61),Z2209,Z2836⟩,⟨⟨(R u71 Z726 71),Z3972,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,(R u112 Z2359 112),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z990,Z4102,Z990,Z990⟩,Z1849,(R u57 (R u51 Z2499 51) 57),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3410,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z998,Z4109,Z998,Z998⟩,Z1863,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3656,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),Z2023,Z2753⟩,⟨⟨Z578,Z3868,Z578,Z578⟩,(R (R Z1476 u89 89) u125 125),Z2221,(R Z2853 u115 115)⟩,⟨⟨Z735,Z3977,Z735,Z735⟩,Z1701,Z2365,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3491,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z4129 u60 60),Z1041,Z1041⟩,(R Z1900 u69 69),Z2580⟩,⟨⟨(R u65 Z409 65),Z3713,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1215 u96 96),(R u57 Z2076 57),Z2771⟩,⟨⟨Z613,Z3902,Z613,Z613⟩,Z1516,Z2264,Z2897⟩,⟨⟨(R u1 Z809 1),Z4001,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1736,Z2401,Z3247⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3525,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1938 70),Z2687⟩,⟨⟨(R u90 Z466 90),Z3775,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u91 Z1365 91),(R (R Z2138 u44 44) u58 58),Z2793⟩,⟨⟨(R u6 Z651 6),Z3931,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1573 91),Z2306,(R u121 Z2942 121)⟩,⟨⟨(R u90 Z876 90),Z4025,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1773,Z2424,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3616,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,(R u90 Z1415 90),(R Z2167 u122 122),Z2814⟩,⟨⟨(R u7 Z695 7),Z3957,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1661,Z2335,(R Z3099 u122 122)⟩,⟨⟨(R u91 Z935 91),Z4047,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1828,(R u112 Z2482 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,(R u32 Z1172 32),(R u112 Z2042 112),Z2757⟩,⟨⟨Z584,Z3876,Z584,Z584⟩,(R (R Z1480 u89 89) u125 125),Z2252,(R Z2858 u115 115)⟩,⟨⟨(R u32 Z751 32),Z3981,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1710,(R u112 Z2369 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1904 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z425,Z3721,Z425,Z425⟩,(R u90 Z1306 90),(R u57 Z2083 57),Z2780⟩,⟨⟨Z622,Z3915,Z622,Z622⟩,(R Z1531 u96 96),(R u112 Z2268 112),Z2906⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1744,(R u112 Z2410 112),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3543,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4164,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1947 70),Z2691⟩,⟨⟨Z481,Z3782,Z481,Z481⟩,(R u91 (R Z1371 u89 89) 91),(R (R Z2143 u44 44) u58 58),Z2800⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1579 91),Z2313,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,(R Z1795 u115 115),(R u112 Z2462 112),Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3625,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u71 Z1991 71),Z2727⟩,⟨⟨(R Z551 u44 44),Z3827,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1428,(R (R Z2191 u44 44) u59 59),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u65 Z1676 65),Z2346,Z3103⟩,⟨⟨(R Z973 u52 52),Z4081,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1836,(R u112 Z2486 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3446,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z4119,Z1022,Z1022⟩,Z1881,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1181 32),(R u112 Z2051 112),Z2761⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,(R u32 Z1485 32),(R u112 Z2256 112),(R Z2883 u64 64)⟩,⟨⟨(R u112 Z778 112),Z3991,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1721,Z2380,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1914 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u90 Z450 90),Z3735,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u121 Z2100 121),Z2784⟩,⟨⟨(R Z630 u69 69),Z3919,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1538 32),Z2280,Z2910⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,(R u51 Z1749 51),(R u112 Z2414 112),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3581,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1952,(R Z2695 u115 115)⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,(R u32 Z1392 32),Z2152,Z2804⟩,⟨⟨(R u70 Z673 70),Z3940,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u32 Z1609 32) u64 64),(R Z2323 u125 125),Z3083⟩,⟨⟨Z898,Z4037,Z898,Z898⟩,Z1800,(R u112 Z2467 112),Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u71 Z1999 71),Z2738⟩,⟨⟨Z555,Z3833,Z555,Z555⟩,(R Z1451 u61 61),(R Z2196 u59 59),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z720 71),Z3969,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1684 65),(R u112 Z2356 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z978,(R Z4087 u60 60),Z978,Z978⟩,Z1846,(R u57 Z2493 57),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3467,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z4123,Z1034,Z1034⟩,Z1889,Z2570⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R u57 Z2067 57),Z2766⟩,⟨⟨Z607,Z3884,Z607,Z607⟩,(R u32 Z1497 32),(R u112 Z2260 112),Z2890⟩,⟨⟨(R u1 Z798 1),Z3995,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1727,Z2395,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3517,Z190,Z190⟩,⟨(R u6 Z1069 6),Z4151,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1921 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u90 Z457 90),Z3752,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R u90 Z1321 90) u122 122),(R u121 Z2107 121),Z2788⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1550,(R Z2301 u61 61),(R u57 Z2928 57)⟩,⟨⟨(R Z870 u26 26),Z4018,(R Z870 u26 26),(R Z870 u26 26)⟩,(R u51 Z1758 51),Z2419,Z3295⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R u7 Z1967 7),Z2700⟩,⟨⟨Z513,Z3801,Z513,Z513⟩,(R u91 (R u90 Z1405 90) 91),Z2161,Z2808⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u32 Z1613 32) u64 64),(R Z2327 u125 125),Z3095⟩,⟨⟨(R Z919 u27 27),Z4043,(R Z919 u27 27),(R Z919 u27 27)⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2472 112),Z3328⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨Z568,Z3840,Z568,Z568⟩,Z1456,Z2217,Z2840⟩,⟨⟨(R u71 Z727 71),(R Z3973 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1695,Z2360,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z992,Z4103,Z992,Z992⟩,Z1850,(R u57 (R u51 Z2502 51) 57),Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464240 ok2464240)
