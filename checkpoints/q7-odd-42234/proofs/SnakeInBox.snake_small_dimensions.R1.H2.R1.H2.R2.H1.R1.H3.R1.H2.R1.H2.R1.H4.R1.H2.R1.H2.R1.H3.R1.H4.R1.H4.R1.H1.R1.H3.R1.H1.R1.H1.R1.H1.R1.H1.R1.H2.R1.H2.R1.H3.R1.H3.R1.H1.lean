import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 954862087519248530) (lf 119858847760436) (lf 954862087519248530) (lf 954862087519248530)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 486447590205374506)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 279256166205636634) (lf 1744981) (lf 140203773485263)) (node (lf 10773132750418941878306) (lf 69823350956079) (lf 68725718556701) (lf 140754468831452))) (node (node (node (lf 147339658756124) (lf 3342663) (lf 147339658756124) (lf 147339658756124)) (lf 4094009381) (lf 1026937276964839618) (lf 135805726941351)) (node (node (lf 17593863946248) (lf 136351925076026) (lf 17593863946248) (lf 17593863946248)) (lf 1482805) (lf 7315497035) (lf 68726792478821)) (node (lf 10805829787) (lf 846779546229620890) (lf 14967054535) (lf 17248919729)) (node (lf 1026919682631073957) (lf 864796144299262110) (lf 69825364451407) (lf 140204310388927))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 15503843527) (lf 66527500738633)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 8707854109071898132676) (lf 139104127639757)) (node (lf 106113677910169) (lf 68723570810925) (lf 14564270233) (lf 2023603)) (node (lf 126455515504802) (lf 141300197744817) (lf 7181492323) (lf 17249018049))) (node (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 119311039013061) (lf 15638241449)) (node (node (lf 120409073868947) (lf 128657491050586) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 16040714443) (lf 69826438291535)) (node (lf 15235063971) (lf 139101174472877) (lf 122610379350219) (lf 136904835801273)) (node (lf 128105521225897) (lf 3615931174303144902723) (lf 59930162520133) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 117111478853827) (lf 1062977070777794724)) (node (node (lf 2080579607) (lf 128654940913716) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 129206375243971) (lf 130307900334251)) (node (node (lf 14832378013) (lf 139653681234026) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 50583239802948) (lf 9372022478413690945710)) (node (lf 125905424130211) (lf 8523341883) (lf 139103053766869) (lf 1153060608667254972))) (node (node (node (lf 13691617436) (lf 3178833) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 32988906012708) (lf 7315497029) (lf 68726792478765)) (node (lf 10671579287) (lf 35738222026797) (lf 16577716423) (lf 15638077617)) (node (lf 56628003282983) (lf 1144019871287591070) (lf 17114587355) (lf 1153061708850118846))) (node (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 468414498119122952) (lf 15638257893)) (node (node (lf 50031738740763) (lf 139651399532616) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 5302214727) (lf 15906676909)) (node (lf 105563922088088) (lf 106115557187765) (lf 136903762026649) (lf 16712130791)) (node (lf 468396903785332744) (lf 141300197728417) (lf 7181459491) (lf 3195139))) (node (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 128106595131529) (lf 16712016073)) (node (node (lf 981886983818403986) (lf 1884262) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184553) (lf 8781650092566125297862) (lf 16040943847)) (node (lf 12013887651) (lf 7084401006900703232156) (lf 122060556427466) (lf 1121531562716496056)) (node (lf 8560118005452542083208) (lf 13624729795) (lf 486445941139456036) (lf 3293455)))) (node (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 125908377182403) (lf 495453140528414758)) (node (node (lf 10671562903) (lf 105565599039546) (lf 10671562903) (lf 10671562903)) (lf 417811) (lf 129207314800843) (lf 131407411765419)) (node (lf 8117414157133615939732) (lf 103916399583387) (lf 121510599237829) (lf 17248936169)) (node (lf 99517413531813) (lf 8523341855) (lf 139103053717709) (lf 8523726910))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 13490512067) (lf 9076870067985174806694)) (node (node (lf 119307280507017) (lf 126456722931776) (lf 119307280507017) (lf 119307280507017)) (lf 32988905898004) (lf 14832738507) (lf 13429788191944845393964)) (node (lf 14966579351) (lf 68723570860085) (lf 122060287819926) (lf 1153052362329948336)) (node (lf 10847144907794660253730) (lf 35738289143856) (lf 17114587343) (lf 141304359002361))) (node (node (node (lf 12013756563) (lf 116558433779736) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 119310502125765) (lf 16712016103)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 3422871575) (lf 7449731143) (lf 139104127590573)) (node (lf 2885984291) (lf 103916399665325) (lf 52233044189211) (lf 2023655)) (node (lf 101716168335525) (lf 9445602264933595480224) (lf 15369789603) (lf 3350935))) (node (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 8560226109437932765320) (lf 9150634525732254580904)) (node (node (lf 2214830101) (lf 2080894) (lf 2214830101) (lf 2214830101)) (lf 1116998273120764072) (lf 14027432137) (lf 17114718439)) (node (lf 24741763391523) (lf 9298010295745849426076) (lf 122060489179290) (lf 8389492828)) (node (lf 58827831861283) (lf 1613893) (lf 128108474425509) (lf 3277077)))) (node (node (node (node (lf 13423018121) (lf 3350935) (lf 13423018121) (lf 13423018121)) (lf 7315234859) (lf 125908377247941) (lf 128108608643271)) (node (node (lf 18143619768341) (lf 1523770) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 1053962173398221003) (lf 1071986469458493610)) (node (lf 4228112411) (lf 102816351084699) (lf 120960776315076) (lf 17248919785)) (node (lf 810742502202319010) (lf 140200686117039) (lf 1135028616763703452) (lf 141304358953151))) (node (node (node (lf 1543675923) (lf 3244397) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 15503794375) (lf 57731273498665)) (node (node (lf 6789122479188201341064) (lf 139650862661696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995749) (lf 15906513101) (lf 15906726061)) (node (lf 35736342732825) (lf 35738221977629) (lf 14564368585) (lf 811059)) (node (lf 127005338427555) (lf 106115691421881) (lf 6913040483) (lf 17249067201))) (node (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 114912455614601) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 4161060886) (lf 14966989007) (lf 61030076833871)) (node (lf 3615787041520735256611) (lf 139100906021021) (lf 423388948615282714) (lf 136905775456441)) (node (lf 128104984289445) (lf 4765294659) (lf 15772442819) (lf 3244301))) (node (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 1663051) (lf 59930565173291)) (node (node (lf 6241361941) (lf 138553766936676) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 5704933395) (lf 17114718383)) (node (lf 29140078370853) (lf 69823350956091) (lf 51133398294557) (lf 141304224653533)) (node (lf 129204361732267) (lf 55531042021443) (lf 130307766132933) (lf 3195163))))) (node (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 11953868503918762827842) (lf 1062977070778040484)) (node (node (lf 954862087519273109) (lf 1474612) (lf 954862087519273109) (lf 954862087519273109)) (lf 1466419) (lf 120410416455883) (lf 495454789460115498)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 270248416591036442) (lf 51132995625029) (lf 140203773485231)) (node (lf 10773348923201055662114) (lf 69823350956063) (lf 12839352759550854397980) (lf 140754468831420))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 1026937276964864197) (lf 131407143297191)) (node (node (lf 17593863929864) (lf 138550948364346) (lf 17593863929864) (lf 17593863929864)) (lf 33538661834789) (lf 5436448837) (lf 59930565189709)) (node (lf 10805829783) (lf 855786745484361882) (lf 16577716441) (lf 15906513073)) (node (lf 1368103) (lf 1144019871287689390) (lf 69825364451359) (lf 140204310257855))) (node (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 1035941177416278210) (lf 66527500738601)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 1695823) (lf 139104127639725)) (node (lf 106113677893785) (lf 68723570810909) (lf 16711884953) (lf 1859763)) (node (lf 1384489) (lf 141300197744801) (lf 6913024067) (lf 1157564759124410560))) (node (node (node (lf 10182836931263069331474) (lf 102265856147496) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 8781505959783715651750) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 136354072559706) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 14966972615) (lf 69826438291503)) (node (lf 11476983971) (lf 139101174472861) (lf 122610379350171) (lf 1153058410315186392)) (node (lf 6789194545579406164104) (lf 13356277955) (lf 59930162520101) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 125907571876035) (lf 1892455)) (node (node (lf 1252017190694215698) (lf 136351522422836) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3557187603) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 12684861589) (lf 138555109113976) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 50583239802900) (lf 16040960233)) (node (lf 99517413499043) (lf 69823216705583) (lf 121510733455517) (lf 2089087))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 12684992683) (lf 56630151012419) (lf 8781695141208057757862)) (node (node (lf 119307280507029) (lf 119859653066816) (lf 119307280507029) (lf 119307280507029)) (lf 32988906012692) (lf 7315628109) (lf 68726792429645)) (node (lf 12819095707) (lf 68723839311931) (lf 14966907031) (lf 1153052362330144976)) (node (lf 6912548903) (lf 1144019321196232862) (lf 14967070879) (lf 1153061708849987774))) (node (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 468418346611163144) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 119860995244116) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 6375989323) (lf 16980484301)) (node (lf 105563922071704) (lf 106115557187757) (lf 1117012018828214424) (lf 2040055)) (node (lf 468400752277372936) (lf 7121298999747529801888) (lf 15504023779) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 1369121227842879528) (lf 119311039013001) (lf 16712016041)) (node (node (lf 1286173) (lf 1917034) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 184723389923404) (lf 17114718443)) (node (lf 15235113123) (lf 9298023808194401697964) (lf 122060556427418) (lf 1153058409375531192)) (node (lf 8560118009301034123400) (lf 15235342531) (lf 468429893160960036) (lf 3326223)))) (node (node (node (node (lf 145138219417609) (lf 3178801) (lf 145138219417609) (lf 145138219417609)) (lf 3288703019) (lf 117111747322053) (lf 468430992672604198)) (node (node (lf 10671546515) (lf 109963645616186) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 129207314768067) (lf 129207851638955)) (node (lf 4228128799) (lf 105015911276715) (lf 121510599237781) (lf 16040927409)) (node (lf 125905692598437) (lf 106115691405487) (lf 139103053717661) (lf 8523595838))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 127007083520195) (lf 1908841)) (node (node (lf 119309428007063) (lf 128655746220096) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447603) (lf 15906480331) (lf 15906726117)) (node (lf 14966841503) (lf 68723570860077) (lf 135254830153878) (lf 1153052362061512880)) (node (lf 96218610196643) (lf 35738289143840) (lf 17114587295) (lf 17249067261))) (node (node (node (lf 801725406134829203) (lf 119856968712216) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819243183) (lf 128106595147973) (lf 15638257865)) (node (node (lf 120407194837147) (lf 128657088397396) (lf 120407194837147) (lf 120407194837147)) (lf 4161159206) (lf 7449862223) (lf 9298226494919463764140)) (node (lf 3422855203) (lf 103916399665309) (lf 51133398278171) (lf 2039929)) (node (lf 101716705222823) (lf 9445602264933327044768) (lf 15772475619) (lf 3178761))) (node (node (node (lf 117110136283283) (lf 128654135607336) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 4093911069) (lf 126459138850916) (lf 4093911069) (lf 4093911069)) (lf 1116998273120764056) (lf 114912791199944) (lf 16040911055)) (node (lf 29139809902627) (lf 9298023808193998979228) (lf 1810525) (lf 8389492796)) (node (lf 10994520702001000833058) (lf 42336097181763) (lf 130307497681093) (lf 3227927)))) (node (node (node (node (lf 13423149193) (lf 3227973) (lf 13423149193) (lf 13423149193)) (lf 3288703013) (lf 954875284611965122) (lf 128108608643239)) (node (node (lf 13745439023113) (lf 125356808634426) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 1053962173263995074) (lf 1062978719843958954)) (node (lf 6375596059) (lf 855787295844221098) (lf 120960776315028) (lf 15906709713)) (node (lf 1026915284316102818) (lf 140200686117023) (lf 1135028616763637916) (lf 141304358887615))) (node (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 13893165251) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 14832738501) (lf 139104127639781)) (node (lf 1297054836638056472) (lf 68723839311925) (lf 16711885013) (lf 679987)) (node (lf 95668787273890) (lf 141300197744829) (lf 7181475939) (lf 17249050873))) (node (node (node (lf 29139004497941) (lf 128653061865496) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 1785946) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 16040730831) (lf 61030076833839)) (node (lf 11208532131) (lf 106115557138605) (lf 423388948615217178) (lf 141303956185305)) (node (lf 101716168319113) (lf 5033730115) (lf 15772442787) (lf 3260685))) (node (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 6241624093) (lf 139653278580836) (lf 6241624093) (lf 6241624093)) (lf 34638710399003) (lf 6107586627) (lf 140203773485287)) (node (lf 55528357437477) (lf 4362592303) (lf 68725718605901) (lf 141304224653501)) (node (lf 102815948431523) (lf 46734412161093) (lf 130307766132901) (lf 3244315))))) (node (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 11953940561512800755778) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 434227) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 10805813397) (lf 136355146301546) (lf 10805813397) (lf 10805813397)) (lf 279255615845777434) (lf 51132995624981) (lf 140203773452495)) (node (lf 95119098552483) (lf 4228341807) (lf 12839492372788570325020) (lf 140754468700348))) (node (node (node (lf 1679517) (lf 3195211) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 1630279) (lf 135805189808295)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 7315529805) (lf 59930565189677)) (node (lf 12819112095) (lf 1548349) (lf 14967054487) (lf 17248886993)) (node (lf 2751782947) (lf 1144019871287689374) (lf 1576312102422429726) (lf 140203773386943))) (node (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 1646665) (lf 57731139051561)) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 5436465223) (lf 16980484325)) (node (lf 88521290514584) (lf 95507501207548606221221916) (lf 136903762026697) (lf 16510632114)) (node (lf 22542605918217) (lf 106115557171377) (lf 6913024035) (lf 3162371))) (node (node (node (lf 10182981046451145187346) (lf 105564391079976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450033) (lf 114912455598217) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 139652607492186) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 16040714439) (lf 13503516619794991923246)) (node (lf 12013854883) (lf 139100905971885) (lf 121510733373595) (lf 1153058410315186360)) (node (lf 8560118009301034123428) (lf 13624713411) (lf 55531981545509) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 117111747289283) (lf 61029808365607)) (node (node (lf 87421443301523) (lf 138550545711156) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 120410416439491) (lf 131407411962059)) (node (node (lf 14832345237) (lf 139654620758136) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 46734747664404) (lf 17248936173)) (node (lf 125905692565667) (lf 69823216705567) (lf 139103053766861) (lf 69826438225983))) (node (node (node (lf 148439304618014) (lf 3227987) (lf 148439304618014) (lf 148439304618014)) (lf 15906218155) (lf 1468216364308684866) (lf 9076843046387410583718)) (node (node (lf 88520954929289) (lf 1572928) (lf 88520954929289) (lf 88520954929289)) (lf 29140413874196) (lf 14027432139) (lf 68726792429613)) (node (lf 14966579355) (lf 33539064504365) (lf 16577716375) (lf 1153052362330144944)) (node (lf 6912532515) (lf 1581121) (lf 140202699612367) (lf 1153061708313116862))) (node (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 468418346611146760) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 1736788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 7449731147) (lf 16980484269)) (node (lf 1335331) (lf 106115557187741) (lf 1794139) (lf 17114783975)) (node (lf 468400752277356552) (lf 9445602264933595545776) (lf 15772459235) (lf 3227907))) (node (node (node (lf 117108257235091) (lf 1376296) (lf 117108257235091) (lf 117108257235091)) (lf 1369129474381430828) (lf 8560262142083443769540) (lf 15638012073)) (node (node (lf 1946378261) (lf 2031736) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 14027448525) (lf 16040943823)) (node (lf 8338730055520019054755) (lf 9298023808194401697948) (lf 999920078253801626) (lf 2072701)) (node (lf 8560118009301034107016) (lf 15235375299) (lf 486445941139210276) (lf 3178773)))) (node (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 125907840344261) (lf 495453140528185382)) (node (node (lf 86871620378770) (lf 116560715481146) (lf 86871620378770) (lf 86871620378770)) (lf 12550840499) (lf 981897982156300482) (lf 1071986469458690250)) (node (lf 6375612447) (lf 105015911276699) (lf 119311307415701) (lf 17248936145)) (node (lf 125906229469349) (lf 106115691405471) (lf 1135028616763703500) (lf 69826371108926))) (node (node (node (lf 13825851550) (lf 3342687) (lf 13825851550) (lf 13825851550)) (lf 12684992677) (lf 13893181639) (lf 66527500755045)) (node (node (lf 88520954912905) (lf 136352327729216) (lf 88520954912905) (lf 88520954912905)) (lf 101716973740197) (lf 14027432133) (lf 16980484331)) (node (lf 8191210140627843104918) (lf 68723570860061) (lf 135254427353238) (lf 1153051262549885104)) (node (lf 127004935774371) (lf 35738289045536) (lf 1144036915530023070) (lf 17249067257))) (node (node (node (lf 1220629) (lf 1245208) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 110514274869385) (lf 15638257833)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (lf 4161159190) (lf 14027448523) (lf 1957999)) (node (lf 6644080675) (lf 139100906021045) (lf 52232909905947) (lf 141303956300009)) (node (lf 101716168335497) (lf 9445602263833815416992) (lf 15504007363) (lf 3178765))) (node (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 6241394717) (lf 128658162139236) (lf 6241394717) (lf 6241394717)) (lf 1116994424494424216) (lf 6107603027) (lf 16040911023)) (node (lf 55528088969251) (lf 1564735) (lf 51133398294605) (lf 8389361724)) (node (lf 10994736874783114616866) (lf 46734143692867) (lf 130307497681061) (lf 3277079)))) (node (node (node (node (lf 368669) (lf 3342661) (lf 368669) (lf 368669)) (lf 4094042157) (lf 1026932878649893058) (lf 135805726957799)) (node (node (lf 17593863946260) (lf 126456320278586) (lf 17593863946260) (lf 17593863946260)) (lf 12550824083) (lf 1679437) (lf 1071985919098699946)) (node (lf 6375596055) (lf 855787295844221082) (lf 118761551593620) (lf 15906709681)) (node (lf 1026919682362613922) (lf 140200551866543) (lf 1135028616360984732) (lf 141304358756543))) (node (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 127007486173379) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 119860189937736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 15906480325) (lf 130307900350669)) (node (lf 1297071879269629980) (lf 68723839311917) (lf 14564368537) (lf 6577340466)) (node (lf 126455112851618) (lf 106115691389105) (lf 6778806339) (lf 141304224751809))) (node (node (node (lf 46731190542357) (lf 138548666662936) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 119310502125705) (lf 16712016101)) (node (node (lf 120407194820755) (lf 125358956118106) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 13893198023) (lf 69826438324303)) (node (lf 11476967587) (lf 106115557138589) (lf 414381199000682522) (lf 141303956185273)) (node (lf 128105521160357) (lf 6644342851) (lf 8634112179769926238370) (lf 3293453))) (node (node (node (lf 810733705035423890) (lf 109963242962996) (lf 810733705035423890) (lf 810733705035423890)) (lf 12953460909) (lf 58829979639883) (lf 495455339820105802)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 2287666513556575436826) (lf 6107586579) (lf 131407411994831)) (node (lf 55528894308389) (lf 4362592287) (lf 68725718605853) (lf 141304224522429)) (node (lf 129204227498147) (lf 55530505183301) (lf 128108474179749) (lf 3277083))))) (node (node (node (node (node (lf 141841429446674) (lf 3309861) (lf 141841429446674) (lf 141841429446674)) (lf 129205167022243) (lf 112713432342723) (lf 1062975421309026468)) (node (node (lf 1677910035) (lf 126455917625396) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 120410282221763) (lf 131407546245291)) (node (node (lf 12684894365) (lf 138554169589866) (lf 12684894365) (lf 12684894365)) (lf 105016045559987) (lf 46734814781461) (lf 140203773452463)) (node (lf 99517145063587) (lf 4228341791) (lf 121510733455565) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 56629748359235) (lf 9076870068535266394310)) (node (node (lf 84122774184073) (lf 109964048269376) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 6241755205) (lf 68726792478797)) (node (lf 14966595743) (lf 35738222026805) (lf 14564253847) (lf 17248886961)) (node (lf 56627600613411) (lf 9371810785588751483038) (lf 14967070927) (lf 1153061708850118878))) (node (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 7449468971) (lf 468418346611163204) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 138551887888456) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 7449747535) (lf 15906676941)) (node (lf 105563922088092) (lf 95509714830349899919622172) (lf 119311307448473) (lf 17114800375)) (node (lf 468400752277372964) (lf 141300197728441) (lf 7181459523) (lf 3187075))) (node (node (node (lf 10182981059645553156114) (lf 109962437656616) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737416622121) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 1867876) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288604825) (lf 16040845519) (lf 13503584176538449985582)) (node (lf 15235080355) (lf 139100905971869) (lf 122610245001371) (lf 1153058410315055288)) (node (lf 8560081976655523119240) (lf 15235326147) (lf 486445941139456068) (lf 3260687)))) (node (node (node (node (lf 13020446866) (lf 3195179) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 125907840311491) (lf 495453140528414790)) (node (node (lf 10268893331) (lf 139650057355316) (lf 10268893331) (lf 10268893331)) (lf 417827) (lf 129206509461699) (lf 131407411962027)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 50583239688212) (lf 16040960177)) (node (lf 125906229436579) (lf 8523341871) (lf 139103053766813) (lf 8523726942))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 1468229558850879559) (lf 9076870068535266164902)) (node (node (lf 101715094462601) (lf 125357211287616) (lf 101715094462601) (lf 101715094462601)) (lf 270245118056103956) (lf 13758980293) (lf 13429720636300764741676)) (node (lf 12819095703) (lf 33539064504349) (lf 135254830153926) (lf 1071986469257216176)) (node (lf 6912598055) (lf 35738356260913) (lf 140202699612319) (lf 1148553160883421374))) (node (node (node (lf 12013723795) (lf 109961363914776) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276263) (lf 6375989319) (lf 139104127590605)) (node (lf 2617548835) (lf 139101174472891) (lf 52233044189259) (lf 2089207)) (node (lf 97318121824421) (lf 9445602264933595545760) (lf 15369789635) (lf 3293443))) (node (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 6241361947) (lf 2064508) (lf 6241361947) (lf 6241361947)) (lf 864792845361676440) (lf 14027448521) (lf 16040943791)) (node (lf 1351717) (lf 9298023808194401632412) (lf 120960977551514) (lf 68726792364093)) (node (lf 1400875) (lf 1017924579749298371) (lf 128108474425541) (lf 3227925)))) (node (node (node (node (lf 11275534473) (lf 3277117) (lf 11275534473) (lf 11275534473)) (lf 4094009387) (lf 125908377215173) (lf 495452590436827174)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 1053955576194228418) (lf 1071986469458690218)) (node (lf 2080595991) (lf 105015911211163) (lf 121510330671253) (lf 17248936113)) (node (lf 125906229502117) (lf 140200686117051) (lf 995415378645057692) (lf 141304358953183))) (node (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 127007486189767) (lf 57731273498697)) (node (node (lf 119309428007061) (lf 138551351017536) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 14832771277) (lf 15906726093)) (node (lf 35736342749209) (lf 35738221977645) (lf 135254830006422) (lf 811091)) (node (lf 127005338443943) (lf 35738154827808) (lf 1859683) (lf 141304358969537))) (node (node (node (lf 46730922074131) (lf 125354526933016) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 119311039013063) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 3355754518) (lf 14027448519) (lf 69826438324327)) (node (lf 2886000675) (lf 139100906021037) (lf 423388948615282762) (lf 136905775456473)) (node (lf 101716705222821) (lf 1597507) (lf 15504007331) (lf 3195149))) (node (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 12953460911) (lf 8560262142083443753096) (lf 59930565173323)) (node (node (lf 4093878293) (lf 136354743648356) (lf 4093878293) (lf 4093878293)) (lf 1116998273120665752) (lf 5704933443) (lf 17114718415)) (node (lf 55528894275619) (lf 4362592315) (lf 68725718605909) (lf 68726725247036)) (node (lf 102816082665643) (lf 55530236715075) (lf 125909316706469) (lf 3162395)))) (node (node (node (node (lf 630813) (lf 3211591) (lf 630813) (lf 630813)) (lf 7315267629) (lf 1026937276696404162) (lf 135805324288167)) (node (node (lf 13745371906056) (lf 128655343566906) (lf 13745371906056) (lf 13745371906056)) (lf 837768498751226002) (lf 5167996997) (lf 1941613)) (node (lf 6375858207) (lf 855787295844155546) (lf 120960574849172) (lf 17248919761)) (node (lf 1026919682631049378) (lf 140200551866527) (lf 1826911) (lf 140204310388959))) (node (node (node (lf 5570207763) (lf 3162479) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 15503777987) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 1638472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 15906611405) (lf 130307900350637)) (node (lf 106113677910173) (lf 68723839311901) (lf 16711885001) (lf 2023651)) (node (lf 126455515512999) (lf 141300197744825) (lf 6778806307) (lf 17249050817))) (node (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 128106595147913) (lf 15638241481)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 14966972619) (lf 69826438324271)) (node (lf 12013838499) (lf 139101174472885) (lf 423388398255423514) (lf 141303956054201)) (node (lf 128104447385737) (lf 6644359235) (lf 1876069) (lf 3326221))) (node (node (node (lf 954848893111279762) (lf 116560312827956) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953460905) (lf 58829979607107) (lf 495455339820105770)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (lf 279256166205636650) (lf 12470404363979179180050) (lf 131407411994799)) (node (lf 55528894341157) (lf 8523358271) (lf 68725718556749) (lf 139104127525053)) (node (lf 129205167038635) (lf 55531042054213) (lf 130307497435301) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f82590c2870e792c7e1f28496963b042c4f74b1b8f661ed44854b1982160d9c28d853b111520fe423883e962f0a1c1544b158e8e1ed43b14b1386321d12588c38905a92c3e3508770961b1f044db49e38f82278a585c6930ae12bfe29c8afe9613170436b8a869523002c0268a90960f1a4c1914b0580a2038a581c751001610fc04a853696031b5434b4aff8ea2247a57ec28515f705f41564ae18f661bc45704af98886002c00683eb15ef0a7c3a24af582fa2b1a579c1b50c51250e3a8894295e300440e44aef852a28324f9c65f13e52bb63a7852e95d7172c0ca864f0c092ba61bc879095cf1d3c3d34ae58b7617a23f2c7e500592b8e324860095c31d343d34adf8d8a2a3a56ec3890f252b6e0428a8895b30dd416a4ad78e9e1eaa56ac00b01c22a42569c08505a92b461928acf8ae61dd2566c3310ee91e7e3cf8694959702140294ac983560b5a4dcc74b137129ee2dc8a7a958f0a141544a9b884a2a6a560c05515812b1603982ca95870bc403c82f695830fc428e4abf954e1d1255ec17d12f52aee212861295732a64398468f8d1e0c8a55bc54314312ad61ba879295671a7c2f34ab18a7e1da2557c05f055926de3a589b6955b05f41544aab8ba61a52554c2850e792a9e004800b0bb92a961f583e708e12a8e1928774954305f41584a9f85ca030a54ec28505552a6e36a860e95331b543c74a978c8225f254ac2e30ec92a4e3a787449523125c2b84a8f8f661e0a4cbc74f132d2a363d9878095171b5c3074a89851a0b52543c1ab0c212a1636b861095070ff42f34a818b3e15a253fc69f0f0d29f6350877294f706ac3094a7986ee0b5253bc5bb0d4610042f34a758ca21eec3b24a738f761e02538c28d0e7929be1bf82d28f9321243e447d78fae00b2536c28505a91a0e341867f09421202535c6a1124129a636b8a1c94cf016c1554a65864e0eca531c287064e0aa23eac7d50041298602f850a8f8f190452d47c58f8e1f1252fc33b0ee9297602f82aa94b70ffc2f34a59805a1b943f488331085208e423882286db0f94257842086d70db4011836a937f1efc52b89a10d9626fa52bc7850f0629562c989ee94a7013c04a49a186c62682528c4b9096a1802527c6f5037218a2526c963092928862208a20949712ec20d4a498ea2003421f8a478c4e291631686f50375290e25d842094831bd43994a3b946e1b3c3688a3a947f172c3024a3d946e1b343658a3b927e00a451cc3630f0928de3c0878306c224fa51aca35118619144384a358c6e18e44334a338a66115c29b4a31824604bc1e8493f8b1e24fa517c4e109aa1cca516c6f709de1cca515c53d0a6925be37a896e93bf042425f89de9453102c3024a2784f207b2512c1b303d1288e0ad82c494431bcc3134a1f846a00a250ec37f0f21286e2db81a30c5128661728766942f1bac4b24a1586fe1e4a509c73f142306543308602941f1b341b28782941b17343a24a0b832a19842e686b30c05269e16d89a694130a541a482c48fd70b6c13f83ca8fa300b43e887ea940f0cc41804a058e861a5a501c0e10ae1280639d850c93ff0f8c22149fd8dc21e3a4fdc3550f0d27e6070832293ef1b1c01449f58b3e1e4a4f9c4170c0127c6365873493df1b2c4ef49ed8b72183a4f5c5b90c2527a62d887050f4d279e21c862693471ea44d187aa93cb097401a49e385be1d9a4f0c66b0ec9277e366802893bb1d2c4bb49db8cd21d8a30bc6d70c2d276620985188fef211c3fb49d782660ea24eac79309a61e424e9c5a90ad51fe614a831c8fc700b406787e310921fe24e8c2c30c0d273e20c8028939b0cac3ba49cb8b4e27262488570938f103428c49c58da200a24e1c59f0f1d270637887a8937f16443c049bd84fe0f4a4ddc53b0ed126e629d8766936f19443b149b58a7e1d8a4d9c2e90cd626324d8c397124926be335899e935b167c29949ab8b5614da4d4c3550f05269e13f83d4934b0c9c17f49a38b661be401a49a186c200a24c6c74b1319267e1718768933b12fc2cd499b84fe07924ccc7430589265e2d48536932b10a430749938872261a4c8c6bb0f05263e16f898d8f821d924c5c4390c5926262e0873c930f14e429a498586be1e0a4c1c28706620aa24c0c285055925fe25d802892fb0ffc2f5497b8b7217a24bcc4f50e79258e258896292ef14ec29949758c0a180c25e86c9005125ce3028603097a106a4b3c4e512cd25c6103869c92df1bcc01a496d8dd21a724b5c7490e8925a62dd86a10cf9259e130803492cb1d1c3da87a692c712cc3c04961861e15aa4afc1f7063d25761cf895b873a00d24acc5d10e89255e37b87b30f4d25560d681af12332464003495382de181a4a8c74f073e16cc3d7494f821e0c724a6c31d026615aa4a5c0e10ad525261ca831c928f0ffc284494583560b4a4a1c5d30e89250639f86949257001c0bf892a927f1634014493d86b21b0249dc29b12730a7400749378d2e1a7411c8935896600a23ebc7e30f9700843e587d6926706dc13147c58f8a001a498c5d909261a6a497c061125b001c495c0210f8a211c3ea46c18d861b0401449298922249e2d68568924b0a541a4831c92470e243c8492186761dca48fc4390a5d24761ff88be923712341f74919805a1f2442487e2922f1f8c016491587ce0f9434a491380e61472488c0790a39) (ReplayFast.packedGroup 6 0x1a3edc8410fb51f3e42087ce89ff211427f47cd908a1f32402c84510091fce42287f28fdf21143f747e9909220923f3c849101d1f7e423880c89ff20b427f402d8fd200b23edc7e7005900863ef80208fb31f6401047cf8fb60082003c7cf000d1f363e6800692e3176c4b84a5b8b7625e231bc63714b52afe0288abe947b1efc51e4b378b722cda5d2c5cd1749185e2e0861693831d344e04abd8c722af2527c5d7149d25b62e9896c97a7198c5584b8984522e221d2c74b07492f463de8b8a979f0b7c5044b6985b62da24c9c75113252c7e2578b1e979b19943b44bcb821e16745e4c02706e52f1e00a80c0978b12442b44bc389221a6a5e0c5a70ad12efe2208630977b1ad43c14bbb82860f525dcc4e709b21cca5dbc72d09b61cd25daca5109e52ece1c78790976300540614baf832600a2510c7511441279e3a889e6975b24ec5adcb5b001d2eae3a8874481fb03f41e74ba98e9a1ea25d3c4150c112e9635e8695095e18025d1c12d0639277e3c189df0f092e8635b86b900512e7e0ff831a973b110427447e18fc200b25cdc22d04152e661a18774972f093412582d280b7016c1a182aa972b03e415547dd804220cc3ee4b938e6e179a25cc72d09721cca3e4c7c9000d2816502831a9037211440d4b91840a0c6a5c7c325171b01541554b8b869e1e0a5c4c15d033d2e1e00a80b8970b05940b1831a970708a418d4b81824e05125bfc1a305ad2df618f829b0415270e36a89c296f706b42e2861096f31b5c3c74b77840e0c6a5bac4310a692dce14a831a96e30c945b7c16f05512ac63a58ab096db1d2c3b44b6b881618025b4c19514112d9e218852e96cb16a43d74b63824203f40a249e18f8227825b0c6650ec92d7e192877296bb123c1f74b5b81aa0c725acc4150c012d5e191831b020224da4fbc6c913ed2d56146838906012d4e2c4878512ef15ac2b482390202258c01443a5825e04cc4bb43a3874a00bc1d14b4f84b6082a5a5c5930b2200a20edc1dd03b611da59cc025004e0da259bc6350c252cce16482c5021601fa598c89f065622ca58cc4b909e5296e2dc8a5a952b170430849a3851a213e1bb82d28e3719ac54a42b38e962d3c3da89a30e962d3c3da8b3505661be41298b390cd60acc12986f90f6a1d2c5a78b3516721c6c39886b50d3e18cc4ae8375109e2d4c5a58b251632221c46189ef06ce295c52d88d096331ed459a874b169e2d4c4278b3306ea257415986f904a62ce45a5871b0e621ad43198b1910f2218c4f78b5506ce0a0c3c28a57166d2c663da8b350e962d3c5a9884f16660dd44ae82b30df2094c59c8b4b0e361cc43a9828d16aa1ad459889ef14ae043c58c4b5583560dd416942b38e962d3c159803496971974479889b168221ba5a2c1890c052d061468944966f2c9434f877f0d96165c08682cb15f305bc2f442b38f6a1d2c2d987a70daa04bc4bb8a17169e25745998b53166a2be429b842513fe110c1f58745168a2a3c15c82b3167a1d94319866b16821e042b98b250c1e234446f8b3711852d1636a869f0d8a1c2c3b282e316822c9451a860f11a2296c4614b4191e6230447a886f0b8218fc3074b338e962d3c3da85a90f561e9c50b86f9006a04ac097856b0ae214dc2c68b40909f2d4c3a58b4f0f6a2cd4150884f0b521eac3d3895d0df22d2c01a484f8e962d3c3da89a316a62d143a58b4f0f6a2cd44ae8b33109e14ec2a18785151e15cc36288dd119e215c27a8a6096a71d2c5a787b50de22b844db86510f5216cc29089e50c5d2d4627a8508968b1d2c5a787b5168a2d365938b498df20e743d44b458e962d3c3da8b35109e2d143c28a8f0cd612fc2798b4916992d3e2d88956969b0a8401a85b30f562d2e0978af8969309d437c8732968b2ccc29d87b5166a213c54786b50d3e1d2c5a286f115c219443d485210c4e18bc2eb8b4784ba06ea5a2c285146a2d12599c7b5166a213c54786c50d6a1a7c3a589b70ec618cc335870b15ce1ea42d485b10b66295c01a8399050a2ccc5a2cb2516622d0e0be85e8966f13d44a34b33913622bc193828716652cd63a5853f13b5213e59b86f90dee1bac3da874b109e2cd42d4858d0f5600d4095812f0ae214dc5a0c3e9092d2cd6427810f0f6a2cdc37b86f9166a009c3a580350b661eac09789770b2d2cd6427810f166e1be437b82a106d22cd459fc5b300692cf632e8608966b1d2c3da86f70df21eac58dc39b0069213e3a587b5166e0a1454682390d8a1b2c38587630a86213c2d4856b020200a2427c7530eda2c6c37586f1109e23cc46e8b3511e9213e378884f11d12cee1188368966f1ed43a58ae70f5216c42d98b2d166e1d8c29f83a104a62ce639687330d9613ca59bc7b50e961ea457385b10b662cb42d486510cba19a4335871b064a0e8412987310efe1ad458e8b2f050a2cce59988f311ea233c46e8b358b8225e2599caad16632c94435897910d12cbe29d851a8e371c6c27984b70f012cb61cc8034965712dc3984b27806a25742d987aa909f2a3434f86f10dd62c94427863714b5213e1928a5d109d2c6e58d86f90dee1bc45938a8d163a1d3c01a851b0a3e14e42d989ff0f562ca60978536964f1bc415086f90dee23543a78035151a16cc38589ef0f561d8c1ac812f0a7e2be657c8536964b16e42dd88fc964704042b747e1908e)) (q (ReplayFast.packedGroup 6 0x299a65fc1ef0d2d32f6199877304320bfa65dc38d0716245a65cc6ad101d2c461468b10819303244414cb7895a13ca65ac5d3191d32b646d8331050e2b3418085510f2532961988b1702e60a1c1558c4f108e236c17c8bdb159a12ac2be87dd102220ec6568ca518ce1aba659cc9b0c0532c608480c2822f1f3c3fe82d5022e01040674caf8b7218e42f54cad807600fc181873d048a32b22c1c583105f1f3c417483186620a1c5668773172a12ac2c18831189e0082656c67903e932ae24584f29953105c3044ca7882e1462652cb17189e05cc49640c991e203241c48ca390da0a1c198884711ce1dcc17f87910d3e19d40f786d519361a5c475467b8cf607d23fbc28706622b343b98c4f162e321415584ab02e6016428287d50fb21f3439e87f70fbe171c06781f506050326064888299431b544914c9f80ba028a64ec7850f061b4449f4c8f8ca6279a63ac5bf0b7a1f22064c0c911de323c63a88cc9937172c2e68c9991d220d636b88ea8b4b1f4441a85a4991f21b44788a3d115a0de4193884711ce1e443c986c509a60c9c64781150765325e27b84f90f9132562e68602988b172c622843f12e5324e0b18208935b02144d64c918a8210e429a424b8482092c0e34c8f8a9a323a123c2470609323e64282870f061e04192857306020bfc3f18c8d89f201642854c2d85aa2e5c616808a991703142b54c4985d61d2c6244c898a7e11da643c5db03fa1a5a642c287065e01841554c83824e0f42640c011039531e62e586b318f131fe2e686bf0c0d31f6008844c98f7172c63cc6490c0531d617c8a3d0b121e143c0823906d225dc080810b0ade147c26f86b5163d2d4e0be85ec8fc7091c3f149778f0a25dc3c04b238d821e0a0e6c5890f0a1e0411c8b53039a1aec36780290202042c2b7851f07bb137c58f41cd8b121e143c0823916a60734085802912c615bc0258bfc839b08e42c4851b0a3e151425e841d00520f9459140c99106073447788cd11b613d44788c750192142c46d85a30b4223344368c7311ce13d402c83dc9873170c2e2891896e3168c2d08c6718710f76143873d0a1216dc1f883dd187223ac35d899116e2181a61cc5c90f9231e448b40c9919a236c4368c75189e23c41438c3905560cbc0644c39919a236c4368c75189e23c403080c989ea14242ac85570f261e3c064849f099a30e263ac86d189e23c42b985750af21f2c63a85a10b46316c48b88eb18f30e2c63bc6df0f2131d647887930f1e316c1c6838b11d61b7448b4c7389ea0a1c0be873d189e0ab42de85bf00c201643e287d50aea30aa638c6e90c4d31a6362860298b71ad43c04c4f850e313a283c2ad0e6e141c2f54c498a861d9a61ec17d155d0cb627b84f90f89073662488f111de21b446d88e7110605f41438c5b11da190c6138b17115a0cbc1968c2f11d616ec61e8ac10bd216842d1853d0a721a8c42a88bf0fb21f540e68c69047a1f8262dc86d18c6316c4758c2f184e22b262dc6330a760a1c62d886c98df13f43e64c6d8d62008441e4c698b760a1c39e8c6709fa1f340bb81f102b130f60be85bb0bd230f458b4c638a76317e3a5876298b716ec0be8ac098ab191c4604ac18bd62b041564c49989a317c2cf88f111de21b446d88ed110631242d085a311d6315457f8c6911d1315647688bf0c8e318c47485cb0d8a192462a860318b622b2635c6d7124531a631e8c6298cf171c632c4fb0e79318e14385c10e7a13f427d8c610c221b6c3f287cd03e205cc0ac4c618352069c48c4c5f95ba23c262ec53d0a31316e0b78a6298b30de43c94c57962e05bc3014c558b961b145108601176a106439a89a118a709f45a5878898a3181430082370331313e19681790551313629d874b0cba1d8a624c6bb1892312e5a5878098931b442e68783046a08ac30386970d3610442708a4c988f0e246124c458b96192c3a48626988710441f74c418b96180261fc4d709e530f63c9878f0dba1a8c352832f18770e3461cc38b0fad30de3288764986b032c4964c338a9230ca617cc2f0b26164436089a10f0530ce175876698631d1c3d54c2f8f021e141b186c0985b1fcc3f24c2b88021422614c5b90e79309e1938846984b0a341694c2383f21a62610c51d07c614d260fc5b1167d307626c84e308e9306e00783eb0a6930661bb832b07612d5e1038b56982f0ddc1804c1588c2119c3974c1380f60d741634c1187ca15ba0e6c0110399303e4fb80290832181a606c25b04be05b2605c1b90c6130261038ba10d2d301e5d08694980b00cc26f8c038d3a20b41044c0189c6137c1f74a858b822a125facadd17e92fee5fd8bff92121a8447d4bfd825a038a5fdc90917e623ea5fccb2517ef1a842f34bf5942a22425f9c5bb0bcd29ee47d887714f6240a5f8c5db17df0a5c3a24bed8e221c6434a4beb8bb21d125f4c5d50c4d2f9e14b874502c20b125f2c2c7059a0a5c0cd4be381c615ba5edcbdb11312f865ef859b0a312f7e28e810d0a312f7614c874497b71dcc198888297b3089c34b4a4980120a645244bd7804a038a5eac607104b05744124aad82fa260a524c07310930b2416382350335211e1438aac908b124c1f748418a8a20ce3318768905b1a54116869c904b08a40cc4819851a0ddc4a2480f82f625ea406c5d51491008640c8020805b20cc01640079066) (ReplayFast.packedGroup 6 0x19644cf4e018e820c74191810f045600a26ffc2e305ca005a6fec5d10c0d37ee2d580dd0ad537e629d851898df12fc087802889f713ec6374df7811e33fa149c2930e7937d61ab87829be71e143c0835913dd37c636083670f0937be28f85ff059537b632a8deb836e18a2541c6ab150537a61cc87a89bcf1efc13f87349bcb0a5c6f1c299001d37863c889d50226090448b484f916e213c4514ddf8532174c3a08297001e0a5460183e90c4e18c46eec6550375376e010883d0d5d34462f18d109a5334a42b54dd9850a0b4a6ebc10b00f937562338a4a9ba7043c081831e9ba312f420e4dcf8a8e02ea6e6c4af0929372e08080e29b9308a41044dc7820a0f426e2c1090289370e08180e49b83174c3a686309b7f0b1c16582e3033536e63a886308eef0cec3bb492b88020fe44954b8f8f0e2e3c28f480f8b7236ec4078dbd1b7d203e4bd880f1b7136fe6308917038e087c3e54dbd8352092c3084dbb82f636e60ba892c9b6f05dc14482ac8c8b017c322476b8cd61daa6d6c5d30dfe352263ec6fb0f5113160088c7d098a1122322c6451b5936d619f8db38afa1dd26d8c5a30f2536be1e78727079536b60be8afb0e7225f26d5c6d70f2136a61fb85bd0bd5369e1c187d69b4b15a42738694822b1c042d687ae8227044c08a87929b471ebc38887aa9b43017c6c74d9f85161cf26cec5730ee108f6124823d0761366e14884f90e79131626284ea9b33053c1694d9786aa0b2a6cac3f90a11364e2bb87749b231eec4db4d8f89ea15dc2854337866e0aa46c6c21b0761362e29e851c9b1319543144d87899e183a6c2c2050d39360e13083a89b0308141ce83229aff0cec1d84a6586ee29926bec6590ed135ee3c989d50b4935e634f86809aef1d3c6bac7b30f5535ce19d8a5c9ae30a1452e4d6f8e7e1d8a6b6c7c1189135ae02f8afc9ad3325c48b4d67837618c26b2c6dd0fc1157e3c784cd0abd358e3df87829ac30e4416a811d0f25357e3558b531abb129c3b84d5b8076033240bc39101120b521a3c3470f9e205a6acc74b0e89355e16483b905953556266848187b612021a2c7cf102e0d126a9c5af0ad135461a4831a9a9f0ed407983b09a9b15042994d4b86621dca5cbc38f172e1e426a4c2050d2d351e2cf8bf49a8b1b5450e45e18bc21dc22f2c5e50a192b963218ae48bc31cf42f0850895cb05f45724b438c862d0a6a1c133025a0c7a401c32d100606026a0c091028d34fe2de85bf0f8934f60be8cae9a77150c17687669a7306ac0e34d378062110a69ac27f03d934ce06180bf0246051a698c6b50d2934be01983a09a5b0e5c3db87aa9a5710041fc892c9a53137c2b74d27824e051a692c6ad067a1dda691c17f15c91af635f86bd0051348603c82c69a3f009401186d29a3b0d941b3802892ff1e0c3c0836506ce25fa50fc7830f02180c0878a1e9a370d5c1ac8b4b005212f43c04d1981b215ba68bc8b906ee2292121c31d04560c8a0abc24302ae07ca68ac7f9064209645cd4d13832a180a678c5b719e2179a688c739055124ae0bb892a98e3174c6384d0f86821ab43b94d0d8b7e0a2439e4d0b8f9633f2684c73d05aa0b4c2e1808701122552683c2dd141134163a785b10e0a1eba681c129012934062ea8cff8bae003a67ec4cf023e245a4e7c51b0a3a043c4e74cfb802a11ca601c743180533e62098cac99ef16844fe4cf58dd218a2679c53509c627fa678c3f10a3133be20c8ae299db1b143c04ceb8b421e3a674c4f50ab1339e024807c99cb09f43984ce382a208540fa4ce182aa060a66fc45307c610724e2c6cf138933762dd873c96e3172c5b8457587f615d42844ccb9996220a66dc3350ee93366199877299af072c0e4821b04d9335635487728b8b17140d3861099a71464668c3e5199f12bc20e4ccd864a2d52665c0c911e133262b9851a998f105c6564cb380aa147a656c5390a31329629e851a848f162428d40c98192091c43687bb11de1f0445683790f220cc43b9869f184e260c473816f0cba32ca651c4170a39321605f80c1020a051a634c54316d9247e29f891e989f2ff42b74831990a15a23fbc6b30c010e2e1158696848f091c4368c4f0a9a20c44668ca3071a0e2c3fb4c4f994a32b2418c5010a9a20c2533c607108f209434d43f38c92172c63442fb920a16ec47b4247850e091c477886d05f6167c1f988550a7a0e24533875115a614ca1f9c59f108e236c2d085a30712248c1f98a67968223a21f9c8ed050e1d4457f88bf0c8e00446278a67172e0b541698917010a021c0d287cb0a6e1f2421283f3089129fe2ed8744908f025c47682870b1215ac639851f07e2211c4738417117e191c0088449084a0e2416a82d3010a06ac29b875111d1211e423864316a60c9453f42fb85f60322642c12d0add31ce07f804b00f91f8e1c48b40865f0a1c19745518d9a1e1a123c0c911de091c17dccc90f25091e466886d050e03243f188db0b42168c63988e7190a313c17d85750aa21f2c65d8917048e1e425b8c64d13cd0bee27a8287191a1cf428485b716e20fc447586bb0c0e05bc4128b170d361a5c23c86d50aba0bec3c847e3919a15346428cc90f2227543f18327198d1f8e14382ab06020bfc02c811b0fc533261bc8cc78f7e22b2662c6bb0f0d0cbe1978b94998712ac3e54cc182e60ab2533c287065e))) (q (q (ReplayFast.packedGroup 6 0x3e3621c8f8c9f4f1ecc7b74fa581be00d276fc5391dbd3e8e28e8bdf00f93e8613981e29f1300d421d8f889b131bc46c44f9f89261a527cec43f001d3e6e21f86309f33094c3984f978f8a0fd40334c9f8272327a7cac8050fb13e4e37887b90f593e462498efa9f1f110401a4c8b939a0c042b98c8a813f004404f4f8d8cb616627c5c18f05913e2660f85369f0f10d42984f858dde09d43974f83852e003a7c0c4bf0f7a3e041e883cd02120bac014822d16c60c7a7c0c4bf046600a40818dd3063a093c14d86b50415359636f8d649eff19546f34f7d87361ea27bdc075058d3de62bb855c9eef1c9c38c823a9eeb0d741ad80289ee72cbc6fc810b097a00a26bfc56b0ad20364661c48b0051087e19d8d7f0766248452f821f1bc203d46614f718e9614ec2974b9f86ae2e7a7b7ca571ec23daa7b6c5450cd22c527b5c7830f02164468e420d845608327b4c1890c093d9e3de8c2e9ecb061c1624f638f0a1e047b0c6cb1a393d7e37b80348407080c01a4f5d8e0e1ea27adc321025603927acc34d069600a27abc7871eab0d647a9c35700513d463d98f5114ae0d5c5a54f518f6637ca7a7c2c515860b2a7a6c79113aa2962715c2251c5536361108d8c9e970a3c0d28a6e9e930394014812b06ae3d1e0fd831a9e8b0c5c77a4f438dda3d0637780349e7f1bb401a4e7980da39e279ecf3d10de18f44794f3d8c6a190c4384f3b91f2190c43a4f39844a0d126e1c321063604ac6e14f3789ee13e44aa4f3585520ab42f580f709521f62799c63502fe25ec11282a89e6316e431a85e69e5f1ad434c4f2d8b16161c0144f2b80f2042428d4e278b76389a794c235033d3c9e68e87831e4b08dc1654f238b5a3c862d780349e3f1a8431b4f1d897a12fc28f4e0b832a344c30284bd1c153c6e0d588e89e331cfc7784f17846a043c1b74f15847208dc1664f1380ea0b745f249598e861cfc4ac8f118b9e003a787c6c10d2d3c3629785370a820252785c4e11e1315c44cb85691e0f040c75a4f058a663c0e02480949e030e7418d825b0f5d2e8e0998ba29dff05f42f54efd8b0e15ba77dc69b0d2a096c1044ef78d2a3bdc34c4ef98dd6301c34c87a91def176c77ac25904113bce2c6858f1a3a2c8a6f8cdf10f013bc620b8ca70c0218145ef84bf046e00a26bec7491af93bbe0d5863f0c251dae17487c10ed53bb626e83e909293bae006848f04153ba63a486590c51262e32d898a9dcf0a6c0074ee58e0e1eba75ac1291d693b8e2dc87c6888f19041ff84469dc303641904edf886a14ba726c6d71111356e3368e4c8aaf15742ab811b1ab53b7637b87a69db707bc11d4ed984e21cc276bc1a31cb13b56049800e9da704bc0294ed189aa32da767c08d001d3b3666588789d97089c1404ec98d3e18da763c53f1ba13b160da81e89d8708d418d4ec18dae394a266c7930f1e155c12684cd14b12fde2dd8bf69d7f0a3443c4ebd8962125a75dc89b02fa218a75cc5710ad2040c0714eb78046167275ac04d01c53aa63d58ea90f4d3ace466857711b53ac627b8177125d3abe1b685710ad2040c25d859c9d5b042c1b94eab88e611d425a84209d5304bc4b34ea7802a07b2726c01503d5348e12f803481930a840644c458c9631125fcc67317f1306e3528d228c5f1cfc60d462b81fe00a22ccc62f0c5516562ca80250b3103263c580c8988b2dc46224cef8d8e33ba602c4e718092a2e2e08a8a997318e465c49e98e9e27a26f6c6f51bd932463a88c909817175c6054e138bb6384a6e0c6fb1b81310e2e78c429927095c6494dd189ba39322f9c5f31ba137260ae8dc89a0701346814cb399660ab2752c34f0f093a8e14689889d4300240c78b329d3f0dfc74ec1ab1bb13a6e3c38e99864a2b1a74bc29b0e893a562d485689d272c7c2b44e91801201f2747c65d131d3a3632e8b149d170b946344e8980f20b841644b6d8a920bb45b64e878e9a1d12742c37f1bb10876110821d038d3a0e324862882cb05940dd4e8182ca1d1273fc7470f6e30ca73ec055130139ee0ae819a9cf3151c28d4e77840e1a5a73ac079059539ce170854700f22ec2738c295152539be19d8ac6876f0ecc1db823f04d539b637587b9072e1ea25c9cb930a1139ae00684209cd30a1416b4e67867a1dca732c5bf029e17a2731c6e30f22092472c4e61801601f272fcc49012939763e08b349cb708741354e598b72184272bc6a10b7629f472ac5e9064a05bc1624e538b72394631c8a869c9f1ad43c34e4d87d2110a725c53d0a65392607a83b29c8f0cec54e4e458012038a721c3750f21390619f8e3f8b021dd21fdc57f07f6142271ec64b0ec910162f084049c77063c1654e3987021b8c3c84e3786561dca71ac07f059538ce19e83b09c6305bc4bd4e2f892615a253cc28d14f1280652e805f140138b61f584429c57087c1d84e2981c20c82041c0b70105389e35085e89c4b15dc3b84e2387ce1082710c0e10add387e1f3841c9ba30f9c6e84cc185123302317c73f0c5d387603c851a9c3717ac39c82ac9c3309fc3964e1786aa2dca63ec74d18f9333e48a8cce9c2b2294584889e9c27081c34d4e0b85920b140858e0a9c230a541628e0f86a20d4c0144e0d852e174416482c50c06181408584bd1c1708e40144e09873a08143818e078f5e1cfc34b4e05840a0c6c13086969c07) (ReplayFast.packedGroup 6 0x418e66588a4a0b722cc6d588b09a5f15ac2b4812b1a5e2c7a51bc7450ad615a40288ae488d32f0482384691f8e03845728569146e401e1c98feb8b4e00d251bc46917823f1c0708ae506161e1c18a9047146e0ea46c1803304a6003c1f3900b1ab23fea51bc39d146d2b961f2800e88d311a48238ae50f0e3f1c3c08bd70776091c2338cd120b615a275dcebb10f13936726888695cb41947f58469208e0dd41f88633075600cc130825d04a6401c80590010e621f0483184670a2a148429e8ae500321d0c6dc867103c6409e0b79026a0c7411c83150659fd60e8a831c51b17ae3f1a803c0331d252b96233837507e218cc805873120021d6c1dd82c715ca1954804900702de078c29e801895cb332c44f889b1146228443188790d422b92830c90720bf1b5c4805035a0161cc43ad87c29fd716a47f5503385c20b1a805c463096a13ca7f5c4691f8e04ac5eb8569095e0f9481a446988d20db48198feb0f021e7480590210f7e0ea282ec19d04753bfe47d89090b763bfa819d00b20ba0dd41f8863320660db42b4505d86da408451b500b88d20db45e0826107260e74129856f01c20c2c18a800f0f0e402a82cc79311e1402e1f390530e621f0c3aac7550e8911a6234836d20420eac1b68a37924e00d2234c469201628dc1dd8786a0a31efc398500b86da15a4234900b0745403e6e58786a0171e743c0446986da15bc234856897af012c80b4469805e2f5c234846704a609848298be306ea1cc43ce86530cda19a4592900b20b640041e183bb20b214d43a090511ff2332c8078878a0b3013482c8d02a0b71e741d15059a02e030a5ffc8fb11b22324487890317fe18da82bc8a3111a22dc82acc2710e92f5e20f842300162f5a829c463096a108a828cb2506ea0fc4319867108c64004162902582de4092821c25304c23dd41dd9041896a1cc281dc025004e0dba5f1c45307c6107a5e0cbc1208e00d45f1903b2082410a81dc5d10bfa40ea827c8af06762212826c8fb111e21dc4818bff157941260c5823aa0872f8c7e3830b0f0e2f0458f85690b3e411c01a839d207f0dd41f88c0b8c6640c25f1cbc117c6411c01a825904c240fc2e885fd082e106434b9043163e15a44f2803504b217440b6874104c21484605828306ea41242cf866120971e4c814504984a609843ce84f30e61411e0999045825615aa821c0090a36405c7e3503fa07e41062ed902aa07f00bc5f1800d00123f1c0719017004a40d680e841c97c72f040068be3206a17442fe903b006a037c099856d163e122c81ec65f083540ee14d825d207308040b65037873e00d281acbe317820fc41b68569026600d41ce903720691e5659285eb20061e5281bc787061615ba81ac63306ea384c819c59f20631e4c804502f91f63fb4484502391e636ac47a4be3a046197c5f1502d825e14c2815c26104b21a5a814c877128a240a5f1c00d08420db4810802517c5409e59290258bd64092805d00b1219409680388faa047003420d8025095e2f8c810c133025615b25f1c00917c5403e06488a310c6226c807889ea03f062c014501781fe038a5e0c031178200cc80b83aaa037332c4515017a02e2f0401880090b5a15a4694848309ba038c07f901b203b119c28d4a07850e281a80dc00d083a174480d851a9d031d347408630a037265c549853d14a5405e5e080330062003480b848309ba137c20d846715da0eaa80ccf1b10d9405e5e080330062249c1d5501588ce114c2974ff38b5a15b25e0c033053634a418b8bc10ba217f433086491fe12f060068ff30cd210742578bc0a02700cc01883a8a0232c94802c5eb17f222240be88729fe7169c7f95001877e0ef43984d2185ba34827f9cff31a520c2c8008317001a18cc2b4848309ba124420e84670ca619b4802500f8d422d0a802c00d083a1e1c14d83f1200940363c8900317f222cc10f8888a01724146d588fea0132fec4875005964a00cc018800906ea3b7c298851b0e7e02540df807902da3fe40b79004a00f2c94802c7910bd6400e47a86d711e5400600685ad124e120c26e841d08ce2bb27f9c5a72002003432f841b095e192433085fd0ba20a6c0198ff30ad940061b68bc09dff3bfc4474fff80663fc27fccff9121d3bfe43b8eff11f53ff61408ffb8f861cc27fcc90d10ee23ec5ff8b43111d3fde47c890110ea34f44464ff58bae25aa7f9c3171fe306fc0b64b25964a23d42e088f29fdf0b1416582e100fd3fb62dd85ea8c3f187c3a24feb8ada0c2c3c34fe98f321d127f3c35900513f962308fe3896a106a684c7510a6930e6684873d071e30e27f0c0d90ad63f7e2d580349fbb00a42458c069fb70a5434b86b717423b867078ee09fb3030c5e6801a9faf18d472c4fd5870a0e1c48b4fd3832a0b6c1664fd18b9614d429984e31c593f3e0d486db0c213f3613f865503d53f2e1ff8a771d6325f4646850f1d6214226cbc2951b2d3f26141828d05960d544524fc79a522c7c2b74fc59bca0b2a5c6cb8d0a3d3f0e398872b049e089c33082809f83101c23884ad07dd3dee0148f751ef53b160c38ec49f7f12ec7ba4fbd8cc2382a7ddc6fb0f5d3ee66f287449f6f1d0c1644fb58b96193c7d9c18912e53ec629e8e1c9f5f14f47d580790a3612ec5a58d1d1f5b06441664fab80f2362a7d4c5cb0c9e18a261ac0c71869)) (q (ReplayFast.packedGroup 6 0x37543e190111a6f40b469b83a8a02300cc8058f98978711a46ab858920423cb428b8dd5074e12ec1ba83f10c66337c20e865321320e4c1ca834b04fa427c7fb901103fe2f0c82e5011964a3fe48089022a13f3cb41a582951cf2348411483210ac642766818530a13311a425d841d08c6337c8108d570b1237543e18f992059425614d819ca10f1d0c2ed9090a097124401a502d875204bc0998530a043408433083a708d237546ab839f204217bc20b801b072e162c0a38517097617f473c82f101861d3c2d48a9314a614ca810c4691baa12ec800ccdf1fb316a45764e79852a40826abc469180b425c5214795927e0d5c64e430786260c1c11d43c18b520f021d3c4690f2a17bc1d3902b1aae003451d8c05026600d26abce79074e1e542f7902b1aae04cc1d54dd58a2237526abce79074e1e542f7902b0bfa11a41ba83f10c663f6420b85170a220e8c83d83ab025e04946ab90010c9e110c29850018036332c05d886310f2224c4258285128a0044224889d084a34226abcde30e82355a7ecca4b1baa114c81683aa9cf30e9c3ca85ef08d239e42b087a50d29378e3a28bf11bc539e61d387950bde40ac234874f0e8a28ec1e085111e5a14cc097804f1786003a51dc00b092639e21e0ca4b1baa114c57643a794761e54843813308d217f425d83c114763f643ca8375074e198484e43a788d21e541d384110976421c2ce810f021a04cc2d3803504c2402c51d85fd059a40041d14fd98f2a0e9c1f190870bde04cc3a885a713ca00d41308630874f421c23487950bde426420b85170a2228ec1d3864b02661d2c2d38745088614d452983a305d631241e18fd8874f28ec84a84692132162428b8795210e17f425d85a7201604cc1ba8661074e42748258f831aad42563248794947716a484343c1927e0e8c1d58a3b13420f0412c823aa10f11a48439094a137043408782caa0f700c483d5095a13611a484c85170f2a17f425d83750cc2192484e83a32096355c5e0829721294276665889f113a36ac452509b88d21e542f790991c4614442c584170c922bb46e88a93160a15c284cc79508d2425e32f8a4aa12b2b942b84bc383fa00d42ed8bc2a1270cc4195887aa123014c0074b41914624045a08874a08f226c4e688aea07f12ec823479588d212ec66f87950e9e16a42978467207d1e563ca8469212204cc2b08a37075542463ca84690976337c81f84670a5e14c439f812f211b40ac1d5503f8976108c668858b0a22422a667cf75058d1e56846859f199e11a43ca8589207d423e66f865312de387c6dc43a7874e1f0c7ccc2611f31411e66890470839423623487950976337c2c58511199e422c2988b1f025e41ea845c5311d6a15c2667c5a9199d42262db86311649333e2348ccf210f002c1f28e78999f1e5471184691e5a12ec20e8463199e421c1d087b90dee3392843c0351c4700c40958b1f0ae1333e234879508c6162c019802f04c2094c58f857101c6333c3298abe999f1e64398479588d212ec1f8836d17c6414c5218e2300162f0466787950ae141ee01983aaa05f1ef46244795a0f604cc49f8795006a0e9c273827d20a11e5649f86330b3e098412e8db904a609641ba83a3134208ec0b78795205d41ee006800b0f3a1e8c3c18d1d15ed333e2348a4306da0fc4667907b1817167c1ba8c0aa0f711a41b68a43208f002c73ccbc10ae1333e0058bc10b5215c25e0c1030256038a234cbc108d2333c73c85ef0bfa40ac83d8411208e421c83a800ea10f35fc2b581ff06161a5c83ec713047541ee2348e790bde40ac6678bc120f604cc83a907d2107102c007507da0f604cc66784691cf217bc8159071210541ee73c907b0ad1408670782ca9cf340848238ccf210e39e483a8469178241f4204800ea0fb411c66890829cf340848238ccf08d22f04130902b20fa41fc39f8cd108ce114c73c851b1e06261a843cbc108d2333c4a58e2f001d42163758696a043333c2348bc106da4084710856920fa420e83f908189ce00d283fc699062e15ba83ec261122a003a667cccf208e11a42f7902b0756411c2348ccf0bde40ac5e0907d180a1e743d28697201608241138730a0fb40ac5e2cbc50069419e8389067083541ee32f9070999f333c82383ab08d2411c6679079925200d2839c5690ad633445eb901c999f2f04234907304c240ac51b8915199e1cfc007846708a6146c0248986a0ef17ac44d8add11f541ce1b69021146e00d42b48c0509ce388c0138ef6a0cf009c77d4a3784c2308c77b4469978211a42fe8a3720ee419c839906b20ea2b94007840f0ade0c5c18580d9005209f411d5073a0e6419c1d45077806609641298b1f1c4215bc007830b01b2103c8345075806a137c71050738b5241ae4a58ae50ad1412e7ba8ac585322b12821c90712022c2443a4d2f8a6e14bc2a18d02946f41ac83383ab00662c7c69784690bfa0dd451b87410ad215bc5eb8d57209528de835846917820dd451b90432097167c33086492096332c1428878a08741ac83383ab00662c7c1308d2f08d217f4821907320164002839c2cd17ae15ba51bc5ef146d385644e8e1510c541c625783e5083541be75a856ca0d711a45e085ef0e9e41aa836cf75059541ae2d48a369a5f34bc1d15069847600a2697c5a91a5d419e0188b1f2041419614383270601) (q (ReplayFast.packedGroup 6 0x435e34a825b0d354356491889aa1a32b7444e50cf8e06308a864c2ab1109430e0c2816ca16f373c05f82e7028d42d638181f90d2d429606e800e9f771d347dd50778f5e186c2b4501183220b1275fc2c703ba0b2a657d0111f8e305c28d461b89c22c7a123c22b0595049e30d8127214a2a34123902d0cda12bc20f90b30ade20c43c389bf0b3e03141928f430d3207bc5fa88a511721a36146837705f9091e30d90b708a6119c09390a518b628f43c387110d1a104c1238d1d02160da4643822b21923c3a521c37f11211a3685290ce824f186c1d383f11d7e1a3483b84bb1baa290c28b8f2d19be1074816827d0ca632bc7ba90b521861c441e88a31024e14c2861ccaf2182321c00782990126014a85ac4bb1eea290c796827d0c360e9c85a871107a20f3416e8dc4a16b12ec20e8a431e5a145c64390b50922158486386970e7e405285acc230d32300c6e4906ca0ef1a3475f861b07e241dc418848b06da334481684670ca642d43898691195e146c824c07b00e63dd40149049001d42d630d9077106233443298467091640b41b68ebf07e2146c8618caea0ef1a3475f861b07e218cc85a902d0cda09fc0128027095e107c859856f217a167c0628bfd0a3600247a18efb0d3216dc0f78c930a7a006483b816f03c60b6c55f90d121a72b7444c50d1914a243c44790cd86620c0a864c73f209714d481ac049001d3aee28d90bd092243246f1c5db04061a5a346cebf0c360fc481a84bb1486145c796841d205a118c329904b005e3aec36a90cd0aca1a343488caf1bc63fc43a0800f00a6212404682f69fe30a5c0c58ff0a19b434400780dd0ae2167c09890cd0532014a868c5db03fa1a6a75dd04b0f8643043988227045e08c434b8743210e0b2c0428ebb1681412e3e18f430e62089c138904b0d3140d675f861b21a240b43368025004e12bc20f90b30ade42f44188bfd00123d0c34c82090a3600cc13a9034a12b20c4245802f218215ac0988053212a3ff2860c0d301ba4302868c61b216e114c23390b510620db428d85ab0ad603fc75a8530a16b186c7a190b4a19706ac7eb50b58c3642dc329845308ce0e9c86784130a3642f424890cb0bb61a4c85a8035037a00a41388262a19f10841b680250ade1a5475a873f0a694336665878f114932be6658caea1971a5c10190c9a18a431e0fc8034a18b01c401450c380f601cc860d095005142f62b48c170add42de66886710dd22aaa75dcabf216e32be44d88631d7632bc44e50b785aa0ddc4578865155a21ea84acc87001d3afe84a8ebea16b0094210851b00e301c40074ebf8b5242ca55fc2851d7d186e85b90a5216a186c23390bd0842009c1b6856f004a2ff4004820f0ca619b41d381bd025a169c01a87810e222afa85fc8fb114a240c43b88d9051a06ac39e85eb09ee29ec72c82d302ea1f242688fd4a17b3f1c1238c17825a2f5a30dd0b7214a42d42cf861b19a2107c2b78787137e03141928bf5114a22e41468c16a0bf2fe482f878ea16f42dc30d90bb8b3e0fc45fbc633201240c45fb90b98712228a5fbc38917ed42de30d90b30ca619b4859863307e2402422984670a6202145888e1497ef226c5fb889ea16b15a4808836ca167334420e84bb0ad142c64518379116d42be36b8ae8a15b227c1bc88b2a1570bdc16350a982fa2232852c5891485186e30d909588ce114c7ec507384ee1cc25a0c8a3116e0ddc5a050118ad241cc0188b1e957f1c9c131461b874e186c668841d083e19c401284b509763bf44938d530ad2038c01a86f904ea1cc43cb8abe8c37194c3a686f119a2107420f87a90f5e00940138efd0e4e16bc2d680e3160a002401a820f04c6186c3a24bc386ee22ba598d0470eea2c3c59843a7978619741d3446985be0b1a1d3c46921523cb41d38bc3212a0f9c8528e2307c64094335825320221d54183d007060d42a65e184690976428e3348422a12b2f0c23484bb181540967f58f70a00f0a5484a4c0b8cba19a420e479ba04a1e6c2744bc397860e9c8528e23181617f42349007127e0d5c84f8a3d151e0ea284fc25904a608ea803cc0b08d212ec1d38bc307ca0f8c8528e230822427c2ce80d90ae2401c851509f873a427c01a84d9214f15c4081859ca14b0f9c1f2869b2056245418b8571210304cc840508f8ea214ba812c39d0b5a00d2605cbc307ce0f941d3846918163cb48508bc3181610242348f2d0a220f8c1f283a707e218cc7118fd9211e19c413d90a51e5a0d2c1c98375164a3fac2b88317204a08ea852c46918162f0c1f185110b12388c7ec90a2a11f11a46058589074e2f0c1f185111c463f6400684bb0caa428c1c981bb211d428e3e190110751409e4578a5f1109302e5e183e707ca0e9c2348c0b127e409c850c1ff0d35409e60583a708d224fc25d84230ca6414c5e183e307ca0fc47118a3d06ae427c31983a906ea096412990270475302e6058eae9e7f13a401a4c0b874e2f0c1f283e320a6427c1f383f10266302c8158f3f1229427e1ce839f006a16b437b84e8978711a425d8bc3205b1984336841c9c4704cc71150218ea2355e49d8744978711a46ab90211e5a145c1d384bb06ea2f0c2fe86491cf240b41a5827d047607fc81490998f22393482e8dab11d1417647e8e9d10e540a64478285205140b62348d570b122f0c32484172042) (ReplayFast.packedGroup 6 0x44126a9c31b04023faa500d115078e049c1d3901501be28043368cd1124e00d437c8201036609d41314a01824e44541e390d903c20e9c338846314022a3480a80d905363c8c37c82010636303c1b9827104c61cc40b39038981f1be43dc90729403049c14d83a720ee446439f81fb1d86354a1e3d0d9024e07841f886330bde17f488a80090536198432f801b1aa60f1c51e8787064a0d5c1ac8c0f2232349c83880810ade0c440b681a30b3e0a6c1788d59018644743c98b83150a22244698a0110b50f1e86c85ef0bfa44543308d530cbe049c14d874503c20e9c7ff83dd0ade20c41e381fb06360d2c14d85a720161f0c88143c781b20f746078029096a0a6c2d38e95170a036400d8373064a167c14d8d590a5a169c88183c9078e030488e8c9999321e3a88ec88f11b235c442f4d53824e0a6c3a28d531ffe16b43cb911ba016440a7ffc29b0ad2446458f81fb1ffd44662b4856b095e0364014511786fe22ca88ac12720d6444e1ee91119c42003a887c29d0e89436632481270ca642cc668883103c21954710800f083a009c0d090d8a21b239c7f6cfed17e61a845f1510591ea222457a8872a1fb138c2738630a1b3169c0dcc29b0bae3a540dc8034a15307ec0b6502391f621dc69e888e97c742a443a4b8386fe22c23acc2070645078609383a7052a2f8c0f084bb0a2e3cb47078b831cf107865f18127052a07843ac902308ce14543b08757083a0b243a2802702c219ac0cd502383c219445f18e1d024e07843ac866919a210748598efd0e96169c2218d030a693016457837f20451d6614a85ef0bfa10643a287591c21078609389fb17c60fc460284670a2a43f4668841d2166388425a81e1001e0a542eb8d589ff70a541a48d2083c30a54338910503c2061c00741e18ce2167c31982c921b207842d48ffb15324022885c77321ff0dfc45786a1116543f62fe8cff883239e2602c12717c6146c0398c0519fe4082602cbe30a3601cc007812717c60e9c70e851b00f601cc87f90fd095e15a420980190ce220c42d38c04a213285445950fd852a383c87e8028a1ff0a542f785fd0832303c70790fd863607ec0074c05852a061c01a8201036609d418d82c103c52f8e60283a7024e43fc14a8be308ce107c2f78d59a1fa15a205bc2cb016e0b125f1cd59083e194c6ac812713f60e9c87f8e2107e218cc0078e1317c615a482fc59f2012441c82f88eaa20f400c3c75103806a3a5460682510e612f8e6ac8be31fb140e63cb87449c6b23444348ec111a5356609382950bde35640938e350bde408274ad039006938d62fe85ef024e0e9c87f8e2113f60a5432f86610836009401384b51c6a3a5488385690b4e440c3848c0d001d440e3e18fc31ffa1cc4881800ea20f3884882ce13001d38d614a83491a0e38d2881c25102d944063758fdca1ff0a54257836d1c1e17f418d87f91cf2038431581fb15c941be1468e14824f049c83783c10cd2302c66890fea1ab400c86a50ff897614ec84bd0bd0a3541be09383c10cd2107a7e4d0bd1f8e2c7c7c1c03117ad3756837853287831974093420385960b14172807e824f049c10183c10b12425a525c81910d10f0609386490782080c25d81270bfa197c3308a4b0a2e37548338de520d937562b98dd519963d044514dd58ae6379416583250eea2d021e0c3a70406375409383c1082e08227a0c775212621e452f889095030a647c142098e9e3f645b284e50885080e093864904123d0409382030f0e18cc54084191a3a198487d4a818cbe17f4838841b0cc228f459c8a81120621dc85e8d171f92251287ec5230e893d060938209040619843c087870bde2fb42578d1d20cd080e10481270c66080c32486611e8223a287dcccb1c293d0647890f70dae3d02540ca8121f343445bc90f7913e1f8c43950af91d2226485788aca15b1e4c85686d70e2543962718442a0d3248c52187909e83248c70a4ebb809a003a389c89d06f222c2101c209024e17f42f78661040610646d287131e821a5c6f190e50ad636947a086971d76148c3a28de520cf332c44c4713824e17bc1018da50832082432486610cbe17f41d3900b20ce1c4c86090f88e2700bc0df88311b4a110c38987110d2243e406e8129024241a400783d31eea05b417a87411455419e3308649005e06fc41887c320ce1c4c34890f721f316ac2b550f781ba41a4007836b052e05b287ac7c320cd439687290c7181d419e7e186968407049c32f85ef20e2419c34a869b0dda20c41015069a182034c34890689b4b12446d250f382022c1280ac56b0ade16b458f4e9380320bcc0f1468d91321a3445641f586060c0412281f4841308242d7856b074e049c74981291f7600c480a841721e3110c4cb4e938b5e00c47494d538b5e00c46a9856b095e2c7c37590c0a1df00d406b90eba16a00a2873c6eb0f59082680a90eb1252402c09385fd0bde1bac6f1869721de439c2b587970e623f0c13e82770411439e3758de321ca439c60750efa1d61bac1d38b6481fb040407e50eb874e16a487550ed85e202e27c1cf8305e143ae3a790769b8f042c6e350e980de41b2873d0b50069439606b800e8f3f1e7c2b450e3879a0f441738b62a02b16a43a78569202a41c2870cf950301437e28680f90a1129c65928a70a1bb0ddc45450db85ee212286cc2db0591))))) (q (q (q (ReplayFast.packedGroup 6 0x354c3e18f5297fb29cc1f381650ac2435c50c4a7382ca0e9c09384bb14e640f42104a738ac63cb45398939048529ce14d81fb064506867738b8482cb06841f281650ad128662d38fde8eaf0a543a247558636093c1e6416582ca29cc0d083e507ce0f1c3aa81650cd2194432e859f00160e9c3ab8a19084600945fe90150c3e2ffa50cc1650a7605940d083e507ce0f1c3aa865d195d1d5e334865d0f821d5c2118025189d1d5e84b87610ade03f45fe475582ca29cc0b286510cd619a432e81a107ce0f941d383f10ade20c41e38fff1fd61d543ab8745052a0c3c3b0875b17fe150c5b183cf18091d560b2865d0cd23fac0d083e510623ffc2b783e7078e194433583e307e22ffc72f874b0a6a340c60282950eaa2862602c633180a2c948028ff69cbf05940d083e510620f8c00587c10e96397c29a4feb83420f942b780d9081a00a41f38165106219ac32e83e31fd53ffe2d6846300693fae3a590250e8a09c40fb830f200e08ea0b2c1a107ca15a40d083e5001605947f5856f1062403a7a9c3e707c6169c2d5900b1ea600d27f5c5a91fd53d763a68f5c97872f0c44d4feb87e206840b283e507ce0f1c7f58bf78b3e2fda7f6c3d104ee00d27f5c59f0c92198487c88f08c3f42b43c741658b5206841f2856f02ca0f9c30f8787061e2eaa7f0c87f02fa21a27a9c6f50e6209443184db98f0e10347a9461f83420f940b283e7078e187c1a7859f11e2159c459837f20b1187e3c381648acf1e3c3c986d7170505962d481648a5b3ddc803831a82cb06841f283e7078e20c42b781650a5a159c1f2856f061e0f9c5d545678a5a1954324871101b20f9c1f1800d074e18cc30f82950636159c013820b04ae36e27a3c37f11693bfe50a88ae8c3f0fc430f8fed11d5187e88688f48a5b03641d3852d0622187c3938711001a19842d38e07806a2ae60de82628acf159c014452d8a5a187e1f8863320bd159e0fb8fea8a5b17f420785a7005200d40fb8f7682cb06841f283e7078e15bc06c88310b3e0e9c1f886330a5a2ae432a861f052a05941928349201240c48858a15116d05961f3831b02ca093c2b34165801a0594105461f957219540d083e50ade20c41f383c70a5a03641d38e070b4e00d437a861f004e12d483983728c3f2ae40d083e5106215bc06c83e7078e14b432a83a71c0e169c01a86f506220c3c01482310c3e098a703c00d033a0f9c1f18e07005212d477f86f50e62093c128831b0e8218c277fc00d006a082c0dd831b0e8243f2703c3e702ca09c42b3823a82cb00d46d2822706361d040b290fc957306841f2856f10620f9c1e3852d01b20e9c70382951572101c0148e0f063607dc1138da500692ae614a859f074e0fc431986710b4e00d413a85670636383c81c84b51571381e0d083e50ade20c41f383c70a5a0fc43198e070cda3bfc2cf8e949c0f06841f2856f10620f9c1e3852d0b3e0fc431986712012169c01a900b04ea2ae26d2c4d909ce1cc26a9d03920621e3c5c186d72211159e0fb825b208200a2296c0d90b3e002c2fe840b08221984207801b0052169c01a81f704e208ec1928e0f061e0d2c0408b852016349c39885230a5a02ec36a878f22390f1e4188da521ae00d20d0c3c70ace0f1c53981a0981b2a1c4374b858bde1d12231c7470f6a2d220d0c463024e07841e38b8522260f742b7830f01b220c4710865d0cd219ac605841f004e12d41b981a10b4e1f04881873f186601f45974b8588c6049c1d38b8520d6446414d8f46970b0f7441891110536354a231c3c708c6159e2b484af1815118e1d381270ace118a589c3190d352586589869a88c70f1c32e81270cd2334488843c7874e049c1e389610ace3ffc60683a7024e0f1c4b08567170a436433884631c0d159e70985670eb1381e7039111160f1d0c2b38b069c0f381c2578f551fc2381c2b38939064607fc102869100520d34085800f212a41d2606c3c7024e0e9c5bb8c0d1fff40b4257911096ef0a6c5bb4c0da1b22e14338845308ce258409383a718193f8654c800e981b44442b3836d063a146c3a0904a970b17f42f78961078e049c1d38c0d1fc20a6c1038b8502d93f86888856712760c72606c5ef12c20f1c09383a71c0e12bc2b387591272381c2b38da51819381e2b783110d351d6614d8758981b0c8c0ff82051fc200a254cc5af053a03846c0907492c315a4257902d15320f1c0938d7f03fe15ac06f856909220e9c4b0831b140a401c83e49619296258411a800f0bb62d5c60680349a371bac7034a99824e0f1c6bf81ff0bde1a5c2fe907d078e049c2b484910ad6037c6bf81ff0bde1a5c69185fd12962584854800e94030a0439843c7a22a0f1c09383a71ffe0f742b7883115322804336841f0f0e346c18887110e4e3fac7fcc1b304c528067ff90d914020f1c0f086330b3e0fc477f8b250f1e441c72685eb02fa21c436b88729533049c7ff83dd1062445414d83a71aa63fe48168027078e28040f081271ffe0f742b780d91062167c86c9115074e0fc4319831106e609fc81c85a7006a06cc54c8262a07323ec4848bf9121d3fe650083c703c23ffc86c8633164a3fe42cf83f11d293ffe86c8a01024e445414d83c7164a07841d383f10c6642cc88c866d03f60c6c1928357069635647fc4e95964a441c8028be30bd535666028ff717f2) (ReplayFast.packedGroup 6 0x232400780e1207a223c43b890912063f3c007803711720c8c0f78173205206ac777837d152a134421389189b2f27ec6cb8589206a01ac2a58fd099cb30042f887431c8628f43308ce506aa365c16285d10b9e003c03582f699cb30047218a3d0cc233942cf85678ace445c82e4ce58ba2173c3a18ce51c0e252c4ac4e078b1a2b544ac4ce5806200cc00780e1129624fc1d482429803390c093860702de41dc672888f1802063449f8e9a9803390c33081270c0e41dc4128199046a327471487250e22003c7038c0120e5381e81e8e0699cb19840938e430c0e41dc4128ce5031a056c49f87810f0e1c94388872706b200a426084831f4a0dd418589f50ad53e9614d832304c63e92672c6611c86049c3039077147a20940cc82350f0e38a4672859f0ac60a7c1ba856720b938a614e8e28a0ef27ec0cb893e99cb049c72186070cc2066411a8c9d0e4a1c44007907319ca381a82ed05d1111381e0cc822f104a0a7c06f8e06a0e7123421d84e8a0bf3cb428f4c0b852a0384605894aa0a710c41f75041a06a147281cc56b0ad203642438028a01715cc23c85689fd703844a58243063a15c4796810f09621672721c1270cc23fac2e6902d1a92390c01a85ab0b9a40b46a4803501be40e414a8607032e063c2b58a0d0ae2122c24980291c02402c00750398b9a40b46a4803501be40f43ac9038a07b0dd481450398c0e0a7e412829f0331390e7218feb0b5617346a4902d00693dee16e8f7aa01704bc81c4e439fd6173432f8661024e18cc721860702de065c0c782950b9a35248168d7f2016240443a88c7006a037c0d5857115e2122c249885d0052003c0489039821a014a721ce431fd535263778d48a01735fc2b982950b9a40b43ba83251c0a00d406f85710ff20c8424583950d2213cc87a4e438cc2049c81c85cd205a181c41286970daa1bbc72188251f4a402a81cc661024e1734303902d104a1a5c34d86d50dde122c3c88375006a037c2b5831f0eba2f2a761cec3033140c66e88536a05b1244376869499ab0d0466a5025906a1e3a80ac295001203844a580731816161c807c1971cf140361218f2c90271f84409826ca01715ac18f82351e593fae7f588f082e705cc14481a702b13fae31986611fd5401e246800ea00b123401a4eb7804e3ada7f5c8e91ea721b458488ea99cb0dd484c4b4f969e3f0a20dc41b1706339488b4f3f81c2003a672d0191509302e2b884b11c1e17f63fc832104b2082a296cce50051106e82d87911c9a106c6d58423843e240220dc21f120d0f0648088751d3a22321d3c23506e50a7e11a831e82cb00d406f8570824f0594093858901020a7c25d83c119be0e9a1e0c6490101049e0b284bb024e337c040829f0782144484743c1824e059425d8cdf01020a7c1d3c42308ce423a093c0810bde3cfc2089021024d06863a889aa81030684040836d02ca12ec14f83c10b1e108c2338cdf21160684040836d02ca12ec14f83c10ae2037c49f83570846414c66f83a70cda1e0c3888c0b0a590f060d08081053e3aba05bc74b0a6d02060b284bb03422a7c0b284bb0bfa106c1e083e508163d4c005858f053e15c40718a3d02423ad41f181a10a6e422c3a0854b016e02043308feaa0030e2468b4fff913e229444e8a6911213fae00d90ec816f347405b441b8bfa068414f81650976197c838841b07c615c408180df00523d4c1ab8c9d0e4a1c446058f769ea7068479fc1650976197c838829f214d3b660d58868989f222452f88b28343068414f81650976197466f8f70834306840b285110976313c8004e5f8dd62452627c1650822105c1d381a10a2208220f0c5c10c2506860b285891e5a145c2c58511053e12ec2b983a707e218cc0d08cdf0a5e1cfc3a081e107ca10242b8908b214219c406f8c4f1cbe064473c4e5fa012397c74ac8b7120229a44834e5f8ee243fc8064d598ace4422627c27b1eb2438c18d87250e22302e0fb8f3e83c30a7c0b285110976068466f852f0e821cfc2c48f2d074e0fc4319812703c240b470080e10aca003c85081fb20120c6c1928f591ab106860b285891e5a144414f84bb074e17bc2fe84170cc210440938c0b0ae2038406f81a10e82003c0fd816d17ee06fc3e180332235302e2b28dd11c0214ba5fecf5903fe2ddc0ce8bf784fa3d6411d41a183420a745c24a9f8cba428a3aecf59063d187e1e8875d07950a7e30f81650ac612ec2b983a707e21974334866b0ca2302c66f8e1f0846006c005800d0a22162c28b8f2d0b121d2c2d5902518421d145fb829f13c602546938a9e97ef07dc14a8ff715460c7a539c8ef12bf22644e688ac8c3f2ff462783a702ca158c5fb893f1432257c53984bb0ae618cc72f84230ca619b451e8b250b3e0fc430f88d90a1213e485f4e5f8c922fdc3308bfd074e05942b1893f1432257c2cf90f9189e19245fb8a3d0cc20e9c0b28563127e28644af8d5390ee240c657c8b9103222924afc35712bd313e0b28bf7127e16b42d787b3201600d437c8ed897ef059425d8a730b3a043c5fe85630b3e0e9c1f886330b52313c21190090ca619b45fb87f91d29313e5fe86490b5230162cf8c9911e129ce60281650b121444539841117fa0f8c7ec90ba980b0e9c0b285631e5a12ec70085890a2229cc2088bfd07c6167c1f886331fb228640fb831f1eb2)) (q (ReplayFast.packedGroup 6 0x5c43388445034e0074456878f0dc217147fe88eea0530dd45bb90b89ffb1e4c1ba881f197200144418b7719b72264657cc3b0b02336a00ec1a702e217143388633119a0eb43e1878f003a1b5401386b7091613c47fe8731049e1a62296cba10a592dde7ba8295195e249200ec3ad0b7219cc3c98b7719720072805ce0f052a3fce18e8caf863603646cf4b77875a06a42dc867313fa1e4c657801d96ee00744464caf903e32ba125ca3d1159069e0d388e8847f092c3c8823f0492071a0d3c1a710d93f563568e66834f3ccc31981a90a9a069a422c5d91089069e5ea81a6835306a43718e5896ef0dd485882951c1e0c6c5bb831d03fe066c31582ca9c9312ac2f34d9f83fe00a26aec33f1c921dd240fc6ab1aba3cc2002c5b9080232e40be8ab30bd61f2c3ea87d907f2207c002832d1b3e1f325eac5b91cc62f52799c17111cd38fe40c88ae9c6724fc6bf4bb38dc62eca6d3c48b098109a61348e3295670d0c71f40818c660fc45598080998b08a473d4caf9c82369a2e2c5c511d5325e29c81ab0c260b6421280850a6110b63c68a86834f275464b4005800a069c21686128803100435585e6992f06ac16c811d0b492f563c68bd48b8b17144744c6189961e4a407c1271959132e51e8b828903132c24045c58c661b5c2e2880f0f1e318451e8a6910c9318643a8c019c4e2fe45878a7d1516398c6d58221094e03ec685480f8dae432a2e2c17110de18cc584401d82fa17ac1fc8b43095236f42e286e1003a0e0c600401d8fc220dc358801d1e660a2c4074c019c561ac441b883b0fc21f740898339076517160be85eb07f236f42e2860f0c221e3c3c884cf023e33f46308c971b3d2f563c7860f0f222dbe267811f0b4925a6587900b12d12c06218800e82e7227436b889e82e305c451e817292a701cc28f417392a605c4362817316dd2b2e5658b0096df240c3308caf10ed2c060cb893f19892b2e11a86bb0b9a063c68e848b1df52b2644a8ae91151254e0b890070d8a05cc4a98ac90b9a181c0cb818f127e3bec662848b1a392b260b886c502e63fca4a9c1710d8a05cc33090070c6643ec36285cd0c0e30043c08c9d046a24fa415c57102061af2275c5471221128e03a82cc88b714dc22d85328837352c4c1869f12a50e1e1988d4b0d3e128a0b8c41b200e19840b885cd0d660e1c45288771056181c0cb818f1df6122c24980291bca003c06b806f00a6021427589029057243c45286b30b9a401c44782870662181c5b7888e89d70a345644387a00e0e1c0b886b30b9a181c0cb841b031e197c33086331df6122c014849302de13ac0078b110532035c0378aca8fe701ec82f44eb91262274431800f0532035c03781ab00a6023c0e4801110950e163e8882b0709128e17f879103de2c021c3c41b02e21acc33090070c660e1a225c331050e0bfa1c3c44b070e2272225c5cd0896248a1c3cabf0b9a218c43c81ab128a0b5c1c7838708971b545ea8696870f1e3c30885c50c2a33f42e187c90072254c15643858892112c25184ea82e3106c32f86610c6640a40b888a4827304e43eb4171920624242e088c910ee0a340d58945070e0e141bb8989152a3bbc16b86d9084e01147ea802d0fca1f2440a87f303e205640b8808b04da3202814c41b1fe719843198e15051a0e241698f1b1fe5401e2fc80809fe721c463588729fd33d642b7868b09263e961908ee79c523b9a602c37f116d159e1a5822d0635106e0b985fb0d3e18cc35986610d8e27dc38c871d083630142b34e9d9a5200d22b3cf5901b23e9406c856b0ace0dd42b990290ee2410a2b3c3cd07a2050c17a441b8836159c73c8e1100ea0bda2b3c59f0d3e159c74e4f479e8e243220dc0d908363e9614a909b0ad53d7e796856a88371a7c319841b1d3b243c45c8921111d21862e885cf0cbe19847218375072e25742d6800f01c2252c2b88573078237444cb80851d3a221c4308e7183560b62721c73f0b52368a672c4971c412d3e83a894a8f431e8473881728f43049c30387a10cc205cc4128ce503320a6c7218b4f0f720e9c06c8fe906452d3e0cc8825169e0e741cb830b12ba0a047f986f709aa1cc25a7c15b05360c8c06c80df074e3a6c01a85ad169d3a6e37c827704c5390e14d8e9b1c853396330882502e608d40c68e29124e25746724927a00e249a672c8250b52339274eca5f11623a744324edd8b5a3b726cbc31d0ac6368a3d0c173024e181c3d08e710f7219844128d9703323cb414d8bcb1d373fa418d4d978cc2209411a818d1b2e38a43cc879d073a0e7c0078745181f00d418a848d0ae12d3e37b87ac8f43049c303866102e6303c0cb818f0f42383c1a484b7169e3a6c1ce839f05023d7c3984e9b852a0c8c2b18e078e9e368a3d0c2950bfa03642b180290e8a12dc703839d072e1e845004e0786361eb437c820a981f19840b988251c0e0664796829b1c86043c5e58029072e12dc1918c0f0ac6037c7af87ac9c870a6c190831b01b20e741cb895d00520a0437b84ed0e61381e330882502e608bc11a818d1d6e38a46cb839d073e003c01a86f7091a1cc426b8c429b2f209414f856319cb0c6c3a08da282e7049c72181730b9a181c83b8795180317343308711104a1a5a3cac7950f0105ce72186330cc2197c51e8c010b6e1cfc3a185cf0ba217c4672800f1b2e) (ReplayFast.packedGroup 6 0xffc54b817f02ee004c25586b1106e20ec19690489dc719b445f88cd103e16e41ff8a970f8e088c4418eb1956605dc3ea832d0e7a0a9e153850c99b723bc0b888e711d23ac41c38dd713fa23343c9881f0b721f1c3568cda9d6300145c983870f1e1e4c36a837516ae402c0128fdd0bb241726ebc0050cda22fa66cc3ff17f1330e1ff8eb0870f0e1c4764b938d7241f2226c1ff1c522e4a1c3c171000a19b4319854d070e2c9422688f32006230447a88f9150a2a2c6d58249099e33f421387e70fd21a0c1c481570d52085c3b9444d870e05c459280050cda18cc2a6844d1202241c4639061042b2a145458dab0492133c67e84270fce1fa4341838902ae1a9410a85e8889b0e1c2264c018d5a3362226c63308992dbe1248b6e889b23a460088ea870f05c4473838717421ae434f859f02e20014336844d1e5a3d7c2b480ff0e27334428f444d917e23a477188cc870f3ccc38981270b3e11341c388ee97ab0a1c0bb80130e7a0cb425588370d6111367968f5f0ad2122c315851e870f11343898f910b3e001433681c30c66375c7f585731132330c00785db0a9a23a484a828717aa0e1a6ebc713089a167c0028dd7215a330e2b5856901ae330a856c6330cda0a847c881c3212920e62ed902d1071425647488bf119a003c2dc881f07fe05343e3897d0d5a060440188072093437c3ee4dd7800a11343898f910b3e15cc6eb877505320c94824848b0052077608681dd2135412614c857100963afa0eec1dd058d3e4600685d91f21375e22685730eea0014336877111320cd43558225117e233400783ff0faa0534196850895370ffc45449ed801e20e601a86ef1bc51c4e0b888e70e2623ba3e9c5d909260fbc54d8c068e27167c2268839024e0014336863313da15ac38987d30096147a3e9c56b1c5e09ec0118027024e038c00790c1025604843e9871106d60f4c1738dd70a3d1c4e2b48e2f04f6009c80b81910daa1a4428f8fab04760b0400c90490e26078a4f6c59f089a20e4002857313da3fae44c8acd110527b62b9819115462b142b9827b0046049c3198aa3212a17642498a3b07de2fb42b88c07084a438c36a89ed1fd520e6226859f000a19b475b8e2f004642b4007856b0ad23ad406e8dd11e8620e45e250ad990e425e36a8923113142565518b938fa6003a41cc1f90d2e1cfc29b47d3830a07f411d471383461e4472c87128027240446388d7111a16e41ff8a970a1205dc27c84f70f9a0cb45c988390fa6143c358805f0025410e2ec849310593fae44e89cd11613e9614c9042889b167c0b880050cda113434f86b90b8a2fdc76bca0311f12fde34f87710ae635fa501c901118e3b8c46b444d82e2113447344a58916384a226c59f214e00143368a030b8a07fc83e84a51202221c5fb8573129615ac2b4800f01be12442264bf7804e297c3ba88b1064a42545fb44a58b3e17140ff84a50b3e171483e827b03fe009c853800f01c20a747f58e290ae20d2c11a84910f8613cc7cc8ed300da07047494a038c6600142cf8ed71afe167c8538fa5040e081484b8a030b39425e08680d90ae212440078ed3853a3fac76980349f4b167c8538fa5212e16727d2c0d9021e3e92854cee109161a6a853c5d9092640b46a48164a14700a4707810d0599280e2458a03001d426606c8570a12f122c34c86ed0dde0592770c2951dc200a276bceb71c5e252c47481ff001e176c14d8c8721861b5476b44a58bb6061414d8c8702da1b540d18fd6889b176c6a480348027004c252844ca12b38a4845c185001d41f61a8827b03fe064411d50758ae62c3a839c03501be090c7af4f9f96ae003c2ec8f9ea0bb003c829c0e1053a3fac4e583230b564076102803496af176c14d8b569fd30a747f54005800a23b2407c393072a00d2002c171000a239a2e2cf2d1afd0c1e56e889a834f17642499052800b05c433885c5000a069c2c486b5101d069e0b886710b8a00142168307034e1a7c35c8ba11e5a32cc665901d1202221c44e89211fd222c280ec1710ce232cc6658f2d0d3e16e480e8fe9192d407643c8b4310c53fa606c8fe899673cb43f9807b2039069e43681710ce21714002842d060e049c82e8ccb085a325c3c787930daa0dd4441889902fa3d647f981a7050632ca82ecc970f260dd45bb90d2992f28544564bfd8ae63cb43ba81ff064a2812183c30711d110b635b848b09e2104c2c384c0860f0c1c43642cf859e1cf2183c5b902e219c40028633085a16e42cf8c96834f3d6479681a717fa09f418350178ad638bc4a9851f2182405a125ce0f052a32b40d3cf2d03fe417434c400591d2069c1258004a0bf332c44d505d8aca0c82125ca15049540f635a848b09e216342605029891613c42604fe79fe62e7c7f34ffd9a3a1e1a002c17111ce21b400288cc803b27f461d8792800b00742dc81a702e21714338878f0daa1b8404088ad000a3ff40128027093a1adc24584f11fba13043a185730ac623bc3c9837519721dd4192831d2037226419a8c3a9ffb1e4c1ba84450c663ff42d385ab006a40a4446901b157a3d64102869f1409001631981710ce211140d3879306ea16e4040878f0daa171481e8025004e1adc24584f11fba13043a185db0bb215cc2b8819b000a003c7f590b8800b1e3c37080050eea0c94441800f2087012c165503d8c66))) (q (q (ReplayFast.packedGroup 6 0xe7c83f8207169e09320efc29503b200142838b9306a22dbc0ef807f2155141e09386eb220200a439f848b1b4e41fc39287a883bf07640938671205200a400286710dd6321c0ff8fdb12621cfc5fe41d9800a077437581d91d6e1ee40ef8507021e04244d38cbb0d2e1a542b087ad1dea0e6c41c45079d6e4404500859c83bf0e5c3d68563124907763d9887883b33adc00285070ce207642a581df1f222a040878ccd052e0772666c10f001e0a640ee4a819d6e1bac880859d0e7e122c77b8b6483bf0a540ef810f03b9077e75b86eb2202167439f85db09161a6410281df073e30ec104cedd0069077e88085d90411076675b82e103b23e44540810d021e0424166818703be02e4630c08f001d2a0675b8f9122020dbc3a185db190640ca0ecc29503b20434087903283b30a541708eb70dd644042ce873f0bb6122c25b869903b20b141848b6483b3076463087308a0f3adc00286eb0cda2a042838ccd021a043c65d86971cf60bdc1664ccd9d6e0014880859d199a280639f848b1df1141e3368eb7000a141c5008ccd004a0bdc8514ccd9d6e001437591010b3a1cfc2ed848b0d32318661d8b64950319b40028c61150132be4e6889895033adc7c886eb195e04340878be519761a5c73d8a81059532ee3a185db0336426a657ceb71f2244041b787430bb6066c1658c8380d6003a630c0050cda3adc2838c6114030a5484d8eb70dd644042ce873f09e22d245004c618cda3adc2838295000a1bac84d91010b3a1cfc2ed848b0d32081461d81151e42368a61dc79d1e8a15c25fec5a9001e023c22d4bf7a1820c5c1d04bd5a17a147a5b7c1ff1c512d9e12b816303812c762a3851895f3122c7aa4aa78d821e1a501c69f15f121e67798df0907f0644014483b905a171241bcf151e5906063b98e410e7a0cf43ec8153100a06023f4cfab0fd210246f247e99f561a0c7df8d20836706cc7d047d3840e05b2372c74116ce37921dbc6cd076d1b8e01f80648d631cc465b8698898f169c2d584c68d07151c70e4507833605840ae90a8899707ec0c58f76800b001447844c7907200d400782051c51113614d8320870f093c39842af8266320a124c259063908660fb831a842b162452b8c5b0f0227bc58e81011f8e147a0b8cc730a3d055e7ac839307a1047e283873c80272a9c88740058026047c002890511fe36ac51e8f46800b047c00980050b3e31842cf9024800b047c00980050cda05c431982af042a435431982f911ea230480188f3164a15345428a8b16f236ac12484cf084e33f43f387e90ad21a0c23c8157043219f210ac63302e200143368013023e0abc1c38215089a227210ac11f0c6605c45928dd7098e153436b821516f1131e08f83870c6605c4002866d00260abc44f844d8ad625dc0628719199a1e1a1c3c0130c6605c4002866d023e0abc4a5856b0ad225dc06f87190e221c9c3c383571eaa0c4418590390906003c7fc8034855f2c942a685730b1a24fc2c48211070e43542a682af0386230c47e88d114ee0ffc54b8cc30a12200c39d84cb029e28f4537905a870f2c944738387055f0abc8124387918623f44688a7707fe2a5c661850f02de221c02a8e78855f22fc47586d70429047e08f8013055e434c1c386b5024e1e3c3c986d506ea11347f3848b09821c943c0444d8e861a5c1868786888f3d543c443878d6a24fc2b08563070e0ede1ab81ff21421d0c19042af823e004c00282af070f28f45fa411f91da05c40098005023e239a183c3270761047e319866d0d6a049c2cf86b5023e16242b585690a32147c245853d1ffa31ca08fc8e90b72153408f83070f22183c5b78e58860f167c2b4848b092213cc35a8ffd0ad6031471782af0daa1e348608899110600d4832827520a222b208fc8bf0b3e16e41578573060e1e443078e59023e0924267838707fe2a5c284814f1ad10e1e4918894860f24fc13d85730b721ad42a6878d09a61b8c44c88cd0b4a0ffc54b811b0a1205bc39d8301060a0c9476d42af8d6a429c719835704f6113207ac0f5076d05fe5bc88c48027004c1c38c9881031ab42f482210ee5004e040801311420e1c56e401380260e1c3c787930daa0dd48298b571f3e003c35c8ba109263cb468c408182e2239c0bf83870026001418390d117ea1e4c1ba878f0daa19cc2dc8081088e42e44fe8899055e220a223cfb10a3e01ec85e8ba10916405c7ba8b810fd50c1e474879313fa42e479682110ae6207c80d877482ff004c1c3863302fe24042dc8081060e1e3c3c986d506ea2d5c82e430789261f4c06c858b0add05fe00983870f1e1b543c9837502fe2d5c829800f0bb2124c7178d8514310936249800e82ff3cb435c8bfc803b2fac007401391da19cc1c38171000a19b40e1863319b605fc00983070ce605fc2dc801d118e235c50188a3111a2a5c1118bd4803b19cc00e89fd049a225443f82af850e0cc440f8acd18021e4c65d8c3b0fce03e407782af02ee07d2126c5b913fa0ffc54b881f0f8e1e4c3568eb1195e21e200ec893117621f440f8c01156600720bfc8c311e6234448088871a1e2acc3c78793049a05fc3ea883f0dca1344263844682ff2a0c39b83fa8027004c47c878f0f261b541ba8b5720a6003c2ec8493105a1a5434e820514322fda009c6730cda070c31985b91dc6231c46b8a03111a) (ReplayFast.packedGroup 6 0x17f400780971a063e224e4cb2513a62724627890693a7409c47c49c9961e235c4638ed7111a1a947e549378e32049c3938711000a1ecc15b80d70b0e3cb42b98671000a25443a78b6506ea0e7449b8fab032239e42898f04926f19c44758937161e409a49bc0050e9e223414282d51bb202140d185070a663e242b8853d01c2422c74942b7800a0adc1e34799806200cc37b83a10f591ca6005800d07da2bda1e3c5a90e9e076476e8da30df200d42d4812f0256141c2b842b7800a16a406b80050f660adc3f98729078e2c943a7856b0ad2368c283812b009a2f5c6e5879911ae23e43198671118e37444be852f02de152c17082cc8fe7226447388eb0d421e8e71b88ac856f1ca41e380050e32049c15b856b0ad23ad4283479f9c7e21ba3ccc66d16811ca606b80050f6615cc296cb3111dd0f1e00287b301ae23bc44c88e7078e1a8447545078e9e116c81844a585ce0f4a223c39d16ae003a06bc0d7000a1bac29643c7a1261dca125c9211121035e00286eb1402035a0a2c3c70ad5035e00286eb03b200142d4824b0e4a035c09380050dd60514717856b1b4e111a0a2c0050f6623bc0a2824b0ae63d02223d0c1078f2f5c28f424b81ae00141258f2d1afe2a640ce89290b5e27b21b5c33b15e907761b584a481af001437581d9000a035c2d48e06833b176424983c681af05140ce866d000a07743d987990f3a111c71780d7107200c409790f081af00143ce8145033a19b40ee87b30f32111c71787f3001e00cc221856b01ae3ad44cb444786ea1bac75b87291476003c77b8ef50916159434b80290e8604340298085157e0b520eec19d0cda001437581dd0f7209fc1cb8e6d0e621eb439f85ad19561a520eec00503ba1ecc22341dd828a001422386eb03ba1e7c49b850701b21e8c1028f231afd24de3758bcb140a081479186eb16ae429c43ccfe9001d1e7e1ce839f0f321e7441c90a70f3e2d3c007479f9796003c14e87450f2f03845858e28833b00140ce87b9088f1bac0ec419d828a00140ce8447094b24fc5464447800a05143388447094a0674093902900521d3c7c886eb13a6003c41c85db0b5e1a5c6d181ef06ea2d0455f889921260bfa394c5db0d2e05a43a244a58ae605142238f411681111e0a2819d0ce2049c00284a50f6640f449f8446894b05140ce80050dd6129428380d90e521e5c2d6879f000a1e5c2d785ad0dd61e7480e87a38d2e1d0c19147298e7e40b46a48a80894b00143758bcb0e52129476e879f92ba1ea2252c0050e521bac3cf80250916129488086990e8630ec6cb479f800a1ca401480d90f2e1e742b08ff30e862fb23cbc0051b4627244ae47298dd61cfc3a0902d0d2a25742588ff2833b0014375824b033a1ecc1b58edd0f4e1ea42d787290ac22a32394ca3700690dae01186eb0e7e3c3c1158a8e833b001412586eb190e06741b58eb70f2e1ca476e87a70f5216bc84f80348e531bac013873f0f3e40b434b90b509261e8c39480348f2f001475b824b06d61bac643819d004e3ddc0fc87971e461fce6d1904517891e5e375873f0f2e40b4717856b218200d2125c00503bb1bac0ff86970d3212444ae873f160e368a0a2c0050dd614b40a281270496077415bc0230fe507763368127000a0774013848b0b0e141c5ea41dd8dd600a45c9887904f62e4c3758c8703ba15cc15b8325045624c449b8699001e1d0c2b0856500e6014c68d808506ea1dd454488a2856f0644643823b03f2070452482b705960a641268c02856f01e40398019001e078c15b8bea94931cfc3a086950596124c1c5c073001d092e0a280050dd619c4216838b049628063dc81d8871732cc014424b800a05143388127085a1bac125838b16de28043d38edd14912dbe21686eb10f3147c4948953202e42f42d7849313d90e2e39f838b10f1280600286eb190e049c50081151b4629262d78561219e00d2500c67109d600143ce8a3b001e0bdc52448798e7e1d0434b82291e9d051600286eb028a14b638c81d886b71d0416341df87323a6a0ecc5a915cd051600286eb03b2077c3dc8b2d107214b4336827f0e620514012892909e5051637587b9165a21e4500835b17ee05144d34a01a20228040144b2d87361ca62d787ac8a5b00140ef812703b219c4814852d10f2008c7c886eb03361ca434b8ef51976003c3a090e88e531ee439f8edd165914b60ef812703b219c48148f75000a1ee4375852d0e5213bc5bb8b2d00523dd4375873f0e821a5c85a822916de01fc8364b2d8f723df459687a896ef0b741ea83cd02822cb243cc3971cda2ddc39f848b0f3d077e43c8023000a1bac0ef8f91004a07645fe88390b5e43042b54bfd801e274e06b89d290f3077c0ec8127000a21e488080290e7e122c6d387251df121e6002887903b22ff466689290cda38b42a58fd897fb1bac6438bfc999b00143758c8703b21d0c2ec800f05ee212402589d299772d94002487983be076400281dd10f22fdc880802906de1d0c24590bd20652fde3758c87032232ec81686970d2a42d41158bf699770b842ec8c831f6d21e600286eb024e076433890290052321c43c8bfda05a1a5c34a90b5045608a45fbc493001e2dbe7d28a81806a16bc2b547a38f462fdc2b54879800a19c439f85d917f9077e0ec80050dd60a540ef8025004603648058ee11b02)) (q (ReplayFast.packedGroup 6 0x20ae3a581cd1056212c3e0876290972f4c415884b131a0ba416f81cd0a7e06260c48d2520c6332c44f889302e6218c2e0863f150d26363a581cd0f6e32ca415c1cd10961d2c5e9898d0ebe20ac3da8e0c905720ac703498d839a212c6b48bd30e961d8c29f8d97131a3ffc17288e9169223c26b4ce09039a1d2c3b18d69131b1d2c5738c311dba1be44c64e098f6a35a2703c5330b9a1acc3a28603009e057c0074bd38e9607343b287c1039a212c5e98e091c0e365c706c8f118d742bc4754b498032369c6358b489c131d2c0e687650f82381c6b4c8ef1ad22262703c1cd0e961ed43b24df5831e38326ebc4bb0c01372e1308708831306244234da7832a0b8c6d1ce0d1b3307b40f482750381211e2e686b30c02180c83888469b2f173435986010c0641c40cb818f1df506262e686b30c02180c838819303123bea6bfc18f12e535ce86b8dc90d3535a6456888311e235561bc821e9097212c3a381cd0f6a32ce4b28c311dba1be458a898d8a7e00d4095812f196615c2425c98d109623a4477889911e222b41bc8d55043e220a6aac8ad05c629ce40c886c9097212c5394cbb917232ec4474a73839a1d2c3b4853f19b52636539898d05d223bc556c8e71132220c556886c931b07344c64a73839a1d2c4c740ff809603fc03f484b90961f045394cbb9ae6217a425c84b14e715cc539484b8ae632ec16f82e905d62cd44254d2191ce23c44368ec111d51d6e25f875a997707343a587648eb712dc39a436f8c7e21ba0e6c0b106de32ec0e685890eb6146c2b5851901fe049c3608fc899770dbc05882b319752d3e0058b4f0ae132ee058865d016219ac058866901621d2c6908cdb197615cc2a1884a9a4b332c44e484b9096417a61ec88f10ee30f442f484b99963b3444a88631126212c1ff8c3d0e761422690c0b106de346e3dd8a0f127e3d8a67ecf610f09336e3a5856b0ad237446974cd984ba0702659cdd1016d2fbe2e88bee97ef0a5c7504a1787fe23224ccc22f04620b2a1b7c0b10cd22fdc1b7496982b6003a1b7c0b10cba25a450b866b0cd21d2c66c8cbb0ec2419c3a58bf1196637442b8856902063adc5d0836f0336266477d4cbb997614ca66cc0b10cba25a450b866b0cd233648334cc3997216e42008cc299b31d2c16f8bf1196637442b8856902063adc5d0819b1f223bec007804b1f6d32ce3a58bf11d5e02dc6978845178a15ac81a848b1d6e16740878be492d325a4058866917ef27746598f7092d323a45fb80b10cd625a4666c8a310ea1f8c4874969816219745fb896921aa23ea4b4c633016219ac5fb866912d2219c4628b09119125a631980b10cba19ac5fb896907fe333466c90f6999b02c432e8bf70c662fea4b4c8d3119e2fe44b44cbf8016025265dc52f196737445e24cab89ba2f1261dce4d111d2ff680188fa97f3234c36b88d897ef02c43da83c697ab1b3c2c68780978b15a4783857096ef0b741634b6f8da206343034b65832e181a5a7c4e1092d27464e88786969323f4459881910e52c6e018800b091a038c2b84b0b894e3922583c8850b72221a548c4e51e1501360268a910ae212c42b54af79d6e15aa415ce2f1d6e124c717882b1f212bd66f190ef001d1af62c58f2d0d7a31fc1148696905b12444164a99824a04bc0604a4987b2183a4bec2db199d256e1cc8b1a90c309e41e547a18e9e3b7a3cac7af0e1700cc01883a08bf71ecc10a42b78df20e643d640b1816200144be85fb0b520ada2fdc6c50f290ade058897d000a2a6415b85fb10c21e84385895d0f5921862fd80050e7e173c2e88b4910f200d22fdc0050e321e842e785d11c8621e44ad42b7800a02c4330897d15321bdc15b8edd0f5a1cfc3a083750f421a7c2fd89f701b215ac2b9909b0ee20f0215bca49000a1c643d085cf0ba2218415b800e95331bac3598e0914022a0243cc39f10f12a064a88034949300145448a490f2b1ecc3ca4a49800a2a245248a810f412a2636489f701b23d7a540c0051492173c2e88861202a003a524c5cd0dd61acc34b81ff0b8928062e6902c92fb00142d4800512fa381a4f6c1210069274e258857093931bac359883a92fb02c4330837511320a3480c82d2926f15ac28f812b17ad20ee2e6902b0d2e37243034823927e1b346fa4727892220ea265c351099507763d986eb0d6a07743d340b1816223b2309c74f16c9143e1958e3705fe1a7c65f40b1800a02c43dc83c68163001405883c68303129c11080fb068a160c2818180816300142d480b08a0f2c3c5fc8a7d0d42389c253832501f6088418d87d503de208c33f8d550d0113e62b1900c856f252c06bceb7181502c60588005056e1c4406b89510e9e2d944ae843500263c32168c8b3067644120f1c61305a21cf2058c4f90ce2001415b87110e4e252c4a8874f16ca15ac2b4839d062a374428380350e8a14bc04a8927016602c40b0816703c513e633881c3000a1ecc38882b701ae2c943198573126e3adc4e482a109f21d3c5b283750a1e23cc46088f9119e22bc3ba8e411b361dc411286a70faa1f643f7897d0e760cb40d682d292fb1cf42858509051e3e5a287cb0f11ae231c76b897d07fe1a94284873b1b32200a27cc295054223d448388b311a6231469284011c820ffc3ba87d50fb214242878325065a1fbc4a8874f09f205340318f011816) (q (ReplayFast.packedGroup 6 0xafe14a874514fe003c07087970b5614ac01a8053058209220d3c2e5052a14fc3a585cd17de173c784800f0b4e16ac07080350492383c15f8f32815f035c29f874b0cd21da4411807f05de069c2638e53209a3ebc0574afd9c6a233a057c53f0e9619a43b488231d5e14cc29780af086a10c464484f1092e3e22263c8230cd214fc3a584c70b4e16ac57e8b33001e173c2058c509667174474b4afd853a0384047803500a601a44fb824917960e9c7108b1f167909261248320898f14cc297808f0862256474b800e834f035c29f874b0cd21da403f82ef10462df453f81a70b3e18dc007829d01c2023c0298055098e21dc4478afd11f518de2ec849314321bbc6c241a79d5e14cc0d38c6081af23c441186371a4201fc74a874b052a1d1406b8faf0e96004c14a87451046336c7d28eb707d617740b0816b16663b843af8761097e12dc4b0c7350e56095414043eb87da0fac69740d79f5e035a31fc8e910da18fc7a940d78ba2035c4ac46379d2a1d2c14a896114fe2fac7e5859f0b4e16ac5ba890311b22324007863711f52dd65ba8a151162229c457800f0c6f00d431b8f43040a1a7c7148f770d31348603f8e950e96150c17287690cba3de469088e89ef30a5453f8beb1906212274ac8f110463f6a6d3c58f13dd32ee2cf8c9696eb28544544b4991ae23e446383ff1fed01fe03f8b4911b21d2c335853f133e30f459a87bb1976243a5a4c74b0cd601fc29f899f166a1eec7ed4ab58ee21a8444444c7956a414a211c00f012a2dd203fc4230cd61d2c5a4807f120623645ff88fb119218dc34f8da7052a267c1718bf1187a3f2c5f585250032003c2638d9901c20b0c0294da78cd62d2403f890f11b230f465d407f8cd62d24211874b1b4e0a544cf82e3187a3de40098b330322061c7a2802500fe0b1c1928e951fd71dcc7f3c8eb0d42239a697cd2f0ae13de600c829517e22fac6cc8fcb0b4e16ac2928295001e00d40708053040a3de27e5c29517d62fc43a28797001d212e42588ae9b4f19ac5a48fda94ff0a6c53f4b498f762d22425c77114be313c3508884884719ac3a5884b187a108c46c890f1976267c6d3853f003132ee65d888e884719ac61e874b084614fc5be8f091f5f167c6ac4f098a5e14cc7d784351f952df63a58f09141a102c49d44238cd630f442580191b4e2df44588b830846221a5bec66b187a00646d3896116f93e9629785331ba23e924b0c74b0b9a3c2435990711a92258450c85709fb722b44778edd11052df6812859f10961d2c66d85731d6e2f2c7ed83751fd225645be87450a6e02dc14d800f0ae20f8c06c8fdd93ee18027edc7911b56313c8304fd985aa2c445214a5d91322334456885511060c9c52e4fd18cca369a06bc0d719b52df66818959012a1d14017812f16f93f3e105831e9f97340c75ec5711d7a15aa65dc28519753f2623983e71d553efe54588d29f6b064c3014faf8a5e14cc1f48fa59a0615c27d0c52f1ba215a27cfc53f0cde1d8a7cbc40f0c013e4676c8a849f1712442b74f898ad215c47c0c0d90b39394e48790611ca531a63a387b50e350c46188856f18d21d127bec2910f993de616183208f2f03843cb8f770ae1394e48088f91ca621d27bbc48b1c1d3dce3638b589ec3173414a818f0fa53d26011819712e93d16707802901b217f2799c6c7082a2cf2793c2951c1e3844163819700ea00a2791c5cd0d7641dc790c607024e180a789c24304153c2e177876496932d246f94f098cba1fda783c5af073e1eaa780ced91d0921e61cf8878888f111c14e80e11b0121e606f8759005e16bc43c8efb89260592223c703040a111c2ec8ef989261a72411c7bb104637ca76ec37f043d3b4e01780df0ad615c42588bcb1d6e1674190810d1da63b7424b800d04153b762498207001d35be3dc8ef51dba3c8c4ad8d6e9deb1ee43d58edd12b5368e0ca8da299fb33f454647f78b9a1fda779c73316332c643964d6f8df21ea25b0c2ed16c12f4e2e686b32055212e3dd865d17a635bc4254d3b8f7634ea4f8c4f113e10186030850a8f3712343cd4ed7802a3b5a763c0091d8d3bae3238af08eff1dfc5e84eb186ba3ac2772c5d9210d3b8e1708fae9db713d47bc4e4d98de393263ec6fb03b2174c63e89e90e9e1e9c2d9803504b21a7481584b313ca3bb43184ed381c23b4a3cdc39f0f353b5e2a390b69d9b1cfc7f84ec79e9203a23aac3930ea917f614a85fc9d03175c740477f8efe3e02760c0271e4d3ac60118f129d4f18d47314d15852a345235ec5cd0d791e663d98798835318e40d44ea18a2e3f22697c74b1a5d3a6e0068fb49cf717047e74e6d8b523c22223c703088d396614390cc947728ec7174e4d84723dca6c4c74d1b11392639f8fd09c871d34772498b8ea2262a604c5db181138fe17c9000856f1ee415b4b6f8ba22dba24fc5890a31120624f84809c670a5c7c54e0d80663baa677c5cb19dd382618790f29b9b0f946e64c6f847231ba6b4c2e71d4d325635d8c948db71b6c0d78a9494031acc5004d25807607d264ecb250e7902de3a585331d8e02da634c3ed0bb930f61768c6897ab30f447d4bd38f763274362884b0f02173c49f823504622cf47f28734905720ac3dd81cd17a62cd45a44bd38f7625da5a4c58d0b1e24fc4f787830462263639a8bb709e5212e5ea86c5143d) (ReplayFast.packedGroup 6 0xb4682782d115692f363ba88f9179722345f18ac69237175448d80349793104459989390e890b4658782d08ec3003c070857109aa13742cc81bb04f61cbc11c8760970313cc3974905920a23dc350890a96fb23e482790c896eb19043218866969306dc7d440af8e8e16a44ee80af1ee12c6e5e284971d7a009475a4ad5836e166254fc2951cf20d441148320945f1ebc0958ebd0ae20fa45f4496b8e0a1e524acc7470f6a30da48fc6f112c9127e24f85191f4613e47f440b78a9202da488d07519e116b62d6870109221c9c2b885d91e7d20de2e68ef0904701b428e47a58a92387403c82e5106e15241728911024e1da22f9ccd10d3233442f9869c8e530e843d2812b0ae21ca475e47b1853225aa37fc6ff1bd51ac63a4891e8b5f21141f488468a4b1bfc34e42c18ae215a40818b1a82ff01fc3a4805302fe16bc1cf8f071a5a3eec3d889590413037c1cf85af005e274c14a856b153e3adc7e7417f80a601fc3a487b508c60822041c39d1c85014e03f817f145e17542eb85d300a6037c099829c80a701fc3288a2f02fe1d2402987c1131e1d943b18d010b4e14940414053904601fc3288a2f0ba6175c2ea874302fe1d2468080e115aa00cc37a82491692014c2cc89e50d61014e295852100a60b043b44b4994e62f2c6724b2b927e2f2a56ac3a913a51ac612b86b0853b00bc007829d13a5293e5278034945f05fc03f87490ca228d45178a4f1fbd28be03f817f0b561d243288a35049a28bc007803504b61ac2517c7490ca228d40058a2e946b138c2738626945f3e7442349d39e260c8a128c25504a218a212dc25704b618a2241c1ff0d721a5a0bfc07f104605fc2eb85d31a0203844a584c70ae23adc01984831469131e07089d3129505fe03f8651144201fc3a48651098e0a6c4118a2f02fd2abe311872e953f2f2c2b54a73804a2f22263c07f0ca21d2426386f3108a189c2b8843d1e7d131e411817f00fe1d24328824d072a04bc06f84c70ae20a7400783e9135528d62ce820b021e38a20fdc1fb0641274e4e98ad4945f09341ca84c780fe27e4769424d908e27944b3862882ff01fc32888231fd234045108959145e1f044118fe900fe19443a4817f001e093475b84c7108e00d421982770dea3bca517c8231fd201fc328874902fe003c1268a2f07d205942b886f501b218a42ce8251097e12dc397424d8ad215ac06f884707d2003a0bfcfe902fe09345d04a2f90463adc03f86510e9218b431386f51a46082c06f89f917960c7a48dc43d123527e614a896a936735c442a495985363fd249ac033006240142b44873850a22120bfc17f1b5a00d2423c62d1a46189a422c4e109ba189a415c57101c20c544ac87448f2f13742364761845a38a233fc5c10cfd1d5677382488d630a744fc436f946a0dbc460463783de098a1b7c36f11e51776118832087d704141ea43c7803207b2188c189126a180215fc1130765062630282370c0105fe0b580df1fd21d64007416b805e00c477d40b785da2f32057c7b51d5101fe3a5807f0b521ed41e38cb280ff01fc72e80af016e20ac2cf807f0e9628f4419818920ce263c31982bf17fe05ac86890d502fe3c7c87b418980fe1d2c41980b70cba3a3c0c440af80fe397403f80b7105616ac2d3874b015e1f044198c4920ce0b7c5f8898f13c6148401a83110e860a640078493108a435c25e8a9e86232fac42486ef04ee003c0378ba117021ac412c83d2857f333448040af816e01fc3a58833015e197442340b7816e397403f42b597f2234205bc07f136629cc15a80b70b3e1f0462485ab0e960afc00980950b4e17740de8a19072609dc1f582631de60c446e28157097e2caa188c3930e960c441868319079a15bc3b08dd10a690c463a580130e8a0c4431787610ea9177614d80350e8a0e4c13b820102ce098c1f5c6d50f1e2ffa15fc07f136602dc3e08c490b56169c3a58b330cba3a3c3b287630a4a020c0078a190b9e0e4c13b8c51176a1ccc207825b02ae2d8c3ae4083853a038401a80530492042c041416b91a23e4446940b780fe1f045398cdb1d6e15cc15a89b30e96312415f801307d60a6c3a2816102d62f3c5a485dd072a0e4c04a8035016e14dc26b8571084a259c06c859d097e1cac319863711a23efc46c46378c6e23cc43888871ad6216231bcbff151623d44448873198623122eecb490f2e0c6a1f5c7c118921d2c00783eb0e8a17741ca8393181d17763a5800f0f82131c6e28095016e14dc2b8843b1c123fb215fc7c11892336c3a5865d0eca17741de839507261d6c01a859d145e426215ac07f1cba29cc03f82b50c6e0afc3a58a7f001d0afe2d585a720a60e4c01a42b58e960afc53f82b50d6e429c00742b5856a336a539ca3d00fd26ce4d9807e93c32234142888d155e2172419c2e913c11dfe0e081ea8bbb1d2c5998eb71fd2131c04a80b70a6e15c400780d907d60f8c2ce84bf0c01131e018802f01be059410584b10eb90afe82980e1072a0e4c4e58034856b1674126c0d9049a15c20d3c7bd0efe3a9206bc89914e622b2057c74b0cba17343598d970e8a180c29f82b5106501fe03f882b0b3e2fd4478407f81ae19a429f807f0e96208c3b480af052a37fc1728745034e3f2421a8431057e3c240098e530bba16ac01a8161098e1e5e1928fea898f0a5410180d90491)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1362d480af007e2e042fd804d082e104c07182b70f7205142b48f2d04fa28b401a8e2315ad05163dc861b163e13bc516872b04fa1b4a071c17101c60134288858b0ae60514750803f0812105c2d480af170217ec5fc801502ca00c427783a7195611d20b2cebd16360e9c0908dce828b01342d481450c361be437b8164828b00fc02684130b52038c283803f0c260e7424f40e38b5200fc026856901071e8458f404d8b5202bc01f8b81009a038c04187b9028a1bdc01a839b15ad05163dc803f165a0514796827d145a00d2131ca2f0069020e04181718b5211aa041c1711e5a162c057803f1702020c4fb818d0312208c7884083807e151c0b8857301c601342d480af170217ec04186f717f2005423b87150e9e1ca43d54083807e05c42b980e3009a16a40578b810bf6020c5fc82630c2604ac393c9290ae1020e01f8547006a020c4118eb881c716a4235804d0b5202bc01f8b810a8e038c2c3872701be0e7c28385711c021eac494871508d91c9e2d4803f009a127a283c0df073e38043d7449f8f4200d2071c5690ad6037c01a808389de1e5a026c0af0b5200fc019802f056e05c42c5808301c6002c0268ebd17ae0e9c235c03f0e9e14e478443a7828e151c5a740e3810605c42c3858b005e00cc2d480af007e2e0475c849707da0c44057803f170205c401785a901063ae42c580e3125215cc15b85fb17f2098c04a899684c7151c67d408382e23cb4138858b0ae616a415b86f9015e00fc5c085fb0a9a020c1ce81f70f5e098c39f874103460624393832518de0e9c397850705e6127c23581ed1799141e2a3851d00aa141c445890b120a1ddc45a45078a0e00542398873084a2cc25d2c01503cd2e0632980b096fb1bc43298598969f3b5c17880bc96632cdc47e89010d422cc2283cf3d164a44144398507179521ce4398b7c96631dcc4804b1d98de3c9257ac16f1cf1208e2a38822958b0bcc0f24a958cce3da2544c0b508dd24de0c981e4925313741f48ebc82e300fc2d4817091830b9c5e34171963a05c2425c18f1bf91c9e1ce82188e2f32b401f44ff82de0ab2160c5cb1d0d091e48385bb11f1076621983ee807f16a401f81d9015e1bac05887170582091c2e686b314021fdc7a48ba51cbe2bd47af42c1806227242c58f2d0b0e2e8464384f30e5e089c118822f12622302123c71709fe00fc37585a90e4e162c7968ba11096321c01984910582003c34c8c0300e63724123471789fe076405780b1007e1bac2d489370c2628ec49484430e2e04bc4cb49298dd624a4248858b1e5a39b45d084d7098d272671785690ad6122c0698ba1218124de2e686b314022ed430186970e5e372413a8824909713fc0ec80af01621c5e01f85a90e4e162c7968ba1006a00fc37585a90e2e1ebc39f90b48e4f38bc85981448e2f28ec12990b3126e162c2c38ba1170113fe01f85a90dd6171427f84830e7e25743d745ad832e31fa2b3c5cd031113fe380849112e216b20b8c1710ad5131e34c82270e5d00fe057803f11d90ebe6b787410f720adc1cb87ad0dee41ca01fc5a90e9e3bd40ec85a9075e1c9c0e6803f0b12272447743af8e4e161c79685a903b202bc2b3803f052a2a4c39385871c1e1d3c79685a903b202bc05884c71c3e3eac7d285131cf20b1c0c882f6807f1d3c2d48ef50e4e16242b9896b015e1c9c3a785871e5a15cc2d481d9016200fc1d784c795122ccc263800f0b9e10440c443af989e2c3c425403f8b521c9c79681d90b1224044638907116e223431d8717007e05bc47c8ac703260f0443a83af1a7100fe44688c703b2240431d85c1042214042a682850e2e05bc1568da90bd23cd439e803f09fd1c5e0ec8901118e18ec44680af01621d3c38b837507823764536827b034602147258e928e2f076448085c10e9e02bc30987ab0daa1c5c3078a95150e10940d188750a6e14bc74980b303c92a0613d819103d92726796857316621dd47a481970ba2173c19288c1958a003a2b3c39701621ee413e87ad0f561bdc3a084f30ace1cd2263c0e1098e2d3c2b884d50e5e089c1188e288e4f16a40ec85690ad63744393418d8ba2063430147618c6a18ec46047278e9e3e8429b853d1a050b461708e0a83b31d342d481d91f760b4451d87610e4e19244e485111c0d1d860ec8c7d0f72174c2d481dd1f760b4451d86fb0e9a42cc3b085730b163cb45d08c87001e2f744b5cf4111dd1d8649b8fba8e4f3eec2e9874d125215ac49b812b024e0932168c6fb0ba616a40418727150107662d4874d03b2172c37886490c2628842fc824c83b316a4378861303b200bc2fc865517fd07662d482d10de2184c3b0903f0b0e3cb42b981d90f7217ec057896b006a27942798c371912094c2ea8d010e5e3af402582370472362c5628e9317f125ae2d4874d12d532262c38c370baa186424b8e6c986f184c4f2858b0b521d34318843f1d7a2c14549476185a21bc430985a90ad2334449b42d18de207643dc861306ea17ec2d4874d0106254401a84410a6e14bc042853d1606340c78180950ad63d7c00485730b0e1d8454f8655179a0b44536888c981f23e44468b4310e928be06e8ebc8bf31d340188a2e847709e41e581d10475049e2fc812697ff1d34018812b1d7a15c400685d507d2359a5fccb3120ae23e25e7c9a311592ad64519065116d) (ReplayFast.packedGroup 6 0x11d423984b51eea218401445f9836e09cc0f545a98efe00cc017827303d627941e5452d85ce00545d8847508e6050c25a85079eea3eb401444e5811a05045c342a39c4e05dc60d85bb161e29f458582a306861cf43ec84fb0b0512962e5864d0c01127e33185451e31123603d82e50a923cac061445d89ea2392223c74914e90fb62e58baa873707cc340430b91b2285c47d42658d722f643964263832e180a101c64f1a25077635386a90fb1051639e8a1b05a5045e2e58fb8822b050425240ab8cbe13ca01fc5a9015600fc48f807e81bb426c10140ab815623b2057c0df1d7902ae2d480dd01562a4457387b903b902ae06e80ab140203740a280ab022e0374057874f0b5220ac599848d04c903862e586490c4d02ae06e874f01561c0424889cb022a25c406c80e1062e003c5d08930815703740558145872e02be37b86128157037437b85a90e9e0514297899701ba00c41cd8013012a02ac0598f0d022e00fc2a6861315ce098c14d874502c20b240574263807e003c493848d0f3615c42768f80828b0e6c01f811701ba1d3c0a285a90a9a10d427284dd0876135c30985690ae20e5c0588eb701b2038418a830b04ca167425f872f05021d140b08fef015f098c47488ad0ec202ba1cdc03f022e16a475780dd0062051468284410e0a246c1cb8e8104cb05142d4803f001e252c75b820b18162cac71441dd95221c2c30941178b521d3c4ab80dd81ba16a40a28035022e0e6c22e411781ba1bac08b8145006a037443c88990e9e16a40a2803501ba045c24f812f007e04ac2b58571091616740868ee506ea0772104c1b51b11077622388ac839b02446a640d781ae23a208bc5a903ba03762d481450e9e00d42fc86130f56099438a870d0f7208240e68507007e153408b80dd1cda26ac297861b012204a458d854b0ad60fb42388573002e14b43048d1302de3d044f040dd807e16a40a2874f006a17e43d5861304ca1ee4104870d039a1b5421285fb0c6210c458d8ebd0a6603742a0800f17de18de55f8a5c8c6310942fd8e2d13fe18022fdc8e9164a183c31a88e684cb16a40a2803504ca17e6097812b0e4e265a287c4c705a908263a781450b5200fc81b87ab0a0e1ee401a80df0412003475e45078b5235da24fc6eb0f5d11763dc90e688af0a34614444791de0a3428743d382c606ea17ecd6902b60702132c74d0de21eba0c0c1950c11045e44a90dd022d02be47582f911de239c72086a1161e29f471385bb14ee2fcc49081811b3602ba109c229041507160ca82e10589053e466891d11cd05162d4803f028a01fc3838964828b23b40a787030c262f4c2d4849f05fa053c38182b70c260dd4573814511d20734129874f006622640e287a30d3e28dc3978cb715b628ca0e2c7030c262b9c0a281cd1476094c12e83750e9e0adc01988f916820a342dc863505aa02144cb85330886117422b81e714063e120a2c5d3028a1c64815414f893e16a40a786f905fa184c12982b706ea226412e81c504260a34456832b1915084e0e6874f005e00cc5a0828d05aa02144cb853307a6110c22e854103d6079c0ca82f2838b00fc2d48033038a2c942a6811711d21d3c01787f3120e23e414686350e7a213c16a8085132e14cc21283d308861504307885d0db2022479b41c58fe6228a08bc8d7112a234c454832b051a35743b986a70d52045c180414f807e16a424f82fd0df2184c12e8375056e00cc3a7802f088e2c6c75e8997018a109421c84eb04ca053c3f988bf0c8223e20a7c8990fe622fc47c88b7156a091c1ff828d04262a5c39e8449109e053c0e2880289d7172c74142fd8b522b8417e43d380160f4a263c89906ee22b224fc39d0df2184a235cbaf12e9099646b889511520cac14682650ba6143a17ec6f901621ecc17e82530e5a369c4bb432982c2067a17ec6f90f661eb2109c3290762084c17e44478016175431883d387d23ae21b8c5d30cb21bfa083c3cd07a63d647ba8239020e0dc2216c33d0fad0f9e474863b117d0ebe3b088c3074f1904479426591a6233c53e88d684c7234c45488cf10fe29ac46b420d979e22620b8c2650c6d038e32d8ad4815f0fe46dd404d87ce107a01fc1711e5a0134375858b1742321c82185a9007e02bc007874f0a72024c29940af809a02bc01f8b8101c605c43758f2d0b162e8401a84ef0922131a0b8c04d0b521bac4e4907901c716a4057803f1702013421686eb005e05c42c58f2d1742038c821827110721cfc397853915da14cc227904082e30134223802f0b5215ac5eb803f02cb14e428d4145805e00cc3a68fbb0ba60932071cba121d5020e390824f0d2d01362fd803f015e2e042d4804d01060adc3dc80e3082e102420983af1eea05142b485711e5a09f4516826313da2f041e841479b8a0f42041c5a908d616a402680831e5a161c01f80e30812145c0b281470c361be437b8571178a27b46e784551cd9051e2d4804d01063cb42c3803f01c6102428b8165015e2e040a384ef0e161ebc3a08b1d13321cba0a3c5a9009a020c7968587007e038c204851702ca02bc5c08ebd028e00bc71185f901ba048400787af1ce60a5c0c58ecd041a0b2a0a3c40916363af428b8f2d0b16051c58280351b9e2c7413884650e5d059673c8a9f03163cfa071c03f009a13ac0b84083807e16a42b480830e2d)) (q (ReplayFast.packedGroup 6 0x7a63a085d30dfe12cc6ef83ef03b2188c00c81e892fb174c32a897d0e821bfc78e8a1a92fb0b6c163897d18de12f428f4a1b92fa1ba46ef4a178dd232d2501c6e90ba61adc39784ad0d292806069856e93ff288401a49f98aee23624f6c43f07dd27867ac839507a1276e0d58b369397174c67a49bd8b6216cc21c80e3006926b65d28ac4933f1bc46474999935a2c424cbc4bb021e166a168c2e1002a199c0ca82d11bea368c51f82992105263e17389bc92f3173435d89778f0218044b9c4bb143d25c625e851881bb1eec06e494b8a32146c25e862a81bb0d543c2894b01ba00fc2c4805292970d543c18785097e252c14a800912e22c8c0148d1500963b024b8c023021a36fa06ec3550f061e1425f894b052a370c1168b4b00520374086815d1b7d25a614a83551eb6385a4a5c29506aa1e0c3c28991138a1b44081909b031e17f2494c57f0d4e1dc21a3c2ad055203dc1128346899f27f437084cf0c29249e39d87370c7a2a1c3c68944923f18f4584491d86aa2b7a48dc6bb0b9a299a489c2a91a221f640bb84fb0e7924162ae84a10ee1230611381e690f313d42bb8946894b1514252449f893e2102439c6c51519218601181ff1e1d21763df8bbc909f147425d8b2e908b173c2e884171226003a41fc7c118c520f6427828d11452076048808f149e003a3bbc77704a21bd458c47f18ea214ac09888468f5b0c946c947a582361eb2357c74b156d02fe29d82e5091a01e43d280bf01861ef46a0467785c6111a23ecc91191e02444b744058e8201ec6f743f586be1b146b142a588fa1b6433e42738822147c637860684cf13d46c987710a12089407b84a90faa1f3c01087f1103a20f41fa840500c60a9413382730e791016001803d08090fd627a850909520ffc1fa86af04ce018c01e803b0e7a19dc76d42678a1212a464682670f8920ae597851d0832166a3d2c74b0a9212343d28fab1c3a12ec2cd48038046166a385c1f10609111e22381398ca21d2408d898f11de22b4657870711ce046c3858b0f11d5046e38386510e92263c08d82e3133e111c29d847102fe200c3f98c71087e04e2401c11b05c6111c3a48651133e14ec238817f11320a34634898f0e2e30f429f80190ae6243c3c886d51006208e0d182d2900719440f58ee90b3209d468084411bf600d23d8c5d50f61046e2b9811b0ca220346f28b2f00e63fd400747b187c6291a08dc5730f62046c3dd8f628f6315cc01f87b519fa11c23d6c11b1b2214fc3838d1b119a236c3cbc4f50f351c2e2e989f882731d242e98bf10e15046e3288749131e1c1c74588ad11e221b442a88cd11ce23bc1bf87ad02fe2264146832b0f2e15fc180826917ea275408d81388f5b19443a4898f11de1c1c47384710f2d1e6e466814f0a111e5e4af8771161e1a7c47585d30dd236b431483d30d2d1ca6190831b0256360a38bcd171c7e290a383c7490e2e038432887070b9600340c78c7b0e1a318c59a89728e2f1c5c2e586510e0e063c3028749001a1d8c2288c6312e51c5e383818f18f619442e58975052e426c3868c4500f62cba383c717087e172c328874901c21c1c394477f9c7e30923bbc25114811ca62e58a4501c11c8601982808e2f172c385c7b1001d1c1e38d870d1a25092e6a5824a8da7090c756831c80fb2fd42cf89dd010a1b4a024c53b0e96012428d851d0976107400583e318420254098852e809314ec383859f1ee227740248fa300fa0f8c012841c8e0f14ec3a5876905d222b42e3853b0e961da417480550e0e1c2c54e833b11dd1c2e50a887a8e0f22e44478e47121d172629a852f026217222fcc5f91e051b4e55f8fd88d7309241d445fb8a7617ec2d44681910622b41bf8a6c8c6315cc6fc41fb853607ea2fdc5fb0c2518be80880288c2714ec3a58cf313b917ee29d85c90bf300c409889ff1ee1172678180950a36002c2c8841c8b8f19ac3dd8c628b531d2c28e8fa30092002c4ee90e50a6913960d58e6888531b144f94427884e10a448c44a58f82276a238ceb311dd0bf6142897884e734fc2e386ae84cf343414486af0477172439e41b398de3daa0cfc845092d04e61d883b304ce04e208ac029138a2d6205cc01505ce17e413f8fcd1ad200d40a080b9046e08a411a823b0a822a6205cc015000a09fc1738fcd1ad206d40d981410052067c13989690866102c23882fd022a0f54097810b01710bf638f84a484e70b9c03484e48367009401384f1033e10544fb8aaf08e102363a183ee800b1504002406b85ce005417e81ea800b02341738015017e23040358141000a09cc0d98b010a6109ce002808d1f0d001600a80050cda3072002c08d1182050400a82e7017e01ac0d98b01002a0b9c04688c1028206cc05f806b04e600142d441b3830e06cc01a45a9802a0b9c0468c83017d0016006862f1a1214d43a7874b0b6a00146cc8fc1107d14b625f859689b716c4576427385ce01d40a18bb0811b19b40488541011a14b41398435006909ce2a0852d04e635a40c3808f16010236046854105ce005403c8075014a16a481a84db086211ca2d4c00d030e37d45128035086a3aaa26dd035080e3dd401482790b5102362a082e7002a196c76285f9011a00d421b852d08ea11cc03c903509b6102c7e489e6811b196c17380151d8a1504046812f0282003c5d8843300ea) (ReplayFast.packedGroup 6 0x19443dd821502ae3dbc4684157842a1eec7b7821501ba059c0ab8461119e115c44a421582ce055c0098651042a0fac1b788d110fe16e455443eb82ce004c334865108c20fac2fd88d087d72afc10a8157185108560b380130cd2194423085fb119d069e5fe8c0c82cf059c81783eb042a059c00986690ca219ac23081a709362afc1428bd11d9221f224dc461002619ac328866902ae08540d38c2907d7118447342158026059c33584610f760faa0d3c8f30936230a0b3c2b3002619a445f816701ba085428087bb0026150c0ab866b08c2069c6f88573144d150e06e80130ca219ac23088f30f3e226a24dc88710e2191442c4167877a004c335846102ce22bc432887b07fe34f20b3c46111ce220c009866b07fe11844368285035629bc8114157842a004c328866b0e76126c159845d0b921c3c2a184f50356055c8178a6f1155055e2a184f50026085424d82b30ca219ac230815701ba059a2a1c0130ca2085424d870f08c2189c159866b0f761ac445485431fc20fae16f835f07d61e0a358c45d0e7629122a1c49b002619ac32882150e1e3b6433486b10b9218cc3dd8c4915e2150a387c8df09ea2342358c8bd09ea22ea313c8dd09ea233a2e4c86b09ea21a22a1c85109ea214a24dc9bf0617126c2a4801308c21eec3a586af0ece0c2c2cf89dd0a5e02a428d851d0b22337a24dc7bb002619a432884611ede17ea1e2c52f0a6a17240988f030a390c2e00986510cd61184159830b110a21bc45788f31d3e23ea185c30b077b004c32888e88617004c33586510cd20acc1de8883061621940d5877f112234f41b78a9a8617004c3358651056619a42308a151aa60dbc1859022877b21f443388a711863a7c4644215802619443dd821500fd0dbe3dd8a2d14ad069e3d28167113213d4538416791ca21ac44b87e311bd055e46e886b1102214c6b588ca812700c4017870880271eec3a587650ec6024c1e289ef00261e141b18f630a860bba049c74b078a27bc3dd80130f0a0d8c6f98d3b1ec6171c31b401385660f1400987230e1e27bc08481030d9a2d2c49f84610d6a15cc365869f0f761d2c59a87650ec61ac42a1871b106609dc1de81a7157e286c0ab80930a42166431381670375055e55f836f02ae21fa1b7c36f153a22121b7c36f164a126c27a8a6112ee215a24dc8e111be2c244354093901a126c5ce8035026a149c0498d010c4d1c6e3dd874b0d620f143668b4b127e15cc4be87bb0e961d8c2a186b11e15004e1e286cd169624fc2b987bb0e961ac44be801287a31ea409987a680270acc009415791a2233c55e8868812b040c6e9831d02d2082a009c3c50d6a118438d874b0d621eec3b189ef021231bc36589b50a861d9417783d1012a004c83d40959b963bca009c3d102ae278401a8bb90026025429b84d712ce1cca4dac7bb136925de2f48a511fc11c6e3a586b10f761d943b183c513de04243668b4b127e118435a8c6f0e360bbc1e8853f12ee25bc1ca8abf11d6236c4738a5b119929465288a9d9112296c4404a5194c2214c52d885a94372f5446c49779de600cc2208a210b32175c0dd471b8a861d8a358c7bb0ec60f143668b4b127e118435a871b056615cc3d2853f0d621e6a4b9cb250bd2239a358c45d15fa13d446d445d88ba23621e2c74b0f761e043c1810f0ec60f1401482310a7e26321e2c7bb0eca043c013875b0b2212dc1e2896114361c6c1b444618f76197436284610d621cfc3b287810f06043c11883c5005212ec25b8b3d03ae2582358c6c50cba1eec4bb465792e61e02230c6c50cba1eec39a86570d8a19743dd87350e7e1d8c3c087830eb6043c4c6802908c208d459e465794a2287a317c53f0cae10e435884e70c5d2a5632f8f729523104430344a385c2128a296c7850a5a1e0a546c0751961045e21f8116950f00342e88d7e9503103c3034a7786ce27121f5c35f13de1b3438e83eb17c929d62e58ae294d70a04397406f80de003a368c6d104c5299e528896094bb113c7f14a459db229ba49cc74b0ead246e4b188378976246a3aac755049205a449c40a18a8a20da033c6690ed100e605080a30072019a521c66d1359290614a8320947f1bf45df4a3b80ee043c28d4a2d9eaa1eec2c88df2944f251c4664a1b82fe16543dd8a1a93370c8418d812b075125f6466874b12fa266a512c9e918623d7459f4a1b919a05fc2ca897d0e9603742b9899b91b613d4441850b0a12017c0a78b6110a925f63a58f9e92a73d6418e444d840e11322e1c5c318c9230620b8a94830b061446090c2908f1024236462f9a121fc48474623946a211a2d7c5d309663bb450d408d811a0b12283c741058910ce1ca831a857b14dc29984390a9507a60998b28820f041c0ec84bd097e254c0f485d7175509e632a899a83d3041c0ec84bd0966003c2ea827883b30b6c6098f750c5d041e16d82970532195400781e9137e041c20884bd1a3e141c03c82bd0c45041e32a8299052e1d0c00782db04fe041c25984bf03b2147c03c82bd078d041e4df865503d22bac13f8d1f0e820a6414b8743001e0b6c7ba8507005201e454080190866076431385af0e1a041a13ccf9d07dd041e1ea8125020d07a64be82bd052e1d0403d807900e6174c16d800f0c4607a4014827903da006421981d914371a143134623897a10240148019144d))) (q (q (ReplayFast.packedGroup 6 0x3382224c64708912b8e46c8267121d2b6e19d8ace95af3cb427c82431a06277256acf3f06412b1601f88f0957b41ac1ee856e926b3adc49a494981be252255dc65501610af63a882bc956f15042378477087202c24e4c5391f5632b428e8bdf002e0e2c014843113912ad66309090940338cc63042938b7e0a4a079c10f021628042499090814703cc07b80a2955701b428e4a5b801a176c32c498b8d4e262a22acf3f0ade2be427f40bb88aa02ea516c5cd192a1aec6b986011b9a105420580331b9219621b5c8fb06d621da4e7c6690f82317a4e4c4b708dd2716208879e935b146c28c80770d8236e2139c07904e5253629d8b0d136a16a245ac53b0e963dc429a813114591c6e036851a8cb31a5c34d84e10929126e01384bf12c112361c582c686e314ec597871b0a390a662ea85d70715067e1728549091a126a08dc64b1881012629d8eb300fe046c29f8a5b1d6605fc44c807f11e215cc32c83710092172c14c8a21176a32843a583710092172c6f68659144200d450c84eb08c2311485281cf0ada1cbc363819e86e319643a585d306e21ba45108a19139200d243dc6e90d2d17be037909089ff13fc1248e9c89ff037c4a644e5911e092e3f08d6519d508ce63986d2845b21ec11988b50ba2173c28c851d17be40d402584e5045a18243318e48845b1d0c34f8c6f097e271401488b7045a0c8412544e58e7e08cc45a85cf0ba21474036804b0a322f7c43d85cd0e8605bc2f8876905de064c5a588b706e6260c22b88988467172c4588aab10f60a1411986330c76229c20b851d17be01544fb84ff0c1108ce3a98aab10f60a142e588b10ba2173c39f85b709ca146428e8bdf00aa01b481a8e49139e068c0d5886509fe199c4d68609097e08ca272c753155621ec2e588b10ba2173c20b85f70bde39240428c6105e600646cc84e510c92aae3a185ff10e2147428d85f715560b2a4e7cabb145d09ce1398197139e147416384111bc909ce16482730599019603280011a492abe49d82c095572b4445b42738e8609cc6f245ff8bfe27465a58365155517fe4e889c500f60d9c28f85ff08223f124e8cab5155e2744438c5d110e12ad628f8aaf88323ff2555c593169627140cb8aab05961d0c5488de495572d2c0cb8593138a145c3038b6f10e12a762eb874495370fb4324880d12752a2e3a78ae70f520e7460f4a7192762a4a52dcccb02fe2262528c1d50f21291630286090ba2173c4fb86c9069a003c22b4185836a0612517ce611d22412a30cc619087e3ee2516cf03197e107428e4a2782160c7a512c22d063d286e2be87d88c63179c3b883f10c6127f63a78c1f0f42073401a49eb85c2126a423c431108d279e7d88fab15261c6e25d8e1e857f0e0c15f44638f6a118c1f5871a936b1d2c29d89e293171aa45bc8dab1a162a2a4bec57d173125de2778034924b037c492470992de27942cc43a78ec20e9a311c72d176e1c22133c57704cd08ee147823a84f3061c13c408f8ea234242978091011e188a40ec4b709e5110621f84410ea220724b4c27d0051259e1468cdc92b71ee43788397175104a64ad81290011256e75d812901c924fe25d841c8dc327f43708d86827b044c09e48e18c9e02c246ec2851ac122f61a18b950ee922ae4e582651925225e768872e911f168c1c18792910f194441f48858f8230ca440cbf1071521c62e7838a8c8b184c28e41b38c8a06cc6f8407d8a761d2c03e4853884a27aa03ec9af106601f208fc177023e343241ac7b516691f5e40f8ea70fad202e1c087908f771904713426784ce363a08fc7370e76047a3d8c80b03611e962ea85d720691bee29c8ef08cef00fc69b42a5801a1ec214cc00d053109562e082a481070954041429d81b60a72074c6770f49035637d8aaa801f035400740db81b6003a034c069001d01b6036800e80a30144007404f809e003a025c04b001d00de01b800e8017002c07440e580160392004c00901c915d627a85748f3f24ec50640a18cca02823b3c0551b1d1d96602890e8e47307c297471b8e8e2c9a00ecbdd00391c3e3d1889880e704345a5858900e608a44b445038e6e1dc428185e6846708cc01446af80ee162c28d40bf803602fc3574701805e266a358c64506ae24f462546458f0a164c591462f872e0f3a313c7491c79023e0478d00849b04cc12645fb8cba1da22e4cf2d0a32146c7e384130c55126e03c8d3280cf1514033405391d220d4478404980a614ec02442ed92de16620eac87b06fe223a024c1d500921bd437985fa8093014c1768048886f17242b88ae51f450bb631781d59afa1964176849b03aa17ec31341d5886e16640ea84ef08e917ee68085fb0069126e17681b71f190bb6029804989360bb432c803f00910bb62a482ed1af9189e31789e680a701fc3a48833007e014c00987f311dd17ee2d585c9801600c451741678e860a5c0b345438a66349c05d449b8e92380a230c43f17d10b0e085823505860da222bc3210492082a12ec25d037d0a66332829888473acc52f43eb8b621bdc57343bd8e021c0c01a436f8f6a2892185c6f712b50ace006800b0e9614fc218852f0a6a04c421142998ba23eca10ac1b51315059e14c8f9d148d055e6658862802708541858215077a055c0b380130cd61eec45482b30d5e2364780887e842b40bc0abc1670026) (ReplayFast.packedGroup 6 0x1d6e41c8f7505ba0b1c7bd8bd715ed1c7e2a087e90b4e1b9449a8f7a8843150401f8201082a3dd433d88390fd2001416e8097001a053414b8df5100e1084236875b109213bc38f4839812216ac298471f806a20e413b871f07a9212679e8e15079223c23adc94910f625da33dc03f0a82001416e80970ea6109421c8431016237943178df508ea2524455441584021052317cc8308fb318405e4415804e150416e8753170213c420a8349052a252443d88ab143211b425d9118882b00143a98b81082a150423e8439101a37dc684441589e21d4c5c0803f0a82001416e8097082a02f4317846d084a10c450084748c5f009475a84af097615ba20ac4f10ea62e0401f8541012e105423a842508da12bc25d90bc882b009c01289f7152a10541cb860888eb3cf453d8475051a248c56e83890792358426984b9800230b223ac89d1136276c43143c9851a248c56e838916222e5c6b084d3185a00b4022804110221cf45aa8305042e19ea100c52d0ea600fc00282dd028605045c0820108ea109421c8431086a379401a8277079202d46418df51e7a29ec25c84f1156e12f441c872f1942385225ccf750052062c16243c98862379416e8ccf028210d401a8277086237943a98b810402050c2a0800505ba13c431783c90b3e14cc0568ab7095e12ec6ea43c9858e00fc19283c90e6a12e434f86d50f1e1dcc487462f886a00d413b84311bca1cfc1ad8529152a21241e48e450eb615aa23acb81040205042a082dd0c5e09dc47184f108ea11b405680b5097a14d439a83c906b5238e0a185410fd20b747ba859d0052238c166835b031614d40568eb518c2304423948e38a8202d405284730a6a1cfc7a4836d2179232e2a086e50a6202941634201828222ac100862f943200d4277862e84030a541a482dd072609245b981f7040a08047a282c71e7e13c405a8aa51f8122ae14a8349086210d401a839304922dcc1008f3e8c5f15048478531016202b423a452d947a0d7c3f480050a590e5e0b08c830b9e066a07ec7b9007e0b741a4829513620e5c31780fd0282039400488a199060b1a317c3490c5d14b63df83f51d6214b243dc39316e6093c1e548378316320a0aacde50a8e01e40aa48078bae1d4421c8a230c5920163a88a468f9f173c54a42b7856e00d23a4cc5313191d1e2e5864d0df51b4632d86bb8872150404743318f522b9c8158c1e83cb065416d827f0cc237d40f681e506ba3f4c1988cd9003202d43f5435d85b619840ca827f03da37d47ba835d0d8e25d430485cf1f6e105464180188cf314e4651464b8ba2173c55545e3851e3df2068c20703fe036c0688489005111262f184490d6a1efc3c186e90d6a174c34a87bf12c626822f1c6b50f7e261400988f70f0226444bc89a10cc212c441b44498d6a1efc3c18013069e228451e84490f7e30bc46a84f50d6a261444588ff0b722c82225c66d1c31112600988e2883715fc61543c78a72105c5ef438d90e2147a197c27f065d0cc63338195058a1d0c5148de4865f0b9c6ad43038cce3c62175c00f00510a1e204851882cf1d040b342639fce1dc2111c6b3100d07d664a81f50da21aec3008d73145a12bc8388b4b1ff907d67918aca8307268442e4155881214720a8c5cd04c5046616d8a08819f033c2be857b0fb9033e3ba8771067e1aac3ee4047892624ea015c04911e20cc43ba832f1a960cc43ba84ab1306088c14387cf0ffa03240e183c70e7a0554015800102a20bfc181838d019d00ae4c18d4b04460cc43ba84ab0fba20443ec88050f9e1ff4143818314fa07d402380cf0056046417541559306352c11183310eea12ac0aa8a1a87bf3aec29b415586621dd42be8d4b09560a1c224815485d7338c2254155878e1cf2077c5cd210901963308e18809300fc46d803f00920cc43ba88ed01de239c3b6847106621dd42be85011a9612ac14389830556088c3ee87d910221fbc224873d0b6e0f1c0aa841b07e2105c45f82eb00ca07d400883df18690bae633867905d511262a984fb02a239621efc3df089103be01f80ef11b50bae61a830281df0cc41438d4b0eea343c255857d1225012607780491a963f9c0ab83310eea15cc17543c784463e542f142eb8e8e1ed47b686eb0f520dd422581ef0be637e2077c0ef11e1055e0ab80ef1589012617583c7007e0122313c4191319093651a824c878f0bac3b68acd0a7611c2175c3310eda0a1c32e8d4b0eea260c155869f0ae605bc02a86030b96146c03f847081df0bac0778331115a189c4738b1702de05f41e3886c8c4f03bc45687c1189a0bae198815700fe21ec32587490f82239c31382eb13651d2643d87c10bbe055c03f83310e92174c7f5474982ae01fc32885df0e920cc417c8d4b1fd61a7c37488aa8c9721ec0ab807f0e920cc417c8d4b0d3e192c2ef8feb0ba61ba43e08651115722ac34b464b8662352c34f807f119e192c2e58c5690f703bc45641578eda11c4566404980922b32077c28712420de452f869f0896281c0f780ef0bbe3f9c43d880702ae234403f85b915ca232a0abc0ef184e1e2c15082f902ae0be403e487b866214046c988db00fe201e2e9887a81df24841438379197a297c2558a0701de1f744c1844b100e05440c181c301910f1e3b5866b05d209fc2a48545078d2b962a9873c8c8f195470c45e38bc6)) (q (ReplayFast.packedGroup 6 0x15ac7af87270b0e2a7c2898530815302cc057800d01be02a42c488310ad62af4243818d1eaa1542054c0b301be00bc05480b194321c9c7b840a9807e02cc0548127015e003406f802f0f8628642b58f5f0e4e15cc07987410ea2024c058812306422e6c113872c824702cc09380a9007e037c0178a190e4e15ac2b980f30ea202c40498f5f0f8608c411c872c81e700fc4d5808504c622343b28a6c816702bc0b584930bb220c479681ff214208e46a140a9815e003406f802f072a03cc4e987410b561c9c05481230a6d02a61ca8925024e037c2d5856b0b0e1d745c48f5f044e03cc0188571163e0d2c057800d005e274c141813513c20f2c04280a9086e14e43af801905ea2aec5bf81e6815302cc054851c81e70e5405780df092620c477e8f2d03fe1d72057c0df01e615ac0938f5f007e24ec1218395015e07fc380823518de0dd40ad81610e7e1a5c36a818902da068c3108791121a23ec7eb8902831302bc06f80f31ebe07fc2b5803f1276090c1ca870118de058439f86970daa056c2c4812706a208c411a812f06ea00bc8488513204219dc0e08a4311060f043c8836b1171058606f80f30ad624ec7af8243015e04bc53f90910a2614ca0adc0df01e63d7c49d83a5048503ce057893b026604c427c80f3106102be01885ab015d049e06f803102c2049c0ad893b032e090c191873f1e5a3d7c418813101e6125c14e84b302ba3c82079c0df063a090c245875901e600a20adc15b0d6624c40ce81ff1e59056e20885cf001a058409380df005e274c14a815b031a3d7a0adc18911c2056a0c6c00d005e3cb410588310a3e350c2438f5502163d641b9416181be00bc3a58b3302c23cb47af88310266063428f8197090e124c014820b0216350a0cbcb330f3e0a720c6c4110f3e3f1a0b0c74b01be0584208893b0f3e388c12141618e962ccc06f83a504861d0c14a81890cca056e14f860704722892093c0df02663d7c0ad812702c202c40978196824f037c0998f5f025e049c71184110d6624ec0c69090832f06841f6843f1275056e06f8395026615ac7af815b0a26145c0b080b10c9a065c470801b05e22a620cbc0df1ebe15ac28b81610a26162c7488e61086e1e7c30e86bc82c300c40c485670b9e02ba0adc587153e065c7088ac30a2e21c44708604829b1aa435387d48253063c68340c393be269a060c1c90396086c40940bd8026231a05ace051335029e1a48432814b2dd462a886e811b17542eb8ed480131fa4296820100120c94238877511dd002616e8009011a10c405a408d85ba002428382cd014a150429a80a7011a02d66f282c4811b101c23784ad011900260528027000a0b74004819b0f9e3794450400982de02943f4852d0402001416e8297031e05740ad8161001202d45d580bd0a521d1205ecf3d0b3e150404b80bd0182030c20a84f11511030e278846c81830fc425e84af0d362c9480485eb17fa1e3a05ec1df183d02d614b8b76815b050404880bc80130a5c16e82c702c205740c7829715260a5c0a6800d014a009410087e9000a0b7404b8be7015a1d440048321016a11d421288ca816b150404b884908ea109429880a71d5636bc35b908c815b150404b8091086614c4212843908e90296100854105ba030406180a5025207340a085b5183a02b405a835b0a69073609480a50402030c2a082dd039a02f429a80750e82141c014822f0452062c1e5862f0266039411b85b4839b04a405282010182030c29687e90b2a150400282dd012216d460e84d909ce029c23682cd04de00a40e681111bea102c75d426f85ba0b341178f150e5d08de190907a8253029429682010182030c3f48541000a0b7437288cb211e14c404882c7058a3dec03a80a702de08a411b8197045e04a42398f3d07960c841f8836d075628dc59290090bd64352052c2010182030c2a0800505ba109421c8431086a09bc13b814300520294299835b106e141a052c0a518c2062c166427785ba025c3178df508ea09f40488035072609dc1e5427d817a14cc03a901f0a0d09be16e85b50a56050409980bd079601d44b440c385ba030c60f8399056e050c014826f04f90ade60f839905ba1ee41e741cd9cd6066a061c74f0a822bb40e682b6818315040608143028200a406183c315da0ade21a82b68787050c01482dd183e09bc1cc827d8f720f32061c1410402001416e80970ca6197c13e80c3079a0f0c2da803511960e4c21284748787150421a88cb07aa08dc6d240c384fa197c32987e90c6608040a08541000a0b7404b871907861c4406188cb0b3e16d426f83d504521a64592842116e63852210c28d15ba117439e43d5859a141c052853485ab04a429a40c38e22197c3298425086a11d401a84cb03ee2ae2060c54105ba0b54218843508be18bc06080c3012201d401a802904de062c1e583d50e32427a16ac633040214b43f48541000a0b7421086e515da423c298852f010a0b1c1628f7b0e7e01d41148237045e04a41e583d506420dd438882d50d2e41ba210c2dd012e167c20a8c1f073236ba20acdaf06ea1e4c57188e484031d4c5c085410a5a080420a8f750cf620e416e84210c5e1c7c01a875b05061d0429a808504ee2b641e5475b85ba080420a8f750a8214b433d8839084218bc38f803510f61fa43ad859f04ee0f2c1ba803f20b1) (q (ReplayFast.packedGroup 6 0xa545f58a7f0eae2bbc4409091025e02841de855103fe0c246df455194821a6478e8e0e877b0ef46c140a18d26290470784b1095e147a023c03f015202841d4804704b22904707848b1df902864078f8b0922161c79685711eb207fc2a883210e8620b2023c74b14fe02a401f83a91b061c0c2b784931aae18e42e9874b14fe011c01f82730a760282381c03f0e9629fc0238f2d2086355c3aa85d318de308c2b0853b13ba14bc6308dd101430284177806686e7043c1b946398a921c6a259c5db096518c65928fe711ce23a443686390c611af63b98883067622b223dc47f08f624b217fc2ff0a351a0e35985cd0d2e27cc34a8ed11f8519ee2ed8e76897312a463643c993aa0a3425c83c88cef21c42fb8cfe871b274420c838c85731d0c6f282b91501179639b85e48cdf01e481942098bae0822333c5cf152119963d984588cb31ac43bc8a0503fe2d2a22ec7a912c625021acc6eb0f661ad4547845d0f523d541ac873f12c6301a326c7510ba60dd44078823147d18be44b869487bf0d2414a82cb058e0b6c0cd435f8bb6176434984df09ba0f7c520430b8e9e1ee41858c1f0df237a2185c7b90e9e0c2a061c7bf06be030a30ec35f10b918660448a788bf32a2c3ce8c1f040a101c6e9899c83f7164c0fd45b3972e3d32143c7b31381027609b8089013905a614381688467199c1194377850e072a0b8c37702e10bfe4d6806c82e30a3419589a318320bfc0d181708acf367c32c455184c24202296cb11102e021c4aa42eb850a2e5a068c20503fe034401a84851c1a0baa1e6c27f05b60f32293c9c70395141e2b98fb089ff16e437087d6802b151c00a868285a3065421082d089f302243f044eb86fa245a265ce65051e0b4a07bc0f7068912f6481803f11bd018e28690df00c512ce14d87d2892f096c105442385b6108a23ac5d111811156374872e82d3146428d84132189011e3588589008e24ec22a404f95261d3c3d7869706261a5c34a883b02d23744208804f0a6d11ce6f2801c88df15ec482446d8e9a13aa11cc23904e5067600b874b0cc621042a28417139e11cc1778431108a3ee2023c589008e1dec0ce44658ba61d5a1ccc5470731117e6d2879888bb0e7c1ce80350dee1ad422f895709be117434c445f8d6a1cfc34b845d86121e0a22cc74f07d62d3221dc43916f910de435803f10ed10a60d7837b05a5108e0ca8e0b0c0a379420580191a6910860ad8fb686df1c0c60f4199833232a2171c02d10290b7e1738bba8567311c0d283c884bb18d47158d8d12f508b6456807f119a08b456d8272845b1db447882a100fa0284478876d0e9601f4159893b045a0dd480983a5045e27d47844233832632a2117c0350b6a14cc7818d030a3614744cb824881430acc49d874b014229fc1168cd920260e9401a8f4304ea0814117866f0e963ca472681e70e5e1164232904b0a3908be56a8249045e3aec299422d8466146c28e8ad70976166c081894e837f105c11686fa837b223c67b87e080bf222402f885a82ff1a5c765873082af294447840e9837a06fc12e825f16ad01fe03f8669156214fc58a88f11cba22b4280837f02ae220c0748dff05c623a4436901902fe0b7c4738c9b0f210b7e28085df0c72214c7e4417f82fe0a3444c81571272220a0bfc50100fe19a429f8b1502ae220c0748ab105c640644788e5d14de22b20abc07f0cd214fc58a88f11cba0fea03fc1571ada01fa0abc07f02ae220c16f85010e963a3c223842082af14041b788db02fe055c44c436f9b42215203fc501115a01fc441842911e2108c0bf836e8847140421144298a0200fc21143fb9dba22b21b7cd55113101fe1b7870700fe31a423180d680ff0dbc45688f10cba23a474580190a02215403f88db1d66177c45f8fd110da004464f837f09ea0fec3b88775044a36ac6ed436f8a020dbc210c07f11b63acc27a85010f350dbe1b7850101d10416082814a882b004c47740db81b60c7209dc415027508e629d874b0f82253411c8762882b1f6c40043d384ae0f4a1b7c7b50ca21bc44db836f12ca0fac2d985210e11101e01f839d040a374c34c84b10b350f562e783e50c010a5e14b8e3a879f1b1c6eb43cb8fce245a02cc059125d001e00387b086171eac18587a687872434464890310be21dc0d58eea808f162455380d91a32011c27f43ab88762d720fdc591169616247aa8ec703f50e6620b864b13e50e562c88b4b0b1207f452d436d83822d9c3778696802b00541708a8d13d50dae3ee8814869719ac5b642739bf209cc59742f583461b5427542cd904a3b0a161c2531de50ade3e2814c853b0a546a842778b9610a413b427d991e2bfc4c986530de61fc213bc6c50f7e33bc32489a10e9109ce2fc861284df138c78242398976337c45a42378a920b94139422f9a8616d210dc5b10f41086601986f714d50806013880283bf0a5c54e41db85c23eb20e6c7510c31072e1c5851a8393318c2e389bb0f7a0bba0d3cecf2121068684f8218831b10fc621418992c2263439084f2830f149c84841278832049a0bcc417097e12dc0ed8ca882db01ec4388b65005105ae161860682c3197c65441318262294a0adc5cf0ba2320a093c6c70c11048e0bc8341158d03ce0c38118816703ec2c140af834e23ca054c02f01be02bc00680b301520a544e98133025e) (ReplayFast.packedGroup 6 0x3b8c7078f16801b019c00689b50151003605e801311de01fc00640bd817a221c033400d90fe003406ec02b113102f608480bd088a2334474811b01ba23c208dc11b00ce1d2c442411b801a22641c4853b157e02f422285a915a6184a05ec11b026222ec03f80bc826320d4033800d11321d2c29f876b13c6332a08dc11b0e961294033411b80ce14ec08d87b7136e0374461411b80ce23c44da80670f82003444c887d00ce26e417480c8817f00fc46d407d9bca1b942188131130d019e456807d10da003444c8067103223a2033c07d00ce046c04b82ef002604e2033c01311de01fc466815700fa1d2c03380be82af01f40068899088e2564665407d882a003403f88cd0a7619ac58a807d11e1046e009811a8277353c1da89d5111e04ea08dc11b10aa23bc03f834b1199046e477885500fe23342a4800d11321d2c015888305ca067c3b48669003502fe00988ef00fe233447480dd001a2264478811b017e332a08dc2730ae6003444c8389051a046c4a288648237004c477800d195d037606e853b162a19ac43640dd8386003406e88551cfe035a06ec00d1132206404b853b115a3a3411c40b79c4e05d427d40b182ba084a023c3cb03e5003605b8047001a004c47780b101ba18c205bc047001a004c477807f01ba118c0588b25056a23444348e51119d02c605880dd0152011c29d874b106626bc2318c3b02ad02c605485c711de14ec06e874b10660d2c231822c801b0034054407198c23922006c74b00e200342e78411016208dc05b865d18a102c629d8071082214745ef85cf0e961d5c73040718e962ccc08d893b0a76011c03890350a3602c4011810f08ad02c6038903509b200a48078071206a136401480b10a761474630893b0e962e1429d874b039220aa058c07118c240d433c80190a76146c28e84d9023624ec06e80470e96401c2fd8ad701621d1454f8c6319b20efc12985f703ce0bba038c11b127614ec06e80470e96277429a909109c60e2c038806d0886127c331801302d217240ce86c9046505a665382010b3605e41b98198823714ec06e811b00963aec33c864482371d2c59940dd81ba1a7c0b485cb01521d2c5e4811a82d3011c06e8fe70829037600988ef01ba220c32880a9124220fc45640dd81ba04e2084c07f0829011e02380a9802623bc03f88cc8143174c1028dad0b5e1492023c0a1008e1d2c53f80a9021205a4007824282d314ec5ef80250e961764204841107ca0f8c45a90d70a6a14bc35787230122139c2da410981521d2c53f80a1008e042401484d902d208bc121c93b0d1e355a117c74b0152042401484d901421b545f585d9081a122414a83ab21ae398401a809113ba167c1b7878f11e105a60258beb0bb21224589410981521d2c53f853b008e07fc0848519165e0c543a1893b07ca4282084c74b008e14ec054810906ae07fc0138169048624ec498859a82d31d2c023853b015204241ab81ff004e29fc187822f0b3504260ff831b063e1d0c49d90a112620fa416a40a98a76028402386871c9a0c7c5d080231ba6252a050c0470e962d5c05081ff015205a43a1829512760c3429d83190d3e0dcc0148bdf081210441f188b500ee32940848b4b0d7a23ba1b9c4bf12e10c6634a891509122f7c01441099ece1d2c1b9840d122a0c6401487c10a3604243b1871d0c3d0dce28c8be1097e12c434a43198e96103448a80290f82371c38e876282d31d2c0238b57014207fc5f587450ba60c6431c853b02d209ca18cc04706320c7405081ff021e00a426c80a10e96011c5ab81ff16960c6418e810f005212ec3a285d317d6220403685130da612942d4431981421d2c0238b5717d607fc007804b09b200a2054c20503fe02a42e28f2d006a137c694911106322faa050c04716ae1d2c050822f0e863be449d422f97d63cfc19140a1808e2d5c3a580a1045e0c565f5804b064508be11780a1008e1d0c14a893b0d3a0f9428c85491cc231cc513422f8142011c6e9825917422d5c50286971c1e3d547ac87430bb2012c36940a1845e028412cc4bf09621a62050c047045e374c050422f8e96146c28f8545138a17ca050c0290906011c01487430b9a2e7c2cd851b0a3e15142f94047845e011c18b874b062a2fac0508f3f0096003c09583bd17421a6412c8371892a3734258851e84b3404c26f8964845f1d2c023831501422fac79f800f00963d9c59784d90b3502863a58a7e808f1d2c53f80470e960ee40508beb0bb20c4c1d283bd0d3a0fa42478f7112ba16d2050c93b0e96355c12c8693064202843588f550efa12bc6fc40a18a7624ec3a58d5704b21a4c19083b90142011c1178a73073a307c7768aec84b31d2c6ab879f04b20e7c1ce803506e61e741b8903513b90dc610d837086e709641dd8a8a84b30eec3a58d5712760ee4809822f076e2d2c12c8035025e3b9403886c1154e0c2434c425984b2092449e8698845f0ee4809874b1276028402383730a760e941174373927601b431c9091040204bc1b986b887770ee41d283bc8773145423483bb077226e228ac80f0e962fac2ec848f06261bb434e4469901e1d2c49d879f1aae0c840ff86890d2611a4252837089b314ec42744698e9601c481a802913ba136427184690a26412a234c74b0982145482540a18e960a545f580a10692220423440a18e96))))) (q (q (q (ReplayFast.packedGroup 6 0x158c46d40d981b2236a06fc0df11b50b462c488da857b121c46d42b58b1a236a14dc5ab11b509ce24888da84bb169c46d42598926236a12bc48b11b506fe29c81be84a71fdc522403380661dda121c6a1122101f60aa807c812b043c04a4083981e020a08bc751022d08e6330846a846f10cc380422f896e126a05cc65b017108b60138a9e822316c4088422b8bb20eaa0fac5cd03e9086e2ea8f9a814f0a5405342158a72211a109c5d30dfd080e17082d084031bc423641fb8b2233e20fbc29b03f5054635f815083e711141d341d78bae08520e5c75108c1072600e88f0833f172c101419d87ce036a0cccf3b0105061e1f18a5c82f315a446d41718ada236a0b4c57111b5058e1cc84170a8e2f7c4fb406998c201a2006c00d21b504e600683c28263003415e411b801a0bea084c00d1e8d03be0068f4e81ab003417b40cf801a0bca05ec00d05e1028600687c281070034485404f801a2352026c00d111500fe0068670803b028401f801d11d100fe08d86eb026204e422c8109007e01342ec8e5f075500fe01f8471052a25443a7895d006a1ebc6c0859f018a035405e404d801a1bac09881390cf61d3c2d8804d09de135c576853718c2152a026c6eb026204e408d8083007e04242ca85b10cf61d3c027804d09b614cc21a84dd206a107c26080ce809b16c401f81090b2a020c09c811b17261bac098867b0e9e013c6ab804d005201bc067ce0f052a39e41638ebf03ae1cba026c485098213a4228804c803b04e408d82950dd604c433d89510e9e04240278beb1102058c0b4801d0a3e107466885f3096a081460f803502e21eba00ec139009e1bac098867b02360a543a78beb110204240b1816901b61d84077801d0b6e020c5c98951007e236c3c586730ae617e420387af006a0dd426180cf096212dc12c817189d20c5c0c340cf806e0a540148e7901d6003c0b79091010a0b640d681af11ce17ac067825d097225ea067c7750ee20cf435580cf0fb2210c3e686e7149105a60e5893f0a39058e4a8867b0a72086c1bb84070069046e375813908b2036c04181c301420424077804f11de23a41d6803f11b61af43c5867302361dd42be857b11ce220c3568d11050a033c3ec884302c5046e3a783ad007e236c3c58673064a0cec827833f067a2c1c3558635019e1f64421816305060a3c2f1811b21c21ebc2f58da912ba0fe443e821b10fd058e31a873d085213ec0d68b7b166e13443734139809e03bc050808303860eb401f88db11ce23a409c81570d5a226426380cf06560a3440a83b1085209aa088c4350a822bb206acaa30235020e3a7813102121bac01f88db010600cc0178de301aa1ebc2cf8111040a1a5c34c87430bb211e46c080c500960dc4238855a82231bac06a8083014203bc08481108293228c82a88f882230eb45a08171113103560068083006604c4375802f1bc61d3c05080ef075a0424027803f073a40ac1298a370e8617646e68495207612c42568f990e5e1e74338845b195a318481a847105ee0b1c4b54083801a1d3c050804f0dd6307c3d7808301aa00d4097811108b619c2088c74f0dd6307c3d7808301aa00d4097813101de0eb401f81111dda009c2568a6a82231d3c37587af12ba028409886950d323bdc716822714661cba06ac00d014204c407783ad009e1bac21a84dd09ae19c434c872f044e0862041c00d0e9e1bac60f87af06ea0284098810901de0eb4027808301aa19ec4a8895d0a6e058c3a185d91d7640d4630814921b6220c1e081690d3213a418481ff09da00a456d811082d3058c3a1813101de0eb437584d50d261cbc2ee821882c704c407783ad0dd61a54241816281ab1d3c3758c1f0f5e03bc1d680d482c7135410c40838dd6307c57380a10262042407783ad009e1c94041867b0e9e307c3d780d583d20e82041c00d0ce21d3c60f87af06ea0eb401f845b15da07a404285410a72052401a84710b2a13a42478ebb206a0e8404189011ce221d2041c48f090a297c3ba8883064a0d7c04140a182621bac01f874d01aa19ec6d689511f1e028432a81bb1b8105766418b8681ab04c406a86eb0ba61a5c3a6803f02ba324c12b8163004e3bb46ee8c7080932264024888282bb04c406a85d3021203bc0278dc11b120fa40b4815d155905a645188f910ea309c446815d9bca2a4a098c1310d3e042407788ef02af38dc44c41318d6e2e8434f80ef0212013c375803f01b61d3c4a884590e3204e409880a18ba6028209cc10911dd04c61d687710d7a11c4473807b11d216e431a8af50bd1028605089fe8237307c3ce8b9082131bac1ac87b30d6a316c547811b06c204244d0411b8f66316c08d86b506b21bac01f810f06d208c4115845f1e1e17645268f2e82371ad43d983590dd6283c3c18df11a3a042622e84b11ded004e0098fb081df0c2c45640838222159a027c6eb0b9a1d3c07780830f5e013c1898a92809f1d3c37580830f5e2f4c35985cd0d2a03bc6e486030c0e31e432f804f20e1020e35986eb0b9a1d3c198830b0d2a03bc01f8c1f0b62081404182571b9a11b4084865f0fed0426768872f0cc2035a077c6b301dd036e00688ec81a33f9c35e40bd807e236c46b847119d102a649d80da80ff1a5c068869480d301a4848405d8a12142c02e8d2a80cf0d440fb8a4080273eac25d866f1d12) (ReplayFast.packedGroup 6 0x2c1aa8d1d0b2205ac0f8800b06aa34742c8816b0d960e8c1b3836500fa0c143a88091041e01cc28f8101030a10340b8817905f600341d2896f04ea24ca048c75103bd01f6048851a80e70aec0f3400b801601cc0d9807d00f2151c05d80bf03b62d2c2c887790a3a102408889fd0626433a05dc07d0016055403980790596151c0ed82d11696164c2c8818b0a3a03942048c6121220dcc0738531024202ea03ec1db13a22d2c005819100e6076c0d98779072a002c1c585d903421d3c03e8a92834301cc0ed81b30ef20e541c583d713a2002c0d08463069507de31a88e883b7393c039cfa700e5059605f831509be13843ca4073801601cc03c854702aa39d40b28b4b031614742048c6113260c12039c00b00e617fc0b28b4b032314e428e84091bca06420b2c07302ca002a0c2c30d07ba0c22039c00b030a01cc4788c6b03430a6413e407394aa145c168807b03f600a429c829503ee01cc0d080ef071619b4218821509de0c5401a83ef17461cfc297418580f6052e4f7878681230dc41b7851880631cec2ae400b9f4e0e345a580310d8627442c8859305a2002c03c81db003603947d5853d1c3e334420e8d73056639d404887410a85039614a8b9f03fe08b411b901301ca0c4c230400b871a00c40c28593029627445a582d1044e06441418de50566002c1d188f111322b742cf8135010a143a0c2c38d00622d2c361839507160f5c28989d108c606141a5c71711e2215444c820d11d22754146852c856717647a18c071e1e123c86340319f4e0e344e885910b262d2c1688031012e01e40ed8fab083a0d2c478886d056622621a5c2951cf20e9c11641e785321d12018c38d13a216445a580310a22145c20e819107c61d041e24031871a27442c88b4b05a2036c0f382270e2e06446f2803106950646165818b032100c613883150062137c581422793a216445a581f7044d079e06d838d05a227445a5851303ce1c5c0c2834b8696416c45c418580321d4414c83c5087e37941c5818b01de19540c241e7871a00640f3830591e222b40298a1c8323064416541f191e207c44564227852a39e40c8c1910019079e14a82990e8a29545a581f7044e01cc1c580ef0caa079c3128621112e0fba0f8c71711ce23ac44c85bb051a2b7450e873d0b4616842aa86df060a1f940f884fa869711a447d885f1192229448489031346190414686190db60d2c0d6898909f61f92234c05320d10e3606d85ff0f0a1e1c34f838d0d961c6438683f1083a072c4738f3111d10e3628f807b13dd05ae68e83550d9e10641c6816b0a3d118e35a839503661df45a58295172603bc039800c88c33d0c79743a7874e03920edc36503b50dee1bd84ea80bf017c286426f806209ba085c0291696146c085878687ab192450f431184e605e20c0c661030100962e7831107aa0094342831488bf37947b2838a88bb1d0c2ed85d90919116e12b869a82e30c340bc812d16090506633857b09fa154c3ec870b0f9904ce06c845918120bda095c14104fe1cd44c6898f096e04cc095817088b309642ec86948867198421944558ea231c45018c3f08a9113e2eb8af2888f1d0c2ec82f7064106be5bd86110c1e06bc213444596f6109c30a44419b5a174c33d869504e6096412b880f006a3d64054443387860f2c036847c84bf174c37e825e883f107c34a44298d2a120c20fc25700510d8e1e183cb079d01ae035844a865f179c2f685bf04424382047c751011e110429942df84fe27bc3df836305bd097e1398694822b172c51040b986c60452035c32f0cda09fc12f806b0de602e220ac7bf04fe379c36589ef13420b7a203c0d906190fa6407831c879f0bdc18442718baa27b2113c22704e2266a191cde507d909464f9866104fe189c300418f9f5610446f2853d1f56387425d831f2136040c0c7806884330b1c165819501a906ee34f80e1833e172c3a6864918f608043788601031e2d1c0dd80e104320944397844f17690a962e58649054a180212dc29506aa27ec05883cf02060c5a0dbc93b006a293c12d8322830f193c2e586f5036e09d42cc872f030e180216ac2d505ee1e1c2e78f971ea90f9e49d86490b9608e41e58b5a87cb06b430b42cd901e0b321e5c5d11689011e12280468787173c20886008783172c3278fb4877b19840ca8a110cee18221d5c2e907550eee03c8a930cee362a191c2f706450ee6333838a876f11e40bc43ab856a00a2058ca41049202c21d3c02f016208da033c75113f60a540ef874505d20ad42ea802905ee08b40338c830f4a0e94098434f8f7e0d3c1cc8f7f0f121bcc40e43a58536097401a439f8f7e0e763c18781056a26821ccc7bf0c8d0dce09680e686e305e460b830c86df0f7458f8f83061104061ee84af19a2186c1848ffd182a040459d43698a8e27621b0c5d720410d7e27d87d886b315dc4e642198e0a038427184d71f26067c3248f4904310d2e2e086d913290cc619e87ca8657194c35d42ed836e0bb203ec53900f90256011809480ff19ec03f421b8ea2086a18fc54d0b350c662a685b4862f15342cb400b8a9a002a072c54d01c90c562a684988627153424a40e78a9a039a186c56f11b50c262b588da85f7429446d42f79e7e236a179c56111b50bc62c388da85df162c46d42e98b1e236a172c56511b5034e06988da85ab)) (q (ReplayFast.packedGroup 6 0x233427a888f0d6a0dfc4ea889910da01044fd8f1b1e9623a42b982d305b218f471c85090e720a440f1891707b21f22069c00b00a2001c08480d311e219cc46684f5115a239c1468104821323c433988ad119a239c44184f5050a04161bf873d0b720262069c89911e2325c47880510d6a27ec2b9800b000e16842d188cd11ce13d402088e90b722ecc3f280d30e79021e11181871b91018e1928248801723c40058087115a01441bf86b50f221e4c36a859f08b219ec1e782e9056a00a42148f5503fe111a005c00b00a21ad437485d30d2e07bc0318717115a2afc44c89a51105018e02886b50dd2174c34a825708b203946d6867b085224ec7aa831d13ae0ba41e7400b8016014403180878e2e021a069c73b1b2a178a043c89911d20a345d98d611af5018e35a80e506aa27ec52082e9056a367a005c0510d6a1ba42e9825f1a62116434b82571bca34747fe82e905e60b94005842903fa08a40fc83a3059600d46419035020a04d2028c06300a223c438b846911320a343a8808680a323ac4788051000e233406984f500c61b1400383f30c92172c53a816f04b60fc428485730f0e3a64441405191d623c402880d3915a29a4474405180c61b141f986490b9629d406983ed0ea204540af8b1f00a2167c14d83a5049a2fd44b78b4905aa0a7a028c3f302be172c362817902d20ba415a805104720a92069c6c50c92067c0b383ec818f001c466406381b6018c47840678b761a94033406380c622b2033c17b0bd1018e50a830500ce001c47588ad143a233427a88e70b7622b42d185a10f1a1b7c6b287d10fca1fb441488211552182c46684f50b761cf411d8d9b0bc60fe423f83e1085e19042ba8a9700c6437c06384c521c1032e79b82ce81932c441e48085012e04c2063c6a51b1a17a2033c305000e23ac4568067115a287436e86df0b4a0474340406791d6019c44c8ae90dba1b7c2d2811d14f1019e048806706aa27bc06c8d1481770a2c69582a70bd501860be84f50b763374144828b183617ac69584f50af2018204dc69f13de17a42f380eb1255026644785b2810f41a417a82d280fb19540bf406d8c92172c32b8a74809713d44b34047876a396c1d940418ea21192005c6c1083d001e0058007008221cc56f86c5169608d40b040418016011c00380410e9e1ecc4398adf07d62d2c2c88235046213cc333873108861be460f803503d235d2023c0070b96002c02087b319de0f52020c6c5000d002e456804b0082011c478800b000e2afc44c8327019219841548c6b02de3252025c04b0082011c00588f111d233dc4478e39005a20540368673010e0a141bf894502760cdc135406d91d223c453488ea8097010400386c505a21e1c7aa8419050a2e3a023c00707e605bc020804714c62262023c0070c921b141e1893b07d901060058882801b1ecc57086f10caa27a460f89bd04ea3bca003c8e7115a001c00e800d00162afc0208007110602fc2808b25113223ac263832705562b1c0bb873d18ce419427e87c50a1e299406387ed01321b8a020c00d0016001c55f874d11061ecc4e086f114ae27a41e883a1064a2ce44f2843b043610742798b8d14aa3e62006cf51000f23c40058007001a01045fa859f15fe2afc45688e71132220c38b88e90b721cf42aa9064808301040068d468083001c1688cad081214e428d800d00fa07ec1848bd7009618ac06985db03fa425c787400d91e232ec00381fb1eaa14e40068aff060a1ac435a810b03fe01047a187110e2a08dc10a893a808307fc0fd88611e5e1cfc2ec8edf06250036003800b05a201040238539195a003428d40478a8e0da428d8f5500ee052a020c2d10d6a1e1c0738f54800f23c4020800700162fd455f88ad11ce22644418717064e0c0418383b3019615546f08c7516410106005800705a201042cf87170f25001e47880db000e1ad4023800b013614f403680ba8203239c32088be81771ac43c786d50cf61e4c17f83750efa1962036c53d0b3e22fc2d085a300da239c44181f311d20a142dc8bb315821cf43f2817709f5026e64b800b000e19cc02385a10b462154043c883115a1a04043828506fe0bac74280bb1e99001e00380da80db1d448478533087e0d846304007992e002c023859f060a1a040038751010a392a003c85511ce22fc32088830b4616842cf83050d02001c3a8808505d6026c29b84250709001e44188e71b6e23ac45683050d02182c14282eb1d0a021c6338afb000d011e478800b05a2010414d83a500da167c02381090f2501b6168820508c21ad412b8f56808f002c168804104ba0a6c2cf80470a36147c2918cd1030a101c0a589ef06ae0c3c6dc874505ee0ca40dc8d58808f002c16880410b3e04040238c5d00ee052c7aa840d00da0d846ac404780aa002c16880410b3e31cc0c2830d08f23bfc6db9109008e285445340478f1e1b742dd879305a20be43208c1b050a0e445c780471af104060ea87928083010418481790a7a31cc38940e784ae0c34072c13301be3d0a062c51f19a20c32039ccd11c3e1a6a020ccd302f1003663981848017002c68e85911f623e9c006867300160d54192807311e21c5c5fa89d5041a22b444c85a3047a2c441468b551e9a010405dc5c312a901ce006800b1a3a0d542c8832504ae05e4186812d018a11840f7868c801b) (q (ReplayFast.packedGroup 6 0x332c00f88830106006c05c80a50036028c3b8877306860d0428080d30b0502be05780410d6e2e841c98205018d028e34f8fe7015e2262041c0071996006c00f8883033221d45f188a30146020c5a98739048e0fc457d80af00aa2e84177851e8147001c45183ad0d3e02bc05140d39abe21b2051c9070d460a141a340658022028a00fc8e711e2001c049801f0036019432a80a10d7a034434f85d30dd21cac05c80c99da21a52061c8b30c820a8a05dcedd114d01960498883003e006c03281010173285c13e85391326098c3d28cc880cb09fc32a8d0f12fa006c280875100ca02a43b8877317b615ec19282a30f960a1417588dd11d6245c32686e904262d5c26181cb006102a634f84551fcd019650b827d0a72090c4754031815200d2005c27d132614e4005401f91ce23c4441801f012600c401ec64310d900ee44780ba806321b43b8857d0af6343c3ea87cb02fa2d0c11f87371a7e23744c08917007616842af401f9106019400f8fe70062285c05240318c163b7443282eb0185007e00380651106006c280819910ea2f8c45b814905f2007c0188007116e1d94715401f803e12a425584a10bd6386c39b85bf0b7a155c2ae87fb00761f32018c88f0172032419c8d1115420aa42f5803d01da03c439d828900620ecc2ac83db0702168448c40c9911e31b43ea80bb9aca202c27240b9817602e2032c8830c160eb4032809305d621b4061c6ad12fa1aac3ee881504da1f643e586a102fa071c56388dd034a1dbc48b84fb0b421332032c0070332019405240bb81f203ec15840b9905e1612036c7cb068a20241468389188e2e5c26581b080a30e246b085b28073004401c404d81f617a458582210b0500e63e587d90ffe1fbc09e80388037036c46688e7009a220c04981011a1e014439c801a809b233402688e680cb285c7f3404d910601340498d0f00ca006c0fb805080cb1ce439d81f700c90136441806d01262acc687801b0e7a285c13188eb0a0a013200dc7370b7e006a057c6e90881006e2de841b0035024e00388ee80db0a14441406b8d3e3672032c11f0e7a343c55980ba80c303645d080e480a3047c028405f8b721b8446e87d680a3343c55984010faa0cb405d873c809f190445d404d850a366c39e89291b6e13dc496404b843e2242003c065000e01341fa8007009a013c30e80d311ce2334475804b1131013e003861d0f7e0142026c06501c6017c833804d000e1efc362806a809b0184003844900c2046c069804f05fa0132030c007137e018404980070f7e1b140358abf01a6233447584f500d9018600389bf00c2034a04dcb25015d018607180070f7e017c473886d1106233403088eb0d6a2e2c83340618c860182036c98900da23a2049c0070f7e017c4c88c5b12362682035cb8b000d01964df800680bf001c3df827f01c6026c02f86c50cc225e46f380b900d6019404940b9800e1efc362898d096e33b2032c09b00be198436280071bce1efc13f8bb700ca09dc2e5896f07822ed405c80c88137030c003405f800e26fc02f809b020a001c16f839e8137038c02f809b0216024c366800704fe19b43df89f1134204241d587848127001c13f866d0f7e27c44d0844b0c461e240498261028d043e0fb88e68217001c13f866d0f7e27c40c1409b8216042406d88cd1106239c02f83af164a001c3df839d1b36026a085c0070f7e1ad41ce810980be0416466810511d216e447340e38616001a02fc007137e1954003827f0f7e017c368843913e22684064896f0e66038c4bb40c994620abc098405f919a001c32a80c90f7e017c16f8415069e0e647688abf12de04ac47384f519ba23aa02fc0c900be034e00387bf01a5017e47384f500be041617e888281a70e7436689ef075628e202fc5bb118a0ffc02f40c9800e1efc37486b50c8d031e06c875c817b0efc49b4041874a010204cc29917550106188830901be00d2006cadd12460e242cf80c880171e9428d4007801a002c02080bf000e2b7c439810f062e199459c40598c7622ea006c00b003a003200dc0590bca0ab2006c00b017e010400680c709ea2c9439e8665157d003600580bf018e13d43a68041000e1ecc14386f115c2199400683eb07a22afc05e89e50876006c39e90890a4214ac64286368083002c00e810b020a002c3a780bf008213d406980990a12142c1f8805502121ecc56f88730d8a0fac0c083671a3a0ae411787450cbe17c42e7844305920354630909106e614da088c8eb11d23a8c44c410b8016247404c41058082034c04c810500161d3c05f84f50a120fc41f68de504e2059436784b105721e1a084c29714ee212a020c00b0132001c454810911a21ecc362804112fe22540c08a4a8213002c00388a9020a22544d181a3040104162e5800b052a3a1a069c00b013215cc43940998016007400580bf000e1ecc02880991786226c45788cf09ea0a3439e8b2513461d3437881a3028a0734844409980161ecc0288f630ae602fc003809911a6227c27a8947051a231439e85b7133e2c9204cc0c70016226402580be80a33d8c1aa8295135227bc84d810301610106332800b91e222b40208051001619cc00388cd09ea220c1bf82851d0a1e4439e860d0131010606d88f101a6010445640d380a2034c50582f903ea192406b4041800e002c02880d31416) (ReplayFast.packedGroup 6 0xdc00b804711d623a414286bd12fa053435386a9001e025436d805b035a2dec16b86d909f1011e32f85390cf2105c663810d08ee13c40854037806200d400d8001003a033c3a78883017e1984023801911d6012435e897d0d3e07741428b330786366401b816f1cde229c42688b10b82170c3e681ad02b20b4c16b8675048a022431d8444808f006c33088830a7206fc19d8114806300043a78883003a02fc034803101ea03b402382850b8218f40d58aa909ea03c404381e0806300d40008883017e00c40348097006a0004441801d017e140447588e9012b1af44be828503ba26243f784fb0dc6391c660886480d3024c01a8001110602fc034803180620cec03bcd93119900c601888a880e327dc5d3802880d3006c33080010e9e00740b1853d00d210642088071004601dc51d8ca50206012449d8b3308ad021e16b8425010a28aa01ac30b000100ae3b8867d0ae60eda012c869123e234a007c63d0c76219a000c8f10186000400d888311e2003c01580dd11d6009446680931c4a25f4043814c804b006c000800f0056332c32485cb006a28840c681cb08220092043c2eb11ba092a031c14d0faa15ec3b840358b961d446ab88988057024c441802b005f00c4466402b8126220c00d802b113233bc7ac85cb047209fc32487511442018c6f68315101e00d40c6811b027e0f9c38689e0801f024c441801b000219242e5800f0056226401780930056226432485cb010e0252007c8f10002006c0078ccb15362262007c01b0e8e33bc04988830c92172c13f8239001e03ac17788eb0056335444c88dd01b20c242cf8112823733bc2e582390c921d440e5844f175900be06e802e812b1d446f683a5012900be3a88a21101a203c0db802f0536025206ec223104a31e204aca21101e00d406f816906120254258805e810f1ba43598441010e31e2007c6490b961ba400740318aee13d45308266800323c406180dd0002233401888eb00a6024c44188e919321e44559892919aa1f541428bb31312342c1f2832c80632334049888311d2006c2e686b3050a2ecc46e80310aee13d41338cf7191a30e2018c0611af60dd401886ef074a010408f811a806301843ac86970d2a10a422c820504e60d34018411f82d212c47ac411b80c205a412c827312760fa206ec88301ba024a000c8f10002030e44183fb012502f61778028811723a4475891f10d9000644188f10002332c049801b113202f404588e9033a3d4a045c01b017a0eb435980e911d2067445f886d20320a140918945071e0e4426782d710261f6c0e38c810fea05bc04584b30cce00da05ec4170cbe14e433c80690df63c645ef8b33145e1d0c21a82cd04a5018e33086b3141a0f0c49d40019106024c47883fb11060004049400f8d6618ba000c11b0036037400780630832104406188f10822106406e80bd0d3e27dc3b887730682047c090857b11d2215447580010522016a08fc0d9023d02f649d8f5904fe19841e5898d006e048417b832104920c745b380bd0415048647480531932067447588bf0b4617040d7411f85de0612061c2e70a7a030c038c66113ee08e41e58070818701dc0a18ca500d610ca031c8f10236006c33080dd001e030c2db87430b9e1744129803702de064c2fa806311d2014c64c819d117e168c0d7406385ee018c08ec2ef05e200a2031c51f06c601541d280630561030e00d86010c0a1a7c0b787710ae639f428f40698a7a192c5ef8fdc801f09fc33085cd0d661fdc06183cb078610641b6893b1eb208e40078069063a00641df81ea8237006c06e847502c6198429c86fb198e0f1c33c83030b9e27dc673904b046614cc1378029101e0bc40cb8318822b2b3c65340c38b9a1acc128401b8036036a03ec6e90ba636b434a80c31da201f2089c7510f261e3c1ba86d51aca072c22787d512760bdc24e8952800f001c0c7410b800e0c7a084c00720c104160038b4081f3001c41e40f5800e241a050c007014103c600388d681db001c48040e5800e243a02fc0070b39011e0038874803f1e3c3b8854f0cf9006e473801f11d2001c023801d0c6a220c00d850111de0a8c47540478126011c441805f11e1038e17886b701cd017e31a85b901020a1445e805e81a7018418e8249101e0e941398168808f007c474402d8c6a398c40f85b9010200b408983831aba0dac023402d8c6a16e43708e6309fe00b419f881501ea1dd2068c5a307221e4a064c0c9066a36ca064cc010c6a16e437087d701770e246d8405b9312016c1af40a3837a36d43ea40838faa11ec3ef839a803f024c00f801d1fce03444ad8bda80971bc43dc864680670e244cc8792803f23c447380070146020c00f88830036195404980a1011a012c05d85d30dd2030c5d082ef00821d4401940c381921caa05dc01b011a14047f380ba8097220c38b802b009502ee3b9833b018602ea063c38118ed028e0038083014623e48278773000e23e405080b28147001c041801b003e220c28080a1012602cc05c80a5014502ce34f8fe70ba61ba434b8695015e194c768838702fd02be34b82650e5a093c14040a985de0102051c7711242343c3b988651abe02ca041c8e70106007c44180930036195413f808d0152006c28081010ee215cc1518bdb015e23aa046c65504fa2bfc21c8993011a0bb41d2408391ce)))) (q (q (ReplayFast.packedGroup 6 0x23c4057c0cf020200bc7f3800905f21dcc0578263067e0cf447388eb06fe132c2dd8e2716164382067c009016e03260008061019d02de000800900c20a5405b8a4104921fe41ba89d707521e440b4812f0daa032200ac8f1002a1b4408740c18002002403080cf0002002403082950182290412487f913ae0ea40b4812f0d22032634982590d16016c2144015805e00140e1801501923f9c13188e70b0215fc47588ad1faa0dfc26590e11c4d0326000800900c20324067c207089a176c70786b708b50326000800900c200141708295016e09243fc89d7075204940b4812f04b2057200ac001000a00540e188a9119e00b436888d0818300040048e0f09e2002403086b704ae1cac4e18168816f000400483251c1e1dd47f586b70ae6039a002c001001203f4049800100123fec04b80c3000200140048349052a071406782dd1e4e0b1c0948c83081e1b1c53a8027058a0e5c7fd82bd0e8a0fbc212852902f215cc000800901560a541a482c700aa02dc28587370176022c25e8eef10ed02ee46488671186247c46240b7801221a446c88d1123e02ac46940058126000400480051ff6025c06780a5075a002417c80af018602b2057c02f04c63fac47388bf01f623ac2dd808115060d12002c00100123fec04b8005012623340e18101015e099c05640af805e3fac7f3826311ce16042bf814f065d02b600480ab80020d2414a80d2811f0ee4000406d800239543b9405b8bde0002026c6f309da1cba025c96f17d1011600081b504f100ce34a8697015e095c13980ab1f85004e00980008063197c5b54009812600c40198009008a06ec000400980120116022870e8013000401980090062192400680450b961a7c0cf80498142299c0c44045800200c400480330c9201145438001009219242e581171009012600086490b96067c211819506ba128c4fb4045800200c40198cef1eea1924006802900f6172c022869f0ee215cc28f840508223ee2022c0010c920f0c1914033809a00cc02280bf0092021a019c0090062011402580a5075a02fc0248fe70ee215f42bd80330ee60ccc3ec80a5017e239c43688eb016e259a025c001020e012a028c03b067a018a022c045009b01243f9404580920eb40048051014a00cc022826300b6013407280c8809b00240248051014a0134131405b84c60294026857701822362026cfe70ee6239c45f88eb0b761f1c02640518012040401881c3075a01247f380090c1600cc3b98335066600bc7f3877311d623c447388bf17e60ff40364045801201440528045075a01247f38771006600042b985011f62002407688e680a300c4022800900a200043a8865505b63eac7d8853d00f212ec04780ad1c3e28d418c404580020eb40248fe70012098c3b9857301f63ec402880a50066016c47d88c9086e242442f8bfb1c4e16ec14683f1094e0fdc39e851f1b760154022809e80673f9c131877301f6227c44d85bb161600ca028c00100120064024803105b6195413f8fcd03da068c0b7805111f623243dd890880a301240048051188e224c320889a80a3311c44f8e2711350126028801d01ba002407080f5009222e41ac88d880930374028800901c203d43d186730062182c05d9047139a300402488a8817702ec2bb88ad0ede2b241bc8c590762134c1208a5881eb224c44a8879113503860288031001203d4374870f0d3e038207ac0010ea2007437485d30caa28844e5844f039602847798de50716074c0e782c881cb00bc00485770afa15ec45d88d9112a233c072886881e315dc4664051861619cc47880310c16014444c40ed805e15f42bd886d10aa23c445f80e5980200e2070c0010ea2174c048869708e60f4c10d40dd81ba00c2028c28d00a1037600087510dd2174c5f884730436072c12c865507a625b2043cfe70035003600085cb1e9100260008031001202fc00e808700361a7c0708fe68013002401886530ea210e450b87f30b962dc431686d5034641a43bf88a4801300040438009006223c444c8b1110aa0224006408780621d1c05c40318126021c018801d006202fc44c895f0afa22b447584c70222055c354828d0281035e7de8000819f002400040c984ce2142061c2671199021e1858030806f141c0004033805e226c04083448063000401980e5006e00c40828a0b021241a2019c8f1006e00c404380a10e1e41a434f80d700021b5450586611a26284c0c081730e56173c7f28032810f23c401b88e90e2e028401885df1b561e4436a868302e6021c4594037806e23c2060c0bb012e030202fc0010052017c0a885ad0612114c233909c81830e241e48922806f0004018889903ca00da04accd7099e0b8a035c1ab018100d60008417198e19e401a806b02d9021e4e680871c6e36ac71584ab1bb5021e1bc8d5c806300c4049405b87120a3402d8adc80930124133405b972e275402d4069805e364c07b8d8e8063239c47888e90b7218d475386e1113200c4869828d00b735842d2404989ea15dc6c7829300ae017201bc8e90fc621b201ac2f119f100c606488e8805f0a84000402b8b3e00aa00dce251199003e4c5802a8003036c00d8001001e08040d186490de200d40e5802f155e03e2017c01b0c92000437881cb0b9629c4024400f8126000444180bf005e00c401a80011106007405f801b0a02) (ReplayFast.packedGroup 6 0xcf406a80e50f9601b403e816f10ae21bc47988f500aa36f412a809d122d007e7f380190012000c3b980bf0ee215f42bd82f9005e03e443788f303560872001c0231fce00640158003003e0eb401b8770803f017401540038056008c5928fe700320014004807505f2140401f801f00ae1dc43b985e90af615f4192833d02de1f543ec80a30bce206c02a802710ee240c42f890902ea39ec27d8083193a000c021809f0805009e013803b11f901760118b251fce002417c877304c615ec2be80ee804b236401288d0805700240118b251fce00640028075007e01745928fe711e623ec47a900300562de202ec0d500d9015e01788ae807f008c00c83ad013600be5928fe700120be43b8877301022c2c07d80f88047008c3398019005e017401b87710eea089402b88a911b200fc4674037806e27e202ec02f01ba23c2017c0090ce6008c016c0ab00ae2332013c88f09fd008e0048029004e0064016857b115a23a4473886d004623c2016c019000a035400480750ee21dd434f8325026a38144cd8cc501c900a603a80e300c2034c1248113008207fc05e4027803200241d682f9015600b43b887750d3e239c35580d701d600bc29c8027005100be002886d00120be43b888e70d56035c42a8065117d00b600480ab000a0eb428085730af615f40148539117e239c43688f110aa23a465c802e804f042c01384b10976384c08d40298012146428d807b174200a46048207014e3d0a014c12b024a00a40ff807280330064016805d010e02fa02ec01d005b01745928fe7015200640e187710ee6026401680fb0a06106c04085e9018a1cf202ec673015200640e180b7005a015e2bb84f51b261dc4112826700d2363c5a88e4100ae12a46ed805d051e1782016c8a911b2233c01688d0816f002405480c9016e23c2034c57700d21dc2054c3ad003223340548b251fce002417c87710b0215fc3b980ef81f2020410b88f311f623d4801867e8153006446680a91c4a02b2054c019119a0eb4056806989ea15dc00482f90eea142411284a900d1026647980f311f5006607781c300320c2c00e800900ea2a4c2db80bf0ee215ec2be8773115a23a447388eb067a17a412a8098803300640548304803f2c9447d88f52006007a079c8af14d223d2054c01901de070c00480a90ee215ec2be877301e623cc47d88af19ee223c71c842c81e722b4474802d11e100660778009023205bc4b9800900ea043435b801881df3f9c00e80ee814b2d8c05240ef9fce1a7c00c88e9038622b4478802d11cd006600480ef000a01d4019801304fe03cc0868123026a04cc6a4840d09120fbc0e0822b0862203c00c812917da07aa054c07501de038c03080d30052092405440c582a6042204cc7cb02120dec2654039820604740624005800a024a017c02f0071000604c8000816302c4000413b877a000209ac45d0001024604880008267117c000413184320002097ca0b000104b633b80008257149c0004129879a0002092c3770001048e1ef800081e703cc00041218532000208fc29d0001046e4e480008233046400040a7814e000208bc871000101be0378000822b0e2c000411394820002083c107000104460cf8000821b07640004109805e4382082c7570001040e116800081fb3d8400040f9805e0d1207bc35b000103d672b800081df2e4c00040ed8bfa0002073ce7900010396077800081c33f1400040d997ee000206bc02f1e71034e7078000819f2da400040c38ff2000205acaeb000102ce5048000814b1fac000407b80f60002051c2cb000101f6163800080eb0a54000405386a20002024c353000100ce1a4800080630654000401385b60002002c001000a02fc0048013052a0eec0694013812600040098005003a3f9c00480bf052a0cac4f3801a80270004002801d1fce002405f8295010e004c79e877311d20c944738e311ce9004e0008009052a2d7c33740058126001447840078002028414a85cd00c2352401980b5074a1a440b4400580020014009800701a50016000803100120a54009807d000a014c2e586491e92012400086b313ee0d4c06c8075052e3452029c001000a002414a801300fa028405187910daa014c35985cd0065028e1bf88ac812f0dfc454407d80020b840ca842101ad01e6436863d11d100c600981630012001406980010142080c14a80790d6617340648061006200cc64181a71e8501e6000829500f2173c2e8815b05ee2ad203cc0010cbe2a547a48e0f0052036403a82970bf9004e0098092807f23444478078806f15dc456857b10d2233c4688023997206a40514013812e02940618023000a02840048013006e1dc4131869f00f9004e0008013004600fc00280a100120a5401b8775064a39d4662831b13361ca480982c2814b004c01180a5000a028447880dd019e02cc7f588eb00430084473402391e2004c070802301a501e619f84fe804700240008079194a3eac2b9841304c6383c0858e790046040c226819a81c30014050801301ba02cc32987730182239c475803d004300bc2dd877101f6002417c8bf31616020401087dd068a209c408837f142a287424084cb0dbe0e6a06ec0cf0609004e0098092802b00ec0314013802a004c069c0970185004e000800500120a540094015802a024a027c04f119d00560e18005002a)) (q (ReplayFast.packedGroup 5 0x24a007c063029a399a001c0010006001e004807507d9000e008800300020014003800f1206217c48488b90b82390436d8d9b003e008436c860f16f6132421582b70cf900863f08917029a1dc43b9857f0661007e002800900ea04dc1be809d004a0eca007c001000a002403a801f1ab2167c0108e41004600a4063800f1706009a007c5c10dae003a014c0050046002403a88fd222e38e4013cd7b057e0274012c32500aa04c2011c00510b229a442d4021916222cc82d85c1150a1b841c880ca803f00042ef85771b26389411280691c822d4425480271bb5001e002800900ea001c6c983250ece04c2003c6b30b9a35240978061000e01041d281690962034a008c01100060c1200bc0310cc204ec09389f700f6039a008c0010b9a1acc0978003000a002403a82f90022005c46888d910a221a471c80d51db2025c06c8f4b142a29bc26787911aba09a4738859f124e1ce414886d5010a02240f1807f0fb61f9448b84270ffa178c3e588bb019a0f5c24e846f00b6017a00bc001000623c40508d450d05004600085cd0d6604bc0018005001222e44588865109a22a44f98029114e33dc00880d1176601aa001c00300020024067808b11e1000e0018009075a01a40554003800200240678003004a001400b8021008e007a010c0010012033c01a801f817618fc47840038006233400086b30b9a27cc0028009019e00cc1d680ab10da03a407e801f117e3c6c4748bb301a2004404a401f827205bc333808f01c1000e00288548003024c0018001017e007404340038002000c002800900ea0074378895b1fce1dcc47388eb064a03d471380d502de082432a80a303960452000c023003e3f9c000877304c603ec010857b115a15dc19e88d911a6009e01d87d48043007c0104001803e3f9c0118005004e1dcc1928003001201d406a800100f9009e013801f1fce008c3b982630afa23ac456805111e1009e0018009004e0234001402380120be41d68023005a3f9c131877301f600bc01b80690af6233c469802b10d100de01680219fce1dcc475802111e100be00280031fce1dcc13180fb001200cc1d682f90caa004c466804500d215fc07c821101da03fc06f82f701ee25bc2ea8be9092e18a421e89e5023d00b63398023005a0022011c003003e008c7f383ad00120be43b98263017203ec013857b10da239c475802b80ce03e2013c75100ea041400080910baa0bdc01c4023801200cc00280750caa043413f8107009a203c052831c803f0024001801980ea250a001c003017e00747f3877101e2000c00e8fe7003200140048773064a02fc3b8857d0af62c9403a801f075a) (q (ReplayFast.packedGroup 4 0x2fc00e8fe7003604040048003001600747f3874d041201d43a2812104c61dcc2b98325024a147c03e80a308a207445be400b8016004400780131fce098c3b98577115a15f419e88d9002a234a009c00f0006002c0008a17009e15dc3cb400f800204040098fe70022098c3b98573064a000c000863300121d440eb8439001e037c02582f6802700440e180010c66072405780a10181004600881010001004600588cd002215dc1318a1700050046009800b015a0024019800500ea02cc03e80ff0161002e005826300060064004400b800204042b9800b0005003e03a82490186275c18440038126008c00780bf002215dc27a80030012033c002807500410046004800f003a000c00b8005006200043198075003e004405180ff0186257437b84ef004a1dc434f83cb0e5e09ec22b402581e202fa007c00f004701e400040218a1601543d68130803f000402c88d080230004319800900a60124038400f800604bc18280030002002406780788007043c000c0030002002403a82c10126004400280090006008c01080bf000201d4012813100aa03fc6c780c311a2214445488d312ba1b6c6da801f09861f84007402580420c940018077017d008e00e80028043004400280090006000403a8a93025a045c28f8ad10261004618580038006) (ReplayFast.packedGroup 2 0xdb01260004003800280030014000803d11cd001600580030b960004319803112ea002408886c701ce005c00280ff009204bc006800f1d3603b2007c0090016000c08880310d8e039c2e580010c6625d405a840b03ae01ba005c0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h28 h44 h48 h56 h58 h59 h61 h64 h91 h105 h107 h112 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1710,(R Z2588 u122 122)⟩,⟨⟨(R Z472 u66 66),Z4054,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1210 u72 72),(R Z1874 u5 5),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u61 61) u157 157),Z2117,Z2846⟩,⟨(R Z866 u2 2),Z1543,Z2348,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3651,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1074 6),(R Z1744 u66 66),Z2638⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4087,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1269,(R u6 Z1915 6),Z2758⟩,⟨(R u71 Z714 71),(R Z1479 u125 125),(R u107 Z2201 107),(R u120 Z2900 120)⟩,⟨(R Z897 u66 66),(R Z1581 u91 91),Z2396,Z3255⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R u107 Z1789 107),Z2661⟩,⟨⟨Z578,Z4106,Z578,Z578⟩,Z1307,Z1952,Z2787⟩,⟨Z771,Z1499,(R u107 Z2258 107),(R u121 Z2938 121)⟩,⟨(R (R Z950 u67 67) u91 91),Z1622,(R u57 Z2499 57),(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z440,Z4032,Z440,Z440⟩,(R u71 Z1156 71),Z1836,(R u120 Z2686 120)⟩,⟨⟨Z625,Z4135,Z625,Z625⟩,Z1415,(R u71 Z2000 71),Z2823⟩,⟨(R u65 Z828 65),Z1522,Z2304,Z3098⟩,⟨Z995,(R Z1661 u161 161),Z2547,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1721,(R Z2593 u122 122)⟩,⟨⟨(R u27 Z480 27),Z4058,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1225 57),Z1884,Z2733⟩,⟨⟨(R u70 Z674 70),Z4161,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2858⟩,⟨Z875,(R u27 Z1547 27),Z2361,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3689,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),Z1752,Z2642⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u6 Z1924 6),Z2762⟩,⟨(R u71 Z723 71),Z1483,(R u107 Z2213 107),(R u120 Z2904 120)⟩,⟨Z905,(R Z1585 u91 91),(R u107 Z2420 107),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R (R Z1823 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨Z596,Z4112,Z596,Z596⟩,(R Z1319 u122 122),(R u7 Z1971 7),(R u120 Z2792 120)⟩,⟨(R (R Z790 u72 72) u112 112),Z1508,Z2265,(R u121 Z3027 121)⟩,⟨(R (R Z975 u28 28) u148 148),Z1629,(R u57 Z2506 57),Z3319⟩⟩,⟨⟨⟨Z448,Z4037,Z448,Z448⟩,Z1174,Z1841,(R u120 Z2690 120)⟩,⟨⟨(R Z631 u69 69),(R (R Z4141 u48 48) u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1419,Z2005,(R u120 Z2833 120)⟩,⟨(R u65 Z835 65),Z1528,(R (R Z2323 u105 105) u125 125),(R Z3102 u122 122)⟩,⟨Z1001,(R u65 Z1679 65),(R (R Z2563 u58 58) u178 178),Z3388⟩⟩⟩,⟨⟨⟨⟨Z161,Z3524,Z161,Z161⟩,Z1057,Z1727,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u107 Z507 107),Z4077,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 (R u27 Z1232 27) 57),Z1892,Z2742⟩,⟨Z682,Z1462,Z2154,(R u120 Z2890 120)⟩,⟨Z882,(R u27 Z1553 27),Z2372,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u107 Z1774 107),Z2646⟩,⟨⟨Z562,Z4096,Z562,Z562⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u70 Z1940 70),(R Z2777 u56 56)⟩,⟨(R u71 Z730 71),Z1488,(R u107 (R Z2218 u105 105) 107),(R u120 Z2909 120)⟩,⟨(R Z921 u3 3),(R (R (R Z1609 u28 28) u64 64) u160 160),(R u107 Z2425 107),Z3291⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4021,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),Z1827,(R u120 Z2678 120)⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,(R u27 Z1336 27),(R u7 Z1977 7),Z2797⟩,⟨(R u1 Z798 1),Z1512,Z2280,(R u121 (R u107 Z3039 107) 121)⟩,⟨Z979,Z1637,(R u121 Z2523 121),Z3328⟩⟩,⟨⟨⟨Z454,Z4042,Z454,Z454⟩,(R u120 Z1193 120),Z1848,Z2697⟩,⟨⟨(R u6 Z644 6),(R (R Z4146 u48 48) u112 112),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1423 u91 91),(R u120 Z2049 120),(R u120 Z2837 120)⟩,⟨Z846,Z1532,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1022,Z1693,Z2571,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3613,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1736,Z2623⟩,⟨⟨Z528,(R (R Z4082 u48 48) u112 112),Z528,Z528⟩,(R u121 Z1252 121),(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨(R u7 Z700 7),Z1471,(R (R Z2164 u105 105) u122 122),(R u120 Z2896 120)⟩,⟨(R Z892 u66 66),Z1569,(R Z2378 u112 112),Z3244⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3813,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),(R u107 Z1780 107),Z2651⟩,⟨⟨Z574,Z4101,Z574,Z574⟩,Z1300,(R u70 Z1947 70),(R u120 Z2783 120)⟩,⟨Z751,Z1493,(R u107 Z2251 107),(R u57 Z2927 57)⟩,⟨Z937,Z1614,(R u57 Z2490 57),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z431,Z4026,Z431,Z431⟩,(R u71 Z1150 71),Z1832,Z2682⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u71 Z1993 71),Z2818⟩,⟨(R Z814 u145 145),Z1517,(R (R Z2299 u61 61) u173 173),Z3087⟩,⟨Z990,(R u1 Z1644 1),(R u121 Z2531 121),Z3375⟩⟩,⟨⟨⟨Z463,Z4049,Z463,Z463⟩,Z1200,Z1852,Z2707⟩,⟨⟨(R u6 Z651 6),Z4151,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨Z856,Z1538,Z2336,Z3198⟩,⟨Z1034,Z1701,Z2579,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R Z1715 u2 2),(R Z2589 u122 122)⟩,⟨⟨(R Z473 u66 66),(R (R Z4055 u48 48) u112 112),(R Z473 u66 66),(R Z473 u66 66)⟩,Z1216,Z1880,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z668 70),Z4157,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1453 u61 61) u157 157),Z2122,Z2847⟩,⟨(R Z868 u2 2),Z1544,(R Z2351 u48 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),(R Z1745 u66 66),Z2639⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z4088,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1274,(R u6 Z1918 6),Z2759⟩,⟨(R u71 Z717 71),(R Z1480 u125 125),(R u107 Z2202 107),(R u120 Z2901 120)⟩,⟨Z898,(R Z1582 u91 91),Z2398,Z3256⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),(R Z1795 u67 67),Z2662⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1312,Z1958,Z2788⟩,⟨Z777,Z1500,(R u107 Z2259 107),(R u121 Z2943 121)⟩,⟨Z951,Z1623,(R u57 Z2502 57),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4034,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1158,Z1837,Z2687⟩,⟨⟨(R Z627 u69 69),Z4137,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R u71 Z2002 71),Z2824⟩,⟨(R u65 Z830 65),Z1523,Z2306,(R Z3099 u122 122)⟩,⟨Z998,(R u65 Z1670 65),Z2548,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z1722,Z2594⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4060,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1226 57),Z1886,Z2736⟩,⟨⟨(R u70 Z676 70),Z4165,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2886 120)⟩,⟨Z876,Z1549,Z2362,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1758,Z2643⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u6 Z1925 6),Z2770⟩,⟨(R u71 Z726 71),Z1485,(R u107 Z2214 107),(R u120 Z2906 120)⟩,⟨(R u27 Z907 27),(R Z1586 u91 91),(R u107 Z2421 107),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4018,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R (R Z1824 u44 44) u164 164),Z2675⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,(R Z1320 u122 122),(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨(R (R Z791 u72 72) u112 112),Z1509,(R Z2275 u112 112),(R u121 (R u107 Z3028 107) 121)⟩,⟨(R (R Z976 u28 28) u148 148),Z1634,(R u121 Z2516 121),Z3320⟩⟩,⟨⟨⟨Z450,Z4039,Z450,Z450⟩,(R (R Z1186 u8 8) u56 56),Z1843,(R u120 Z2691 120)⟩,⟨⟨Z633,(R (R Z4142 u48 48) u112 112),Z633,Z633⟩,Z1420,(R (R (R Z2035 u8 8) u48 48) u56 56),(R u120 Z2834 120)⟩,⟨(R u65 Z837 65),Z1529,(R (R Z2325 u105 105) u125 125),(R Z3104 u122 122)⟩,⟨Z1002,(R u65 Z1682 65),(R (R Z2565 u58 58) u178 178),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3545,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),Z1730,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u107 Z513 107),Z4078,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1234 57),Z1895,Z2745⟩,⟨(R u7 Z694 7),Z1465,Z2156,(R u120 Z2892 120)⟩,⟨Z884,Z1562,Z2374,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),Z1775,Z2647⟩,⟨⟨Z563,Z4097,Z563,Z563⟩,Z1296,(R u70 Z1941 70),(R u120 Z2780 120)⟩,⟨(R u71 Z732 71),Z1490,(R u107 (R Z2219 u105 105) 107),(R u120 Z2910 120)⟩,⟨Z925,(R (R (R Z1610 u28 28) u64 64) u160 160),(R u107 Z2427 107),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4023,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1144 71),Z1828,(R u120 Z2679 120)⟩,⟨⟨Z610,Z4118,Z610,Z610⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u7 Z1978 7),Z2804⟩,⟨(R u1 Z800 1),Z1513,Z2283,Z3052⟩,⟨Z982,Z1638,(R u121 Z2525 121),Z3351⟩⟩,⟨⟨⟨Z457,Z4043,Z457,Z457⟩,Z1194,Z1849,Z2700⟩,⟨⟨(R u6 Z647 6),Z4147,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1424 u91 91),(R (R Z2059 u72 72) u112 112),(R u120 Z2838 120)⟩,⟨Z847,Z1533,Z2329,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z1025 u5 5),Z1694,Z2573,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3635,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),(R Z1741 u66 66),Z2624⟩,⟨⟨Z529,Z4083,Z529,Z529⟩,(R u121 Z1260 121),(R Z1903 u69 69),(R Z2751 u125 125)⟩,⟨(R u7 Z701 7),(R Z1476 u125 125),(R (R Z2166 u105 105) u122 122),(R u120 Z2897 120)⟩,⟨(R Z894 u66 66),Z1570,(R Z2379 u112 112),Z3246⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,(R u107 Z1783 107),Z2655⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,Z1301,(R u70 Z1949 70),Z2784⟩,⟨(R (R Z761 u8 8) u48 48),Z1494,(R u107 Z2252 107),(R u57 Z2928 57)⟩,⟨(R (R Z945 u67 67) u91 91),Z1617,(R u57 Z2493 57),(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z433,Z4027,Z433,Z433⟩,(R u71 Z1152 71),Z1833,Z2683⟩,⟨⟨Z618,(R (R Z4132 u48 48) u112 112),Z618,Z618⟩,Z1412,(R u71 Z1994 71),Z2819⟩,⟨(R u65 Z821 65),Z1518,(R (R Z2300 u61 61) u173 173),Z3095⟩,⟨Z991,(R u1 Z1647 1),(R u121 Z2532 121),Z3376⟩⟩,⟨⟨⟨Z466,Z4050,Z466,Z466⟩,(R u120 Z1202 120),Z1860,Z2713⟩,⟨⟨(R u6 Z653 6),Z4152,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1431,(R u57 Z2081 57),Z2843⟩,⟨Z858,(R u27 Z1539 27),Z2337,Z3199⟩,⟨Z1035,Z1704,Z2580,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,(R Z1716 u2 2),(R Z2591 u122 122)⟩,⟨⟨Z474,Z4056,Z474,Z474⟩,(R u57 (R u27 Z1220 27) 57),Z1881,Z2729⟩,⟨⟨(R u70 Z670 70),Z4159,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1454 u61 61) u157 157),Z2124,Z2849⟩,⟨Z872,(R u27 Z1545 27),(R Z2355 u48 48),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3663,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1746,Z2640⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1275,(R u6 Z1921 6),Z2760⟩,⟨(R u71 Z720 71),Z1481,(R u107 Z2203 107),(R u120 Z2902 120)⟩,⟨(R u27 Z900 27),(R Z1583 u91 91),(R (R Z2404 u43 43) u48 48),Z3257⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3854,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),Z1799,Z2663⟩,⟨⟨Z580,Z4108,Z580,Z580⟩,(R Z1317 u122 122),(R u7 Z1965 7),(R u120 Z2790 120)⟩,⟨(R (R Z787 u72 72) u112 112),Z1502,Z2263,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z954,Z1624,(R u57 Z2503 57),Z3317⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4035,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1163,Z1838,Z2688⟩,⟨⟨(R Z628 u69 69),Z4139,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u71 Z2003 71),(R Z2829 u56 56)⟩,⟨(R u65 Z832 65),Z1525,Z2311,(R Z3100 u122 122)⟩,⟨Z999,(R u65 Z1673 65),Z2551,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1054 u69 69),Z1724,Z2607⟩,⟨⟨Z501,Z4061,Z501,Z501⟩,(R u57 (R u27 Z1229 27) 57),Z1889,Z2738⟩,⟨⟨(R u70 Z677 70),Z4166,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2887 120)⟩,⟨Z878,Z1550,Z2363,Z3231⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3701,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1093 70),(R (R Z1768 u3 3) u43 43),Z2644⟩,⟨⟨Z558,(R (R Z4094 u48 48) u112 112),Z558,Z558⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u70 Z1935 70),Z2771⟩,⟨(R u71 Z727 71),Z1486,(R u107 Z2215 107),(R u120 Z2907 120)⟩,⟨(R u27 Z913 27),Z1587,Z2422,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4019,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R (R Z1825 u44 44) u164 164),Z2676⟩,⟨⟨(R Z601 u5 5),(R (R Z4115 u48 48) u112 112),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u7 Z1974 7),(R u120 Z2794 120)⟩,⟨Z792,Z1510,Z2276,(R u121 Z3036 121)⟩,⟨(R (R Z977 u28 28) u148 148),Z1635,(R u121 Z2519 121),Z3321⟩⟩,⟨⟨⟨Z451,(R (R Z4040 u48 48) u112 112),Z451,Z451⟩,(R (R Z1187 u8 8) u56 56),Z1846,(R u120 Z2692 120)⟩,⟨⟨(R u6 Z638 6),(R (R Z4144 u48 48) u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R u120 Z2040 120),(R u120 Z2835 120)⟩,⟨Z840,Z1530,(R Z2326 u125 125),Z3158⟩,⟨Z1003,(R u65 Z1685 65),(R (R Z2567 u58 58) u178 178),Z3412⟩⟩⟩,⟨⟨⟨⟨Z187,Z3550,Z187,Z187⟩,(R u6 Z1063 6),Z1731,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4079,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u121 Z1249 121),(R Z1900 u69 69),(R Z2747 u125 125)⟩,⟨(R u7 Z695 7),Z1466,Z2158,(R u120 Z2893 120)⟩,⟨Z886,Z1563,(R Z2376 u112 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3757,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1100 70),(R u107 Z1777 107),Z2649⟩,⟨⟨Z564,Z4099,Z564,Z564⟩,Z1297,(R u70 Z1944 70),(R u120 Z2781 120)⟩,⟨Z735,Z1491,(R u107 (R Z2220 u105 105) 107),(R u120 Z2911 120)⟩,⟨Z928,(R (R (R Z1612 u28 28) u64 64) u160 160),(R Z2432 u112 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z421,(R (R Z4024 u48 48) u112 112),Z421,Z421⟩,(R u71 Z1146 71),Z1829,(R u120 Z2680 120)⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u71 Z1988 71),Z2806⟩,⟨(R u1 Z802 1),Z1514,Z2289,Z3083⟩,⟨Z985,Z1639,(R u121 Z2528 121),Z3372⟩⟩,⟨⟨⟨Z459,Z4046,Z459,Z459⟩,(R u120 Z1196 120),Z1850,Z2704⟩,⟨⟨(R u6 Z648 6),Z4148,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1425 u91 91),(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨Z849,Z1534,Z2334,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z1027 u5 5),Z1695,Z2574,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3641,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),(R Z1742 u66 66),Z2625⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z4084,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R u121 Z1261 121),Z1905,(R Z2752 u125 125)⟩,⟨(R u7 Z704 7),(R Z1477 u125 125),(R (R Z2167 u105 105) u122 122),(R u120 Z2898 120)⟩,⟨(R Z895 u66 66),Z1575,(R Z2381 u112 112),Z3247⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3817,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),Z1784,Z2656⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,Z1303,(R u70 Z1950 70),Z2785⟩,⟨(R (R Z763 u8 8) u48 48),Z1496,(R u107 Z2253 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z948 u67 67) u91 91),Z1618,(R u57 Z2496 57),Z3303⟩⟩,⟨⟨⟨Z434,Z4030,Z434,Z434⟩,(R u71 Z1153 71),Z1834,(R u120 Z2684 120)⟩,⟨⟨Z619,Z4133,Z619,Z619⟩,Z1413,(R u71 Z1997 71),Z2820⟩,⟨(R u65 Z824 65),Z1519,(R (R Z2301 u61 61) u173 173),Z3096⟩,⟨Z992,(R u1 Z1650 1),Z2537,Z3378⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4051,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u120 Z1204 120),Z1866,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1449 u157 157),(R u57 Z2083 57),Z2844⟩,⟨Z860,(R u27 Z1540 27),Z2339,Z3200⟩,⟨Z1037,Z1705,Z2583,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3495,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1048,Z1720,(R Z2592 u122 122)⟩,⟨⟨(R u27 Z477 27),Z4057,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1223 57),Z1883,Z2730⟩,⟨⟨(R u70 Z673 70),Z4160,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1455,Z2126,Z2850⟩,⟨Z873,(R u27 Z1546 27),Z2360,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1749,Z2641⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1277,(R u6 Z1923 6),Z2761⟩,⟨(R u71 Z721 71),Z1482,(R u107 Z2205 107),(R u120 Z2903 120)⟩,⟨Z902,Z1584,(R u107 Z2419 107),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1126 7),(R (R Z1820 u44 44) u164 164),Z2667⟩,⟨⟨Z590,Z4111,Z590,Z590⟩,(R Z1318 u122 122),(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨(R (R Z789 u72 72) u112 112),Z1505,Z2264,(R u121 Z3026 121)⟩,⟨(R (R Z973 u28 28) u148 148),Z1626,(R u57 Z2505 57),Z3318⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4036,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1168,Z1839,Z2689⟩,⟨⟨(R Z630 u69 69),(R (R Z4140 u48 48) u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1418,(R u71 Z2004 71),(R Z2830 u56 56)⟩,⟨(R u65 Z834 65),Z1526,Z2317,(R Z3101 u122 122)⟩,⟨Z1000,(R u65 Z1676 65),(R (R Z2562 u58 58) u178 178),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3519,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1055 u69 69),Z1725,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u107 Z504 107),Z4062,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 (R u27 Z1231 27) 57),Z1890,Z2739⟩,⟨⟨(R u70 Z679 70),Z4167,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2889 120)⟩,⟨Z880,(R u27 Z1552 27),Z2365,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R (R Z1771 u3 3) u43 43),Z2645⟩,⟨⟨Z561,Z4095,Z561,Z561⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1938 70),(R Z2776 u56 56)⟩,⟨(R u71 Z729 71),Z1487,(R u107 (R Z2217 u105 105) 107),(R u120 Z2908 120)⟩,⟨(R u27 Z916 27),Z1589,Z2424,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4020,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),Z1826,Z2677⟩,⟨⟨(R Z602 u5 5),Z4116,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1333 27),(R u7 Z1976 7),Z2796⟩,⟨(R u1 Z795 1),Z1511,Z2278,(R u121 (R u107 Z3037 107) 121)⟩,⟨Z978,Z1636,(R u121 Z2522 121),Z3325⟩⟩,⟨⟨⟨Z453,Z4041,Z453,Z453⟩,Z1191,Z1847,Z2693⟩,⟨⟨(R u6 Z642 6),(R (R Z4145 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1422 u91 91),(R u120 Z2043 120),(R u120 Z2836 120)⟩,⟨Z845,Z1531,(R (R Z2327 u105 105) u125 125),Z3178⟩,⟨Z1004,(R Z1687 u105 105),Z2570,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3602,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),Z1733,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z527,Z4081,Z527,Z527⟩,(R u121 Z1251 121),(R Z1901 u69 69),(R Z2748 u125 125)⟩,⟨(R u7 Z697 7),Z1468,Z2161,(R u120 Z2894 120)⟩,⟨Z889,Z1564,(R Z2377 u112 112),Z3243⟩⟩,⟨⟨⟨Z368,Z3810,Z368,Z368⟩,(R u70 Z1102 70),Z1778,Z2650⟩,⟨⟨Z569,Z4100,Z569,Z569⟩,Z1298,(R u70 Z1946 70),(R u120 Z2782 120)⟩,⟨Z745,Z1492,(R u107 (R Z2222 u105 105) 107),(R u57 Z2926 57)⟩,⟨Z931,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2488,Z3297⟩⟩,⟨⟨⟨Z425,Z4025,Z425,Z425⟩,(R u71 Z1148 71),Z1830,Z2681⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u71 Z1991 71),Z2817⟩,⟨(R u1 Z804 1),Z1516,(R (R Z2297 u61 61) u173 173),Z3086⟩,⟨Z988,Z1640,(R u121 Z2529 121),Z3373⟩⟩,⟨⟨⟨Z460,Z4047,Z460,Z460⟩,(R u120 Z1198 120),Z1851,Z2706⟩,⟨⟨(R u6 Z650 6),Z4150,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1426 u91 91),(R u57 Z2072 57),(R u120 Z2840 120)⟩,⟨Z854,(R u27 Z1535 27),Z2335,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z1032,Z1696,Z2577,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3644,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),(R Z1743 u66 66),Z2629⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4085,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R Z1263 u91 91),(R u6 Z1912 6),Z2753⟩,⟨(R u7 Z706 7),(R Z1478 u125 125),(R (R Z2168 u105 105) u122 122),(R u120 Z2899 120)⟩,⟨(R Z896 u66 66),Z1576,Z2382,Z3254⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3818,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),(R u107 Z1786 107),Z2657⟩,⟨⟨Z577,(R (R Z4105 u48 48) u112 112),Z577,Z577⟩,Z1306,(R u70 Z1951 70),Z2786⟩,⟨Z768,Z1497,(R u107 Z2257 107),(R u121 Z2936 121)⟩,⟨(R (R Z949 u67 67) u91 91),Z1620,(R u57 Z2497 57),(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z437,Z4031,Z437,Z437⟩,(R u71 Z1155 71),Z1835,(R u120 Z2685 120)⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,Z1414,(R u71 Z1999 71),Z2821⟩,⟨(R u65 Z826 65),Z1520,(R (R Z2302 u61 61) u173 173),Z3097⟩,⟨Z993,(R u1 Z1656 1),Z2541,Z3380⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4052,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u120 Z1207 120),Z1869,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z4155,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u61 61) u157 157),(R Z2086 u43 43),Z2845⟩,⟨Z863,(R u27 Z1541 27),Z2346,Z3204⟩,⟨Z1039,Z1707,Z2586,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
