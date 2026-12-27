import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15638077617) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 16980091067) (lf 122610245066907)) (node (node (lf 647199) (lf 140203706269886) (lf 647199) (lf 647199)) (node (lf 128105521160329) (lf 15033171975) (lf 128105521160329) (lf 128105521160329)) (lf 14161633475) (lf 8523603999)) (node (node (lf 7822122132367603810436) (lf 3408169) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 13134550210374361710628)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103820822) (lf 138554169589866) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6107586579) (lf 131407411765419))) (node (node (node (lf 1089541) (lf 1728691) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 1089553) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 68725718605901)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 11274616849) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 1585320401457348688)) (node (node (lf 86871620378758) (lf 3309873) (lf 86871620378758) (lf 86871620378758)) (node (lf 11879702697) (lf 119859250413626) (lf 11879702697) (lf 11879702697)) (lf 14027432133) (lf 135805726957799)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (lf 12416622745) (lf 1531274456545656852) (lf 13429788191944845393964))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 15033171973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819341489) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3358995) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 1884177) (lf 4094009387) (lf 4094009387)) (lf 113263053914246) (lf 1013431976714764448)) (node (node (lf 119307817394325) (lf 3522875) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550840499) (lf 17046683720) (lf 12550840499) (lf 12550840499)) (lf 7449731143) (lf 66527500738601)) (node (node (lf 12819112095) (lf 3539301) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 6375923735) (lf 139104127590573))) (node (node (node (lf 1417361) (lf 16980345020) (lf 1417361) (lf 1417361)) (node (lf 1035923583082487942) (lf 1105937) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4765294659) (lf 9298167940976408625308)) (node (node (lf 46732801155093) (lf 3244315) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 10404369013426501156891) (lf 3424585) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363446580124630417428) (lf 125359358771296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750395977) (lf 61030211084363)) (node (node (lf 10805829785) (lf 3473779) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 1794139) (lf 131407411994831)))) (node (node (node (node (lf 548883) (lf 130857723101360) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 999920078253867162)) (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 1884167) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 42336097181763) (lf 140202833862863)) (node (node (lf 1237015) (lf 3522857) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 12080185396) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 130307497681093)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 14698569923) (lf 1071986469458493610))) (node (node (node (lf 565253) (lf 17114783975) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 11274616837) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 53332555767837)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 125908377247941) (lf 123710025212121)) (node (node (lf 13745439023113) (lf 3473717) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450157) (lf 128655343566906) (lf 1450157) (lf 1450157)) (lf 15906480325) (lf 131407143526567)) (node (node (lf 2214846491) (lf 3440993) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 121510599237829) (lf 15906726061))) (node (node (node (lf 79790579942186610048679940) (lf 1121531562716496056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 1884165) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819243169) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3178773) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 57729259987013) (lf 1859683)) (node (node (lf 6789122479188201341064) (lf 3309887) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 15436775508) (lf 12550824083) (lf 12550824083)) (lf 14027448519) (lf 136904835916005)) (node (node (lf 14966579355) (lf 3457387) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 188021991850006) (lf 69826438324271))) (node (node (node (lf 1679493) (lf 69826438225983) (lf 1679493) (lf 1679493)) (node (lf 57727112241189) (lf 11274616839) (lf 57727112241189) (lf 57727112241189)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 83418980840616371454885892) (lf 3211553) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 12175328513094859710530) (lf 8634112179769926238370)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (lf 15101206735) (lf 59930564976683)) (node (node (lf 123705863938201) (lf 3375481) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 52232909905995) (lf 140203773452495)))) (node (node (node (node (lf 1597573) (lf 811059) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 3473791) (lf 15235113123) (lf 15235113123)) (lf 16980091061) (lf 1810525)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 58827026571307) (lf 16643981319) (lf 58827026571307) (lf 58827026571307)) (lf 55530505150531) (lf 1144037465621479630)) (node (node (lf 2080579607) (lf 3260715) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (lf 3825541145) (lf 51132995625029) (lf 68726792478821))) (node (node (node (lf 1613957) (lf 206716307046456) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 12482723845) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172895966150788) (lf 123710025179297)) (node (node (lf 10330320810210796666888) (lf 3408183) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 14227767368) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 9076870068535266394310)) (node (node (lf 2080595991) (lf 3260771) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 990910679573217476) (lf 139104127639757))) (node (node (node (lf 237585) (lf 208915598770268) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 16643981317) (lf 3154452519) (lf 3154452519)) (lf 12416589985) (lf 139103322218653)) (node (node (lf 14161240211) (lf 3326229) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651620) (lf 17046683665) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 57729259986953) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3178821) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 139652204838996) (lf 33538661834773) (lf 33538661834773)) (lf 14966972619) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3211631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 123709622493337) (lf 16040943823))) (node (node (node (lf 918828892453732484) (lf 1720444884026638398) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 12482723847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644392003) (lf 69825498701903)) (node (node (lf 99516339626131) (lf 3178789) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 59930162520101)) (node (node (lf 120407194820755) (lf 3457357) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 136354743648356) (lf 846777897163571364) (lf 846777897163571364)) (lf 696403) (lf 13355938164705535475754)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 12765570287955624935450) (lf 16040960209)))) (node (node (node (node (lf 1335443) (lf 2023635) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 53332555816989)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 17046683655) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 1144036915530023070)) (node (node (lf 253975) (lf 3440943) (lf 253975) (lf 253975)) (node (lf 1369121227842879504) (lf 138550545711156) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3440987) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 1531274456545771588) (lf 68726792478765))) (node (node (node (lf 319495) (lf 206716307046456) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 14227767301) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3244303) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 15033171985) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5302198343) (lf 123709890896033)) (node (node (lf 10330428900450345582600) (lf 3522871) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417827) (lf 1884232) (lf 417827) (lf 417827)) (lf 5302214727) (lf 9076870068535266164902)) (node (node (lf 6375596055) (lf 3391845) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 990909030104334484) (lf 15906676909))) (node (node (node (lf 630813) (lf 1711436585126035516) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (lf 104466222547104) (lf 8265136760400524181660)) (node (node (lf 46730922074131) (lf 3490073) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 12101532526851584983048) (lf 15772459235)) (node (node (lf 50031738740763) (lf 3162439) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (lf 16040845519) (lf 16712016041)) (node (node (lf 10625473221738958618640) (lf 3482023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 123159866671256) (lf 16040911023))) (node (node (node (lf 253959) (lf 140203773386943) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 14227767303) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 6376087583)) (node (node (lf 117108525703317) (lf 3211559) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 3244369) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 16644882552) (lf 846777897163456660) (lf 846777897163456660)) (lf 745555) (lf 131407546245291)) (node (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 122610379350219) (lf 16040730801))))) (node (node (node (node (node (lf 155655) (lf 130857723298000) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 122610245001371)) (node (node (lf 647215) (lf 1148553160883421374) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 15033491552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235375299) (lf 123710025195727)) (node (node (lf 7822230218758660702340) (lf 3424553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 13134568224772871192612)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (node (lf 1396146674166186006) (lf 139653681234026) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14698586323) (lf 129207851638955))) (node (node (node (lf 73733) (lf 135255098540210) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 1187973) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 68725718605853)) (node (node (lf 663569) (lf 3178761) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 11275477032) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 1585320401457348640)) (node (node (lf 86871553228934) (lf 3375413) (lf 86871553228934) (lf 86871553228934)) (node (lf 1450159) (lf 123157785346106) (lf 1450159) (lf 1450159)) (lf 14832771277) (lf 135805324288199)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (lf 16711622837) (lf 121510599237843) (lf 15906726117))) (node (node (node (lf 1630343) (lf 136905708339416) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 15033475168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819341473) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3391763) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 1884305) (lf 7315234859) (lf 7315234859)) (lf 126457193447558) (lf 1013431976714698912)) (node (node (lf 119307280490633) (lf 3178813) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (lf 7449862223) (lf 57731139051561)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 188022797254726) (lf 9298226494919463764140))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 1035923583015338118) (lf 1187975) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033730115) (lf 1826911)) (node (node (lf 46732801187861) (lf 3277083) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 87421711769747) (lf 3457353) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 15436873824) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12396576851988690042896) (lf 61030211084331)) (node (node (lf 123705863954585) (lf 3506547) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 52233044189259) (lf 131407411994799)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857454665904) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 3383707) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 999920078253801626)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 1884295) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 140202833862815)) (node (node (lf 1677910035) (lf 3162411) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 125909316706469)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (lf 3825639465) (lf 14698569875) (lf 1062978719843958954))) (node (node (node (lf 1122437) (lf 139654621749478) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 11275378728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8523341855) (lf 68725987057741)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 954875284410613892) (lf 123710025212113)) (node (node (lf 18143619768329) (lf 3506485) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450153) (lf 136351925076026) (lf 1450153) (lf 1450153)) (lf 15906611405) (lf 135805726941351)) (node (node (lf 2214846487) (lf 3490145) (lf 2214846487) (lf 2214846487)) (lf 12416524441) (lf 121510599237781) (lf 139104127639781))) (node (node (node (lf 79791760533807327459983364) (lf 136904768684216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1884293) (lf 1368103) (lf 1368103)) (lf 12685090993) (lf 139103322218709)) (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 128657088397396) (lf 837768498751226002) (lf 837768498751226002)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 188022797156374) (lf 1648378493627121710))) (node (node (node (lf 1417373) (lf 210015244632158) (lf 1417373) (lf 1417373)) (node (lf 57728185999399) (lf 11275395112) (lf 57728185999399) (lf 57728185999399)) (lf 5570617411) (lf 6510338127)) (node (node (lf 86321931657363) (lf 3277089) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 1876069)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (lf 15101206733) (lf 61030076801099)) (node (node (lf 15100813469) (lf 3408249) (lf 15100813469) (lf 15100813469)) (lf 33539064504349) (lf 52232909905947) (lf 140203773452463)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 3506559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091053) (lf 53332555817045)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 204823) (lf 3309867) (lf 204823) (lf 204823)) (node (lf 8781505959783715651750) (lf 15436513332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (lf 8120639529) (lf 51132995624981) (lf 59930565189709))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 12483338298) (lf 99517413499043) (lf 99517413499043)) (lf 17114325179) (lf 105180088500219139439820828)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026937276964839556) (lf 123710025113761)) (node (node (lf 10330428900450345598996) (lf 3424567) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 14630469704) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 9076870068535266394278)) (node (node (lf 4228112411) (lf 3309923) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 8117540287063797563540) (lf 139104127639725))) (node (node (node (lf 368657) (lf 208915598770236) (lf 368657) (lf 368657)) (node (lf 10846892702916925472774) (lf 16644087928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 855787295642878112) (lf 139103053717709)) (node (node (lf 7748434236364146507923) (lf 3375385) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 44535120437257) (lf 7181459491)) (node (node (lf 7969822190145161560200) (lf 3195205) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 16040714443) (lf 16712016101)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 136903762026649) (lf 16040943791))) (node (node (node (lf 253969) (lf 140204310388959) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 12483354682) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97322144410151951708749891) (lf 69825498701855)) (node (node (lf 117108525670547) (lf 3195173) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 11274879016) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 120409073901723) (lf 3457359) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 138553766936676) (lf 846777897163571348) (lf 846777897163571348)) (lf 6107603027) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 12765561280206010400794) (lf 16040960177)))) (node (node (node (node (lf 1597587) (lf 2023603) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 1089543) (lf 29140078338083) (lf 29140078338083)) (lf 9298010295745849426076) (lf 51133398294605)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 1843297)) (node (node (lf 87421443301523) (lf 3457327) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 139650057355316) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 12684894365) (lf 3490139) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 1531274456545771540) (lf 68726792429645))) (node (node (node (lf 581639) (lf 136905775456473) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 139103322218715)) (node (node (lf 5570224147) (lf 3260687) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 5302181955) (lf 123709622460577)) (node (node (lf 101715094462613) (lf 3359035) (lf 101715094462613) (lf 101715094462613)) (node (lf 417811) (lf 15704342600) (lf 417811) (lf 417811)) (lf 6375989323) (lf 9076870067985174806694)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 990910679573102740) (lf 16980484301))) (node (node (node (lf 630829) (lf 139104127525053) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 104465954111648) (lf 9298167940976811344028)) (node (node (lf 46732801122323) (lf 3522841) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 10201137176) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023240) (lf 15369789635)) (node (node (lf 50031738707987) (lf 3342663) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 136354072559706) (lf 33538661720085) (lf 33538661720085)) (lf 8781650092566125297862) (lf 1117020816129425576)) (node (node (lf 10625756950164884652048) (lf 3359091) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 102816351084699) (lf 136354006204568) (lf 17114718415))) (node (node (node (lf 385031) (lf 140204243271902) (lf 385031) (lf 385031)) (node (lf 128104447402149) (lf 14228185172) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3227943) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (node (lf 4228325399) (lf 16913318012) (lf 4228325399) (lf 4228325399)) (lf 680003) (lf 130307900334251)) (node (node (lf 3422871587) (lf 3375485) (lf 3422871587) (lf 3422871587)) (lf 12685107381) (lf 122610379350171) (lf 15906709713))))) (node (node (node (node (node (lf 286727) (lf 130857723297968) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 3506557) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 120410684874907)) (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8338874188302428700867) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 13134568226422339960868)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 1396149973103722518) (lf 138555109113976) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14295916739) (lf 1071986469458690250))) (node (node (node (lf 172037) (lf 17114800375) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 10200743941) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 53332555767885)) (node (node (lf 1187977) (lf 3211529) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 1585320401457250336)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 125356808634426) (lf 11879686313) (lf 11879686313)) (lf 15906513101) (lf 135805324288167)) (node (node (lf 8117414157133615939732) (lf 3375457) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 119311307530437) (lf 16980484331))) (node (node (node (lf 1122313) (lf 136905708339384) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 15301640197) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819308721) (lf 139103053766861)) (node (node (lf 12013707411) (lf 3490067) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 126457663250566) (lf 1013431976446263456)) (node (node (lf 119309428007061) (lf 3277117) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (lf 100949364644900102929465414) (lf 66527500509225)) (node (node (lf 10671579287) (lf 3391851) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 1540282755110715414) (lf 1957999))) (node (node (node (lf 1286277) (lf 139104060407996) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 10200743943) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 6510338139)) (node (node (lf 83417800140907063963435012) (lf 3326235) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 15436283928) (lf 15906349229) (lf 15906349229)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 128657893703776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12396644407632502292496) (lf 59930565173323)) (node (node (lf 15100813471) (lf 3539315) (lf 15100813471) (lf 15100813471)) (lf 855786745484361882) (lf 52233044189211) (lf 140203773485263)))) (node (node (node (node (lf 1204357) (lf 129757943038128) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 3408255) (lf 15235080355) (lf 15235080355)) (lf 12685058221) (lf 990912328639266970)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 1677910035) (lf 3195179) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (lf 3825639449) (lf 981901281160872082) (lf 1071985919098699946))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 12080021509) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070832476190) (lf 68725987057693)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 589841) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878448541828) (lf 123710025212065)) (node (node (lf 31338296188951) (lf 3522869) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 119311307415701) (lf 130307900350669))) (node (node (node (lf 684626317392527492) (lf 2072701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 25841275035683) (lf 15704342533) (lf 25841275035683) (lf 25841275035683)) (lf 12685090977) (lf 123709890928797)) (node (node (lf 14161207443) (lf 3227925) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 57729796874311) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 16712016103)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 1540282755110715414) (lf 16040943847))) (node (node (node (lf 1679517) (lf 210015244632126) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 12080021511) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 8523620447)) (node (node (lf 99516071190675) (lf 3359011) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 139648178307096) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 57731139264549)) (node (node (lf 120409073885339) (lf 3260747) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 15436906596) (lf 103916265447573) (lf 103916265447573)) (lf 1008921229322190992) (lf 61030076801067)) (node (node (lf 15100813465) (lf 3424633) (lf 15100813465) (lf 15100813465)) (lf 68723570860085) (lf 12765570287955625001034) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335431) (lf 203416228479026) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (lf 16980091037) (lf 53332555817037)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 58827026554915) (lf 16912449543) (lf 58827026554915) (lf 58827026554915)) (lf 46734412161093) (lf 1144037465621479582)) (node (node (lf 2080563219) (lf 3457325) (lf 2080563219) (lf 2080563219)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 1062977070778040516)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (lf 8120639513) (lf 46734814781461) (lf 59930565189677))) (node (node (node (lf 73735) (lf 206716307046456) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 589829) (lf 125905692565667) (lf 125905692565667)) (lf 17114325167) (lf 105181121531399715726917660)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 14630469649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 123709890961617)) (node (node (lf 10330428896601853558792) (lf 3473719) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 15033172040) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 8781695141208057757862)) (node (node (lf 6375596059) (lf 3342691) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 990910679573217428) (lf 16980484325))) (node (node (node (lf 630801) (lf 208915598639164) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 104466222612656) (lf 139103053717661)) (node (node (lf 1220629) (lf 3408153) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023300) (lf 13060772240729089523746)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 14966972615) (lf 15638241449)) (node (node (lf 53328528793625) (lf 3309935) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 136904298930329) (lf 17114718439))) (node (node (node (lf 385041) (lf 140204310388927) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 589831) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 6376087631)) (node (node (lf 117110136283283) (lf 3227941) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 59930430971973)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 139653278580836) (lf 828761849185206420) (lf 828761849185206420)) (lf 5704933443) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3539321) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 12765570287405265141786) (lf 16040927441)))) (node (node (node (node (lf 1597603) (lf 1859795) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 1106053) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 68725718605909)) (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 53332690051153)) (node (node (lf 711652314142883974) (lf 3178801) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 12482838586) (lf 11879702701) (lf 11879702701)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3178845) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 1531270608053633044) (lf 68726792429613))) (node (node (node (lf 1122439) (lf 136905775456441) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 14630469637) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 123709890977949)) (node (node (lf 5570256915) (lf 3293455) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 12027628456416746422278) (lf 1013431976714764496)) (node (node (lf 119309428007063) (lf 3391803) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 16643981384) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 1908841)) (node (node (lf 10805829787) (lf 3457381) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 6376022039) (lf 16980484269))) (node (node (node (lf 9887797121271134814212) (lf 16980476124) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 783718705347707014) (lf 139271) (lf 783718705347707014) (lf 783718705347707014)) (lf 103366442483872) (lf 9298167940976811278492)) (node (node (lf 29139004497941) (lf 3162395) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077006856) (lf 15369789603)) (node (node (lf 10404224882845128286226) (lf 3375433) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712209) (lf 1925227)) (node (node (lf 10805829789) (lf 3391859) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 136354476007576) (lf 17114718383))) (node (node (node (lf 647175) (lf 140204243271870) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 14630469639) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3309863) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169894) (lf 15436415016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 981897982156300482) (lf 13134568226422340206660)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 4228276247) (lf 17047535742) (lf 4228276247) (lf 4228276247)) (lf 679955) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 12685107373) (lf 121510733439179) (lf 15906709681))))) (node (node (node (node (node (lf 286739) (lf 1071986469257216176) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 3539325) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 999920078253867210)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 123710025195679)) (node (node (lf 7822230220957885309060) (lf 3506473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 6241755211) (lf 128108474425541)) (node (node (lf 4093911069) (lf 3539285) (lf 4093911069) (lf 4093911069)) (node (lf 1396149972701069334) (lf 139654620758136) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14295916691) (lf 1071986469458690218))) (node (node (node (lf 303109) (lf 16712130791) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 10201636888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 68725987057749)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 1585320401323032608)) (node (node (lf 18143619768341) (lf 3424565) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 15436562490) (lf 11879686313) (lf 11879686313)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 1302559) (lf 3408225) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 121510330785989) (lf 15906726093))) (node (node (node (lf 40134926082057) (lf 136905708208312) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 15301910628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819308705) (lf 139103053766813)) (node (node (lf 14161191059) (lf 3522835) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 15704662122) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 1013430876934635680)) (node (node (lf 119307817394313) (lf 3277119) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (lf 14027448523) (lf 15638257893)) (node (node (lf 12819095707) (lf 3441003) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 188022797254678) (lf 69826438324303))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 10201653272) (lf 22542605918217) (lf 22542605918217)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 128653061865496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 136354475212896) (lf 103915996995733) (lf 103915996995733)) (lf 14027448525) (lf 59930565173291)) (node (node (lf 10805813401) (lf 3252619) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 51133398278171) (lf 140203773485231)))) (node (node (node (node (lf 1335429) (lf 811091) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 3441023) (lf 12013887651) (lf 12013887651)) (lf 12685058205) (lf 999919527894007962)) (node (node (lf 1433735) (lf 3260675) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 2080579607) (lf 3244331) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 130307766132901)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (lf 8120639541) (lf 1744981) (lf 1941613))) (node (node (node (lf 1351813) (lf 25233924200) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 12080685108) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 68725718556749)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 1187912) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276495052932) (lf 123710025179345)) (node (node (lf 18143619751945) (lf 3359031) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 139650460008506) (lf 434227) (lf 434227)) (lf 1695823) (lf 135805189808295)) (node (node (lf 6375612447) (lf 3228003) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 121510330671253) (lf 130307900350637))) (node (node (node (lf 756683911430455428) (lf 68726792364093) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782947) (lf 15704563818) (lf 2751782947) (lf 2751782947)) (lf 12685025441) (lf 139103322218701)) (node (node (lf 12013756563) (lf 3277077) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3490115) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 138552693194836) (lf 33538661834789) (lf 33538661834789)) (lf 13893198023) (lf 15638257833)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 136904298930389) (lf 17114718443))) (node (node (node (lf 1679533) (lf 210015244501054) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 12080701492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570650179) (lf 6510338079)) (node (node (lf 117108257235091) (lf 3457315) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 128658162139236) (lf 103915996881045) (lf 103915996881045)) (lf 1728595) (lf 13355938164705535475786)) (node (node (lf 8264866511433774596240) (lf 3449251) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860077) (lf 12765570287955625000986) (lf 16040960233)))) (node (node (node (node (lf 1597575) (lf 2023651) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 57349) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 68725987057755)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 1144037465621381278)) (node (node (lf 188435) (lf 3359023) (lf 188435) (lf 188435)) (node (lf 26941189365801) (lf 136351522422836) (lf 26941189365801) (lf 26941189365801)) (lf 100344827939109294114947140) (lf 1062977070778040484)) (node (node (lf 14832345243) (lf 3391835) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 188423) (lf 206716307046456) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 1089608) (lf 125906229436579) (lf 125906229436579)) (lf 17114325151) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 14630920282) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4899528771) (lf 123709890961569)) (node (node (lf 10330428900450345598984) (lf 3506487) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 483379) (lf 15301640264) (lf 483379) (lf 483379)) (lf 7449747535) (lf 9076843046387410583718)) (node (node (lf 4228112407) (lf 3375461) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 972894631594852500) (lf 15906676941))) (node (node (node (lf 630789) (lf 1711436585126035516) (lf 630789) (lf 630789)) (node (lf 127004935774371) (lf 16912523388) (lf 127004935774371) (lf 127004935774371)) (lf 104466222612640) (lf 9298167940976811344076)) (node (node (lf 29138736029715) (lf 3424537) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 15504023779)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286613) (lf 15436824666) (lf 33538930286613) (lf 33538930286613)) (lf 16040714439) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 3342703) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 136354476007636) (lf 16040911055))) (node (node (node (lf 647185) (lf 140204310257855) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 1105992) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 8523604059)) (node (node (lf 99516339658901) (lf 3309861) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 59930430971941)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 15705358442) (lf 846776247694688404) (lf 846776247694688404)) (lf 5704933395) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 11658617006051033448476) (lf 122610379350227) (lf 16040927409)))) (node (node (node (node (lf 873787397950718084) (lf 1859763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 1187845) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 51133398294557)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 10201735192) (lf 96218878664867) (lf 96218878664867)) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 83573018345606) (lf 3211569) (lf 83573018345606) (lf 83573018345606)) (node (lf 11879702697) (lf 116560715481146) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 131407277777123)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 12544200348022960848916) (lf 13429720636300764741676))) (node (node (node (lf 1237127) (lf 136905775325369) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 14630821978) (lf 125906229502117) (lf 125906229502117)) (lf 12819341497) (lf 121510733455565)) (node (node (lf 82814444134824463330082835) (lf 3326223) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 88520954912905) (lf 3440955) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 16912449608) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 66527500738633)) (node (node (lf 10805829783) (lf 3506533) (lf 10805829783) (lf 10805829783)) (lf 32439015923739) (lf 5570617367) (lf 139104127590605))) (node (node (node (lf 1286289) (lf 16980476092) (lf 1286289) (lf 1286289)) (node (lf 1035920284480454790) (lf 1187847) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1597507) (lf 9298154428528259072156)) (node (node (lf 46731190542357) (lf 3195163) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 15772475619)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750412361) (lf 61030211084387)) (node (node (lf 123705863954589) (lf 3424627) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221082) (lf 1117015867454554264) (lf 140203773485287))) (node (node (node (lf 385055) (lf 140204243140798) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 14630838362) (lf 128105521160357) (lf 128105521160357)) (lf 14161600707) (lf 8523604047)) (node (node (lf 6641530511650192507012) (lf 3375401) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 1053955576194228418) (lf 13134568226422340206628)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103820838) (lf 136355146301546) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6107586627) (lf 131407411962027)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107357) (lf 121510733373595) (lf 15906513073))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2143e588bd134627522fec823090235d42fe885c9b230a4c14c85ef0bda055c0ad84e509c22eb24b3c9f712cd363e23b851b096136362c186089907362c63087bb1905362e430885f0caa33726c4c6cb16f21f345bf4d8790aa36164fd8d83914228245ce4d8186c20d8c1c48d7f87ce117266fc56b19bd318620a8c609afb149429087149af71f6412d87329aef35dc6bcc64f0f7e21726bbcc8d10ba217c3288c609aeb2fa427e4d738a5601c432887c29ae3149c2554d6f8a4e12c26b6c7d9101535ae030806301561f0c4064d6996821d0c5ba4d5f9ab61efc3e08d5e9acf359439e8d61015202ac557880d0e861ed455f4d658e7a00bc0188a370e86292c5238d638dae1c626b0cd5b0f7a1eec6afcbbd00e2357620a88609ab7217442f8413177935661cb8d57808e04e26aacb390e862bf26a9c1bf039611625dec647177935462a98547101517a642c89fb1142270c4ed876f0bd220526a7c41106e53536191843c97ff1f645ff4d4b984e28e265cc19d0a5632e26a4c32b08a9351e5f1882e9a8b0c3c1454d43864a0a326a0c9eb105d34fe5078d3d995a20ba69dc9d912c534e63c787149a6f092c39d4d35947234ce6948c969a631f543994d2f84960dfa696c42319a934ae62889ea9a532614418889d13e5349e17080709a4b1b2412587329a472614381889d137d34861d488469a3f0ea44224d1d914226242e14d1b90a2346662289fa9a1b29446868113144a0ebc65588449a2f1f3c5f74d1594022142689c8a114123352688cc2d0b85343e4f7898c9a1b209c5244d0b94162622684c8bb13a6251a683c23d0eaa1c5a682c7bd082e217a681c6d910453406013802518cf0cbc6334cc1847a1d5436c87a30e2d14d629a8cc099ff0e7c64c4c75873e31d2645c029004a322a67ec34107f60dc245fc39f0656114a44ac085112a22fa67dc3ed078533e62bc86650bdd33de40f878699eb204c2ce4cf3865e28b2678c32f06c133be203886299db1edc0384ceb88222182484c9f504e6227e44f890899d31e8c403490393de240a673cc45136d339666d885499c7248c1b04ce198b6303a66fc7b7101933763dd8cb899b72e444934cd99722260266bcc9714713356336886e99a732ec4804cd18aae202a667c7e910f5333662289a499970c3404c4cc9913226a25e0cbc11411331e3a68842998b19ec3e38870998719c43528cc18a6e21aa65fc3a3108d32f64ff8924997727fc4dc4cb98f7a01c265bcba511fd32d609c8cb393e632c64d688d8985730ac4364caf88ea16c2656c89913d923764fb88dc99571d345244ca990de150c4364ca786820f7a652c08502be22dc651c9f911bd32864198c9f988e21ba64ec5c30a8221aa64dc8a1141221ba64cc32b08b5325e0148025192132563ed85691011324e2548070992315c42ce490591362412647c4a30b6132363e080709917189c2d04c898ea2321e1d68844990b1f5443e4c838ca62172640c85518ff27ac63ec9ff13f9309e0148025184d31ee2198b9e98f3199c4374c23984609ca61ecc3d120931de203885e987330e44974c7586561172639c7c50e6531be2c18c6e98e313ec3074c6f8c6e1822636c361125b227c4964c6b875a0cac1454c69914228244364c6786c23196492889718c727ac4194c61882601c262fc9eb13fe24941b04c5d913a261262dc59d18b326f44ec898298af0d8462ac98518a726b44954c5193fe25fa627c3a7109131365e9892898970e7c11e8284989321b4623c9e9188b282c5044c4397c620d2620c61710a930fe4b18c3d93b227c261dca09187322844f4883291f7279c47d4c37878224ee450893a986b0cc4619c027004a0d82611cc23120930c63a4884292cb22744b24c2f8f56217a616c98d185727bc5074c2987462112613c5730b3930964b18c23913630864f88834983f228460ec9e91069306e3ea880a983320d45f0cbe11249304e01480231825305e208845c982b104442f4c1389b214cc26e491193a62442608c33107da0d72607c4990e01303625485ad06ee103c2068070981715cc40a4be98a3a2fa2604c7190e2e14a43dc8070980f1c6438b852909552fc62ab8bf0980b1fac2ab809898070ac43c64c0184ae1d4439b4bff8fae02625fec7cd0f192fee4bf89b90b3a1c0406a821506ed2fe623e854f09812fde413882297eb1b2c3c8876e97e7282c4e14bf1862202625f7c82510f52fb6371801e97d7171c0898ae097d3147c42e4be790420f443044be58fb621ea5f1c9b917c327fc4f54bdf972e002a5eec0d50b352f6e10a871a97b3032c4114bd787be073c3044bd582ea18225e9c89b13792f460898380979f12642cc4bcd8b8e166c5e08988979714ac3c24bc987be206c43e4bc7912e24941af4bc590521b7c4114bc3902e1e125e0c8a112f92eae005822517552efe2c58589003d2ef632280709777102c5d14bb98f0e1e34172851f00e12ede45b888b80ba222c4554bb584b20c4a5d9c88701b62ec6442800a975f1b9427d878a975b002c5d5c05d110a27dc4544ba993ee22125d3c37f13d22e96505892e97471ecc3d88070974313e43468606973f0d041fd83de973b108c4364b9b89322cd25ccc4f509092e5e042888913f222da5cac8b701092e4e4288b91913228025c7c9db141627a25c6c47b08ee1e125c5c0fb0b6d) (ReplayFast.packedGroup 6 0x118c28282c10bc614ec0c7805d09ce259c4544e1f958e1b2c70b8e1b8e7a376270bcd470dfd22665f186fe8bbf1bac09288991c2e386c02f8a2310c216ac08381010032006c06383450bbe208c70ec82915852e3e40a8b8f1069177e40b86e90faa21ec35485de9c37017c511882510c216ac08381010032006c06383451046376c3744e17958e2fec70186cb1132385c70d88611c2b018c02f8e149c372b1c3658bfb024a22647018e170116021c031805f144621842d581010036031c06184ff0d2e183a70bce17156e386631d88609c2f02ac053808b010e178470b85ab0d321b0a70bc0d51bfe2b2c55985731c0a2aba70ac5ab0cb1384e1ca88329c2313fc3074e0391321e3c563879110be2b3a44ccac711321e4456784111c05383e2b8859a9c0722647018acb07ce03545fd8aa707360d94492889713d620d4706c73d1b3d22667018acb07ce03545fd8899154e0e6c6eecc6506c922661f38ac70d960dbc1b68e0b0dfe26ec44c8a011bb9382e05480a50e7a1d041468aa29c0b368c24c8c5a9c070f9c09286eb015602a402f8a231c0a380c3c7880d10ba20ec3a685ab020e04041b380190036031c37488229c0703545fd8ac70d96380c6ff8aba9c0f13fc3064e0397f62b1c36580ab0152022c0448e031412228449189b71c0e1bfc39e8845104e20943f6880a9c0737c47014e09904e2b0a703c3e701aa0e241b68365154d380e05580a91586380c4054e0581aa2fec56386cb0dd602ac054806300c22b3c3e187911bfe2aec6f689fb1402228444c8a0913761bfc39e8ac3100e380e60d87c515a63806336886a9bff173c5578ab30ae2126462d87029bfb0cbc6e34bfb84ce2b2c5fd83ad07462a8c1118aa697f708541338acb17f62a8c1118aa719fa37f405480a70112021c422845b104a10f26fec2671beb2b2c6f8c74d158537be19b838097f702a4052875905192e465c889ba84cf099c44b89eb17f5374e20e842308b210045554dd1851a372639e882e97f7085405480a5110a2a8c417873d051a221e1c48832910b1d04241c3931069099e56386cb137227744fe8dd11546088c553848315961d045fd8def04ce0f9c1b6841107f62b3c55587911baa1bf442c856f1be1099e6e88aa31bde088c553826707422a7a133c4831596374455187411bde0e2441a89f3113a23644f488a1125e2fec2c78223154e08644ee8215158e1b2c52f8a1f1bfa0ddc1968dd30af615f40898383001637d41338885026e221c0c28dc89bfb120c5658dd115461d046f78389106a27cc44e88d901aa044c6fa4dfb892e1bf26fcc57b176137d61c48135008e2aba6f7cbfb09062b2c6e88aa30e82088c55382151bde2a7c1ce883513d227cc450889d125e23646fa837106f20cb406a81130706099c09a4df7822604d26fac3e71ba22a8c1118aa713fa37762088ddc9bdf029c052808714c603ec1ba8149068a048a6eecdef158d2fee2418acb1ba22a8c1118aa713ba26e410a8ac70d962acc2b88dd317f637dc1b84bfb958e25fc4ee8dd11546088410c8223154e120c4dc8acb0e822acc6f186cb0ae2374c10a8a5f143e026c045806300be288c6fa8acf1bba2a7c6f086111bf20ddc5fd81010926006c05680c70186002c27f8885110e22a402e861f0c1a2ada6f0cde31bc2166c2498dd69bf32b1c4dc8dd11546088c5538483159637de6fa8411159d37d655986cb0f22368c5574ddd828a37741bb4df38c4e21426f8c611090e16e26f7cacf1bdb1e444294deb8aea15dc5d64de586860d1400f4de38d961e4c24d86fc9bc31b2c37e85a10b321e4c6f244839ba22a8c1118aa713ba26e44bf8215090637846f14de58aea375a6f1cac71bc62acc55787431bc937a609b8de7925e282c4694de5958e1b2c37e878f0f222b3c42e86410b562adc1ba85791ba5378e36585711ba6167406a83749bc32b1c36588411b3e1bf46efc743155d376660d8ac28907120c5574dd794be287c04d80d901be2eb2241c6fb090e37445518223154e086411089fd13ba085424c8497091a2acc1d185cf15761bac045808700c6018402f8dd70ade15e46ec8ab70f86190443085b9080e0d9c07a81770c1a363427f8697090620944114dd78dd62b1c365806300c2375c6e987c306e237762038dd51555376e3a68c1a9bb3297c50f809b0afa15e40058ab7110a221c454805d1bb22b3c320885c9bb318b44284dd79ba60dd41b885ab07ce21744298ace9bab0cdc40a4dd3865a20526e8c215015202945618dd115961d441d6828c98570dfc61589329ba32b0c10a80a9014a1d3c143824b051a0e2441989e9114224bc6dd83ab1b9f044c54f4dcd8f8a1cc26cfc0ab0152367a6ddc38907060cbc6dd44cb8b92132c09a488993f222225dbcbb70109372e08985c89b9323240744dc782260e0a6e2c32f0701370e3ba87710a12139a6e0c3a7051936fe2088aa69b7b03741af4c9181c232426ddc39f154d306e05580a9183536e61ee8aaa9b6f22a402e4db5815602a439e880c9b67198c3614db18446303a6d7c38f106536b61cd88329b57366c42a4b93972627b26d4c43308b1369e2b88da581c2166a6d1c73f09321bf25d8c8871761368620e83e708b136766ce89f29b3f1e3c4064d9d98ba166a6cdca011b3322644f688329b2f03841af4d958dfa364e62c85989aeb)) (q (ReplayFast.packedGroup 6 0x2ac05480a71cee228422d845d10f20f9c40588090f1e215c4fe889713d637246fa48a18152029c1c483a307422b2c54f8e910226215441983e713d21164450841d086624bc6f78aaa9cef2b3c05580a9014e018402f8aa71d2a21e443b843310162024555841b0f1e0fb422e88591d222b2c4208e769d2b2b3c05480a708b611641f388551d222b2c4128de110f93a4e56387cf10113a461c48d9a9d1f1cf441a45fd8bfa022c04386410c961a4a5d4c00b1752239a746c5fd0116021c34b86370d313a2e05580a91cfe1cf441889e913d6228444b8a0913fa21ac42887c51d131e3c4044e7f815602a473f4e8787ce114a742c0fb02a53a0e05480a708b6117420e83e710de3a0668c88549cff2034405878f0f8a39f64288e7b9a3221aa73cc73f155d39de6f888429ceb227c13b4e7398fa269a738c32f06b939be20e887c9cdb240c4d44e6b81ea0dda443c887104539a63bf83e49ccf08f41464e65815602a44054e63815602a43a6880a9cc31e3c37e4e5f81c20d8272eca0f126727bc4994e5984460d746268c0e9ca303846ce88349c531b7c3c246a98152029c1c48c168bfb022c04385fd0d521a5a2fec06300be17f433086850cbd17f63548e510bfa20942eb45fd8d52394433185fd0bae18447148d1d903e2acc0448a631082176468f83b1155e395472c825d1a3a2afc72dc7b50e2d34762b884991586166439b897d096a347272cc81f0116298c00e820b0982395e39b8ac29cab0184511820504811c7e4c889ad126d17f62fe808701161aa434985fb1ca2198c38f8ac29ca737541bf89dd13fe24c24edc8a113b62052443c01900361ba238fc8230d922acc2b88bc50dae221c55f853b01a6042460d871f10fa10cc55585c71baa2fb64c589ff13b9221e5318a230dc22fb2354c6a9110d38e62ef8a9e9bc31f5456148879566378456588870cc6184471c8a9f1c2615c47064e519566378456588870ae2198c308808b010e018c02f86970cc238e454f83951ca2383670689e89ca302ac05480a7106a1cf4405880d10f2393642d84589c73029c052815102960eac1c480d51546383c726897e999320cc3518cc913d9378655980a5110e029c71c8151153e211c2b886630c22022c043881b104a1a5c34c85df0c76262456788a112fa27ec7078de11c9f0f9c42a4e4387f610f271ccab30cc6184471c83af153d38e61d18bcd154d389e1d18aa6979b15c444ec0e11c71221e0848ab30ae2198c30880a7014a389c5538bcd1596171c44e898901aa03844508a9f13d2221c0a94bcd956618443318e27154e04242b88e43153e03845e64e43814e02940438a63024603041d781529c4f029c052808714c6389c7218acb02420ea40a94e43821215c405380a5010e298c2e38989114227a4090815307120e947214e45873a3922721c835154639063a28aae9c4f042406a889d8ae22f322fec6110116021c531806300be17dc32f86990cb2389c3548e430bfa390444e4e3f9a1627a244ecab3103220847228389014e029444e8a9f0296035471f8e0f1a420e944bf8acb1546393644b89eb155e39263a28834913b2acc4108e450152029c22c83891042198c0448061083a39244c8889d126e044c1c08d9f066e0ad41f18aaa9c9722844c48e469c93391c5594e458ae2198c05380a502a22a7c6f08e399c7a383a6f0c0d501c20dcc55345fd8bee018c02f86590d52197c043808b0d32389c55b8821103a206455986630c2202a4053885b1c8a38e454f845b10fa1f1404585fd1c8e2624450897d1bc2369c5534de19316225c4cb857114be287c04d808900c2101c1b58aab05661e2c5638d911316225c4ee89c5131222844db897d0b32121c38d8abf0d96302c3b8833d0dea1e546f04e478ae2177a721c08700be03440bc4e399566029c052808714c638e471f8e429c73029c052808714c6390c2b880a7014a035471c4e45815602a443c88089c73383c1b6897d02a222840848e389c87052c720c0cd024538fe02f8a23018e041271ece0d12f938ee4508e399312171a718ce3106bd389e00e80190bee16326cfc0ab01521f3c3d28808937b37c46ec889b9be22fec56386cb15a6367c55d85cf155e2acc2b88499181e26dc4de88a1113626244ed8a09130620542cc8611015602a4053880b0d861f143318e269c5b1f144034d9f958e1b2c5fd8df115a619b46cf86ff136e228450480ab015238b271bc3e706b938d630886c29c6715c42cc4e319a16248a717c7c510d538b643587c5101538ae05580a91be22032706c8a11c1938a66f888449c4f21c4712c37d0b8d38364c485df8226171a29dcbfb158e1b2c06a853b153e177c5598aaf0ae212642ce8983113626f43818e0d181d387e39f8d47181d177e06a85df159e1b2c2e980fb0b562b2c5538aaf0e7e348c4f5889713721bfc702c78f10b9380e3e288089bff0d941f388629a470e3c41a45df8d961e442ef8ab30ba62b2c557873f1c2d177e2ef8acb155e15c470245df9bfe2aec55786270932348c707453b97f6380c2ef853b1c3e2b2a711c3a7108938860ea86a49c3f1bac0548df11ad514ee567806300c21bac3e1853a938727ac41a453b958e1b2c70f8ad31c2e1b2c50f80ab0152026c39e88070f8a0e5441989e913d6228444b89c3141226e44fe8bf50ee221ac3818ded10a2) (ReplayFast.packedGroup 6 0x14942b64e238eb2388a6cac5731b2927764ee88149e0f131c3504f0589322cca781c2310e2d332e0208cca9e031f7477fc43910f93bf6020830d04b93bee01680310b6d3be658f8b1d16423bde2b98bce9dbf088c24c8ede9deb1d4c38e4c0b8932302c37e8bd313c13bce549809889031824305848109fd3bc63658b769bab06543064bed9baa2fb42ef4eef93ee22d2626cc4d06b93bb623b84fe9dd700b40cf8cdc9dd320545f685c29dcf00b401885b891532b0c4548ad310523b8e2fe87d510f522a64de8acb157e099c30888a9157618dc55985711cf23b8a454cee5159e26f45658abf0136287c308866d1dce20bc4f589ed13fe27bc4fe89a9141e215442886a10d46380466a8187059e1e443cd853505f601743e588a9139f27dc4e74ee79cf22b2a772c9bd15962afc73c89bd1596099c3208ab30ae21844771ceb309322aba770c33106b93b7e2cc8c590e013b761eb81769db7280442c4ec5904a210a73fc79110a139963c78850937b26f45614de59446298c6f24d6b8f9a1cc2674c0ab01521f3467449bd8bfa26f4133874d01120184531808b0f9a35aa713ccd90b3126064f789809ad71b7c4138731098200742c484fb0f1a183c15983db104534763ef887a937b1d344de8bbf904e210a4dec82704ce2efc36b8abf1be2347431d8641108a26f46ef8ec50bb134766f88bbf0dae02a46b54bbf9be22efc68e49bb93de26ea68ec827108a2b3c13380ab0152184476b880b0faa2b4c68e8abb0c6e17545598a9f0ae2214450089ef1302166c0708e269a3b2b3c308866d1cfd2efe41382671446298c308863b0c822aec6f88ea518362afc4228ad3113619b468e8823177e39946ef8c0115453996133863b157619b43208ab31cca1f142b884b50b863b664c889ad142621aa46bc9ef11ad25864f789609daf02ac054878f101220343e68747158e1e4455f4e99883a3a6276ac1870d453b4e07a83729273253449c4ecb8f060f92751c0cf02ed3a563e2878698a70eac22942678bfa02ac053805f00c6099c62986c50cb1393674a836098a73b2c5658ea30c962aec2fe8ac31da22b4c55b866518a61cf441789ed13de3932768c7d51371314e7658acb1d46192c55d8ab70cca2b0c6298abf1cca306c3e28ad310d6283c4f789ed1cf220ba767cc4710d52826504886e9d9b34fc4354ecb84ce3b265618cc7904e331a763c7c51cc62b0a6e9c0a9014e374a762c3b115453a8e13385fd0156029c02f80631d453b0e4288a0113de26342e14ec182962a7a75fc0ab01521e3c3c888070f9a2b1a75ecc7f10613aee1f38c809d731f144364eb78682340a75ac7490e65314e2fe80ab04ce029c02f806318a63a8e362865c98a7314c05580a91d453ace4178eb19a561662757c3451045314e6298ead8f9a2b0a752c7b5015602a43a9880c98a71ed405580a918a61d1c4064c538112022c6f087ec972f1b5c11e874b0e3126164c28c5306bd237e2438598913b1c7c1c0426791be2b2c031805f04ce173c32f85d5153e2acc55b85790c222e5c5698677113a2a9c60bc0a9014e0e8c60b4e8b803200742c648df956e17f446f86771d4935fe36586fe917322e4042497f98fe20ba46fc267156e15e452f809b0c222e5c5698d7f106627ac4f689e913fe27bc505897f132e277450789890bda17bc435886f0b86171c17d8541036e11a405b8085116e27e446f89691d5a2acc3258e8b159d3ab6707859902fe14140ae84e907761dac40a4e9f941e3a0e4f7898d0bbd38563a387149aff2e5c5698267156e18446bf864b15662abc1c485790152029c70a89ef141e3a7c4374e15930226344f685990b8613244174d7f871218447418ace8d530e3c3548aa6983f0e5454f4b978bfa307a1dec00b04a22e5a133cab70bfa029c052805f00c62aec32c865d1c2a35fc1de81490712099c752cad3183f378456189b9905221ea133c5d315962abc30885790cca099c5614837899a1a82133c0ab0152307c39e8747106e2afc4f589ed13d227fc4f78a0b137226a450789890d4221ac2e184c70f8a20243c787a504ce1c1260fc0ab0152203440587b50f8a2afc435873f1413307c50443bd957617f454f8ea515963ab45698ac30cca15e405580a90c22398c3a687c50f9a2034563878f0f6a216c55f86cb0bbe262c4c889ff135a265c4e28a130bde1dc44388155051e0ef420e83e115553ab64128de110f53aae3da885e9d5315e433285de9c9b02ac05480a7141e21ac43787c5083a3932752c82d0bb935fe0848d7f15a63a943338a5f0136184409285790b8e262c4c4899113fe282c4d68997134a284c2f786a30d423354435817d035214d417d8ea7810a22ec4e988eb03b13a960438a63024139367268808999b33343514ea38f6a202270ec423066e21bc72e83809aff184470e8d7f15553a863ac88449aff19942bc810914be02a4053809b010e298c50f8121066e04f42e3898b13fe24f44cb8d9f158e36447508d7f07813a8605480a71d3f107422d4e1d8bfa10cc70e887e9d3b30e41c049ab935a26aa74dc01b02ea384274cc10907013a5e41084fb175e0f6c3074e9584462a8a748c5790bbd3a361c483af1b9e0e0273bc78f0e2d37d61f688549bdf21cc3c248578f0a207c1ef45fd8c223a342fe8856912f225c4fe88509143366c4284857959e))) (q (q (ReplayFast.packedGroup 6 0x20cc4f589ff124a3e841f383ff07fa0d744438071042a2034290871c9f432acc51d845903ba0794443880d1afa15b27cacf9916622d2445a8f9f169a1f545a8873f168e3d645598a7b17fe22dc22d81e51f293e7e6448b48939327644e44f9d976a20ca7cdc42910d93e6645b88b50e7a2acc51d8b3116923d7c5a88f97169a1cfc5a3832b100a3d6444383ff08b207ac7ca4f97904e32227cacb451f122d327c9c96709cd3e463be860c9f133e244194f5987120e3c7ac492793de249a7c7c5791a2127164ff89c4916f0cac45b4f8b8322115a7bbc66d1ea522de3e288b50e7a2acc51d88b707fe0ff429280709ebf20a443e4f3b904a21f245bc7c5116a1cf45598a3b08aa11641c483ad169a2cc439f8b49168e20cc292880510161b5c3da888713d61e3c5a781eb033a06444ff8b450ada27f42a3854910a21cc430b88190c1a2d0a455cf7b0f8e021445b89f911563ddc3cc879700b93cbe150831299731eb43c2851b0e292ed679d89ea91b307241ef48b5956628ec1958cb9116a3d7c5a68f2f07562b741cf8b0b1b5a27b44f78a0f13d627fc4fe88d9156628ec43586631f162d145da83e707fe11341fe885500e218447c6c56b0d852ed67af8b4d11b23cbc1d58add073e2c2c19588b51f162d1453d8ab3147611640f581e5176a29ec5598bff16913e2e6d68f8993da27bc7c3ca0f1c0122d61958ab3147622d465ccb4f080211644a9c85f1972218245ac7c506563d7c5a68b311e5e0eac56e839f161636b44f589ff13fa0e2446c8ab3147622d41f383ff07fa214c038878f12a620242b58b44916b1f141958f2f073e2c2c46c8f5f169a2cc453d8ab3147611640e988b5168a07ac0f28bb596921d3c4058525100a15a4038809905b22ed27c1c7a70f5201c27bec2a907b93cbe7af8b4d14f62acc51d8f83168a0cac22a845b07f607b4585804d065e0e3c41889eb13fe24947be8f2e9f0b063442a4f839ebe2d3446c8b31156228e453c8ab3147620bc4f589ed13fe27bc4fe89251352283c195845508b60f9c1fd840107fe0ff40e98b0b169e01c4197838f116a0d744298501059a3dcc7bd886d19863db2777ceef01092626276878492c70b6415a48d996a23d7c5a6896307560e7c56e8b0b1b5a27a4505898911b22d147c1857916861a1479a4f838bbe198c79acb491a1320a443f48d99ebe2d345988b5112c60eac56e839f161636b44f989ad11b227a45058989125e27b44f789a913d627fc4928389065e29ec5598a3b009a0ed45588a790d360cac089838107060bdc1258d091e6a0f9c1ae8215050e3df63a78b489e6b3cd422c881b03a621fc09b8663099e172a4b1cf5f169a258c585838f106227ac4f489ff141624944978f7d168a0cac79bc32f14f62acc51d845508b60f9c0f6835d15ba013410a81131e6e0a0a7becf5f169a258c585838f106227b44f789a91a9210045a78f7d0f1e0cac22d81d31f061f545a44f83910220243318f818aba1a927becf5f169a258c585838f106227ac4ff89fd06563c9422a496387f635224a9c82f13d627fc4fe8f7b065e27b44f78a0f1ee627a4505892f135227c44ec8963124a09945588a3914f23e04436886b085219c404288b713f222ac4798f7d12a621541f9805d0a1e144c35384dd025604bc1c1836103e608a27c0c32f105e27b44f78a0f1ee627a4505892f135227c44ec896313d627fc49289fd116a3e0433885370a821a8426d884f025e0d7a7c0c32f1eea3dec5588a3914f2021445b88bd13f2268c45589d512a621541f9805d0f2e1f2a4a9c62b109e0174166835c916b20bc4f589ff13fa3dec4f48a0b125e0cbc1c78f750f8a27b44f78a0f1ee626a44f889d912c624941328ab1147229e46618085116e22d44fc89f71156254c4518f770f1e3df45a38755100e157435286a710d218ac4278f7f07020d7c09480489eff136c26e846109413df63cd879d00b93dee3168f7987ea21527bbc85310a20fd41f9862b00b93dd617d82f906fd3dce2158f718ce621ba7b7c0dd07ea0d7a7b6c429176d34267b6866f0cd634227b6c6a50b96075425c8d089ed706341af4f698c0e2d0a7b3c20307b922c602e89a311613d9633b8f638af2170a7b0c61716853d7e3ac8c871ebb209c5a44f5b8d762032292c8050a4a202a7accf2d16153d5e41288449eab070c22d4f53865e044c1c683830e3e172a7a8c1eb08b12226444800a9e6b3cd422c4cf799ee0f724aac9e712a93d3e17682eb06fd3cbe22a8f2f05193d36200885e931b27bc4c685c69e931f144348f489e97030c0c981049e93172c25a87349e8f080c1234f45841608241ee4f43903e1b6436e8f41856a0f7279fc61710a13cf60898adc9e7727fc4fe88529e730b541ee4f3784960e0a684c0851a1210b279acf2907bd3cce3338ecc9e630ac41ee4f2f87ce08541ae4f2d847a33f2795c3fb08ad3ca60de819103dd3c9e0f2817303a13c961f388529e4715e45a14ced87ca0f740ca8bb8910f1ee467640d181a2221a4acc9f712b13c8637f87050d9a127278fc33708460f0a78ec5830c8221846c68f1b8c0e0b940ca8be900e13c663328b0c9dab28044d4862d1daa215278bc42b0d0221ba78ac4c10a92155c4034f1386160ad2788c6550ca601c2787c64f0ca201c2786c37506e2067c0804c07980e3c2e01887189e13) (ReplayFast.packedGroup 6 0x1a5404a86909f67024404686969f63161437288229ed31c7c1c14f4b839a048a796c6e10e6130061b983790686090a027c0a5009d2a6e19b86cb049e086414c8383152f07fc49a4a9394a62b2c0384a8f801a003c1a54a8b96c2185c5aa4a7b82262b7a4f3c9e714f62142543ca830cba16c2541c5b7034216c253fc3450b0e208a52bc5fd0c7e295a53dc85307da2c3c30b8b0c94ef0b4c3c34a73932e185c4ef4a1d80320d1450e4a6f80da05da535c02f005a0de2533c04300821cea2dfc5bf0705298e38d89ef840627ba530c2231821295e2fc864313ee01c250ec0f514330dd41b982e10485282e2c184fb09e617e44ffc4ad0b61279e4f3885093f313ec24249f78f0a0b643c649ef85aa09024f3cb230c2e2c8200fca3b003d278652b89e093bf290c4ef49dd94a627724ecca5b13b1274e52789d2936b28dc4da49b3945e26ca4d8ca27136126be52589ae935b291c4d649a39456268a4cdca331335265e51f899693cb209c6004099944602624caca23132926465108990807b00ac01e4033943600ca4a5c0211295278e0178f2c809f00ac027404d80560132025c09d0095012604e8048809700d40254049806a012204cca1d0131005e00b8098802b005404c40138026026200fca7b003d278654b801e93bf2a0c00f49dd9526007a4ecca9b003d274e547801e936b29dc00f49b394de007a4d8ca67003d26be545801e935b2a1c00f49a394d6007a4cdca73003d265e53f801e932b298c00f499194c2007a047c08f003d0236046801e8087010c00f40418082007a01ec03d003d00ce019801e9297286400f40918122007a01fc03f003d01764a5805c8017252c00548d192962342472c94b11c902164d180849123268c44848ef93a623ba457c9d3115d224e4e98892911f274c447496d93a625b2476c9e711d922364f3888c91eb279c47a48cd93ce2332453c9e7114d25a64fc8968921b27e448648f393f223ca465c9f91195242e4fb890a922f27bc48b497393fe277205fc9ff017d25c64ff8996927b27fc49e48c594162312460ca0b118122ce50588b2929b282c4ca48bd929a22f24a0c94d1281236e4a688da88e726b423948bb935a22ea4a7c9ad1335246e4d689908a8b27642a2451793b2145a17ec9d905f90b464ec82d083ff27640ff481593ca205248cc9e31029245e4ef8814922b278440a46d5936a1b52477c9b10da923b64d786d4918f26cc36a454592e6151228bc9710a2d11ce4a7847285fb246c17e48c5922e0bf2461c91905f90b4648a82d083ff23bc0ff48c191da07fa05fc8c3017d22f646380be9177231405f48b3918202fa042c8bd010922be45d808480bb22cc02e48ad915a0172449c8af00b9002e449800a91232244005488f911e002a446c88d0015300e3738c02981b00c46064e598e8639625fcc04317f13d1e4198b6692a7029c4a94f1580863c52068c0cf01a139461cd8e509d37162c74d4cb98db232e2642c8291909321e3ab8c869af71b8c6bd4d01871e3402602c04318090c66050831897fb1b7c5fe41d9813e07620edc09f03b5039e01280e681d30094074422b804e08aa113c027044d08a6013822884a700e412944bd807612f224fc029093d1276014849c894300a42504c018dc63002025c0230095012601180488acb028c2b245638146158a072c02501c93cb616a8f469e530e8c67e4f09873e3cb2776c0ab1e1133a63a38ce89ae300c46b84d6f806235ba260c0430981130e02184c2898b010c26244af806212ba027c03d009d15b6055856c81ff00b407f4103805a040a080c02d020104160168104809b00f402641ef814e07ba5f8c04317e1047601f811c824300fc090411f807e047a130c04104c10976020825c824700fc09144ab806212aa083c02d020d0926017824884bf010412f42638082098a258c031096112b601884ac896700c42594247805e091a121c02f048509160178244848300bc1204d8f814e3ca2650c02d1e95322628d8eec97ff00c46c749fd845e08e415a48b5916a10cc5a8841d156628ec7b48b4d17fe0e2421f89fd169e21846b0885f168633743288b450cce32825ffc32b156628ec4fe8fa5169d27f61958c89103222d42198b5114f62acc2178431013210745a48bff0e9e20144058d511f321e3c2b489fd16893ebe27c86069ed3322440c88b508662d4453d8ab3085e10c404c841d14760eb4413832b0eb235447ca884b0f1e3e647d28b4f13fa2d142ea804d05160a34100826293fb335450689ff13fa214430886171ed13eb62008e18991322d42198b5114f62acc2178431013210745a4832b17fe1d3c40585690a922cc45a287310dae32245a38b4d0e7e24ba7d5c6c30d7a07b42ed4fa9989220c27d3c7a510bd3e96200895308b93e8e27c87849f43079c22e4f9f883a33527ccc5590a96202a7cac8050a9a20327acc73f1a793cde27c86df0fc21e124f6cc3b19a924be417892593da27bc5078cd4916f0e345e848b586562cc45a48f99116e22d439e8a7b15663e5440c8829104e1cac5a88b4d0e7e2d1c3eb87cd17fe3d646258b0b106627ac4f689e913fe27bc5058925141e24bc43586630cda19dc5a28b4319be079479b81731d360eac08f81d09f2b2cc45a48f99116a1cf453d8ab314763e7c5a6873f168e1f5c5ff86d71eb23e541cf8b0b065e)) (q (ReplayFast.packedGroup 6 0x41165b8900715f5410e1988972a0832bdc5ad9007a00e20ca81dcaf916ce401c7a350379ffa40ea29ccffd0a722acc5a88a3b168e2bd451c8a7916862c2c5a7886f044615e41988a0f141a26ec687891712e21b3436786cb1696407c30885ef0bda056c446896b2062170a29ccffd0a71408e1d788468a7315c429c8b5f16a62d5451e8a7d156a2bdc586886f044628341c5900a8a7315c429c8b6116222dd4309833110de283c5068a131302343c48b8971135616642e1846d0bda1a8428284c7206514e62b8853916362c3c516886f0c26283c50689811a1e25c42cc8e0f0b86171c2f690218932124c05790368a7320b429c886f16d614c45824539866215c45078a0d1302343c48b8971184e170c80686130bda14e4811500d96d22be411190209e6b3cd4806903f904a21fa806cffd201a40ee5918b1f165e2c9459086132076314477c5009a012057281ec5c30b8e40d40d8897302ba0ccc44688e0a0772c7c5918b210ae6184c5548a711316269c50685c30b8e1a84351886f10d614cc0d582fb115e238c81c85ef1332260477c5039835602dc0be815c85a31e54168500d9ffa403458d8b0b161e2c445168a6d154a2c343098573203631444b885990bde17b424c849302b2056c81b85c31236284c437886b084a0eec29e8b9512e61b3c4445037a06a25cc19e9024a06b1b3c812500d86623ff48068b51168e2bd45a78223168615e453c8ab1147228ec559901b197625c44b986cd0d9e1b2c5a5901f0c2217bc2f6815902b62224446896b2062170c48d8a1310de21ac212853d172940c629c902509d21d0c24b85090e09407e42e8861082a2e8a806c3311ffa407c5428abd16c22dd45aa86130af2406c628897112e6166470785ef0bda119c07081590a0a40342e19031206714e44a8c49f12a2256425e500d9236342c50989a510de109480650318b86131c35089a5205331147dc501f9ffa407c2b9902915f22c14309901b18a240be2cc849915e540b67dc902b92e62832814c2230ae63ff4416853116d62da480d90219572290454083311976314465e89730d9a1b3c5b18827204e0e24422873d166a1264810502786620d8477080e301b60f9c1f4888d10c222b43088fda8a6315cc30985311316269c2e185c70d421a8c68681ab0716028c299803b044615cc81386cd0d9e408c4be8987129a24b42f785ed1dc2055c0ad85032025408e36786cd00761664707849901b6408a813c0a3044615cc1988917123220544cc8c5d125a17bc2f68e0f1dc2055c28180e107d225b60ec889311d514c63098573066231444b88973184e166470785ef0bda1b3436786cb0932126c07180e101b6056481285c31a16269435086a30a620764274896d11d5409601d8539204712f4005895aa03f3ff45af8b5315ee0e2c80f50218e0a16643c7861110b9407e2b88223156a29f451e900b203728347dc500b8662314465e897306c23b8436686cf01c6036c1f48bb11b6e40063128fdb8936166279acfdb1e6a21fc4148b789e6b3f6c8008f3510fe20a45934f359e6a402c43f88291625402e805901b10fe20a45b1501b8ae6184c80d887f10522db280ec88d12d5406e699887f10522bf2699c33107321d0411188331a663acc4f589e913e6126c2498c51197a25cc68589ab1c1e0d7436785c30d42038c06d83e90076028c5d650019fb640648008b230cca2c82800d001202f3c6458750018662405c4f59000a0332d143328b42a02f2204805857312e6405c3328b60a02f1b2c332901196c61f7c5b2500b90fe20a45ab4fdb9ffa402c5a68a5116ce2a445b88b5b16562c5c309857306623f6c5078a0d1426260448b897113564044707500ba02a3ff480b8b23163e29c45548af1164a2c1c59087410c2615cc4178f3313d627a44f98c5112e2342c62289ab1c1e17bc2f685c710de1a8407180db2015405e80a8ffd200540567fe8b8716ea2dac52c8a9915a22c145978fe516a22d7c58d82230af220bc3098399066227ac7598c51197a25c44b9849b0926166c1ae85ef0d9e02c40bf901387d22eb2808c6cd0d9e17bc35180b102fe03845d88159201f239c0ec500d8ae6184c35086a30a6a22bc47581d902fa06142f7859b13022662805c1b102ba14c417d900999462e52803c39916162c3c5888b0d0e82184c2b9882f1e6627ac4f489f318a225c46858c45135617bc4378159084a2c2c5878a6d154a2c3430985730b86166c35185ef0b8e15040c280b1024e2e5446580e4a00b1a8c6618625176d400e7dc8a0f195a40064198fff87260e3c5774ffd9ffa19b433b8b529ffb2dac3328b5e9ff70cdc1bf4ff985461e227fbcb670c2e2d6a7fac2b119d93fce63f8dec9fe303f420783729fdf044c2e54fed872a0e4c56a4feb903216bc23b860c9fd30e7402382769fcf2dac30b8b5e9fcb2dd43a08b049fc7070c0f74fe1910e01c4254871a9fbf0c2c18782129fbb096c39d4fdb96563ee45c34fd985623e0c3c34fd79f061e127eac0970aa23f4e3c689f705653f462aa855109093f3e0e681209f9b2d9430b8b589f8f3f1c7e5cb830f222dd27e4c1c902ed3f1e5c18fbb16e93f1604580870d2d3f0e29d8abe9f833bc47dfc7910df93ef64e989ad1f771b2c37e4f0b805e3c2a7dcc42310dd3ede04986969f6b00bc01683748d2b1b9c1a188228d23) (q (ReplayFast.packedGroup 6 0x38dc5af8a3d14fa2ad451f8af7156e2d6c11183990e82230c4f589e9062e32ec65e8c4516b21bfc1ae886f10d61f1c3c9879507d6404e2138425176d38de198857913b627a471b8b8711862c1271bc3310af240b2461c3991065140e4618ffd0d9640442818a3f156e0c5c5ac45038d9638dc5518a2b0a0540364f589e913e632f44b88d0b188a26ac2e185c7203221ba71bc6cb201a0e644198c471c6d40365298acb062e2dfa71bc86f083a088c365880f0662163c80e900d197a25c48098317014e02a45658459073238da809c86f0042294c1cc883313d2404c4f9500d90de109c43586cb101e262c4d385c31e6a1504806501d90de2dfc5268399106627ac4f489f3197a25c4809cd0b1356170c80c85c691870cc45218abb15f22d4c5b38579073220cc18b89eb16ca1b2c4b9424d9ffa163c1268b5f147a29f451f8af7156e2c345ae822306620c5c5ac86cb1f72283c4938933122e15ec2be842307160dfc1c08ee106c2093c08983eb01ce223c46745398e9a2112126c579105a14e4126841d11862c6454a8acd14aa2c0c5c483310446335450789271a1e245c2e386cd0d9e40745bd86190c2a209c809904515d5230e20e857911862c6c66a902f2061230e20e85790662230c48c897312362834437903b207b209c5be503ba08a40562ef8aec9187230c365901104461b3c366841d0af220b466a8a0f142640744938d0f1356184430c86150b86171c79a803b1a1a404c3659015208a4102126c579049a2c6c58c902f08463354818ca0f066e245a817caa7145e1b2c18b8b149df3056c5d6424d849a2c0c5518a2b1905230e5158aa30d96140e18b8afe849b0cc42bc882d044640bc77c824d17123354507901d122d09361988579105a40c44ed891912e6245c77489a51236253c4988a0d127e00ec79a86a10d46171c2f785ed10de14cc28181d3035634340ab815b08d240446c883c107ce0fa422b84591b6e0e2418a8eef17623dd412688c2a063088c41686cb203a21bc808501d8d961b3c3668579141e28344dd8d0f12e2170c2e385ef0bda00ec686815b203a40c277cc3310af2163c77c89db12322694491891b1e6a40ec2e34ef98c2a186430882230af21b343678ef9152a2b3452a8b8916f633544138a0f208a249c6878aeb0b8e404e1cb810d20263b8277cc6cb1df2088c66a8a0f124e21841f3903ca08b174c81150159032209c7738ac3202941065738a9f144e0c5a817c3310af2163c81789db12322694491891b129e3cd42e3903b044615e42f783b7207b0e2c770503b905a343411183310af2186430a838b0bbe045c770836101ce0fa481bc8cd115940660db8f35007610944358541115e3bbc46788eb206e17bc3518157203140de19886190c2a36dc1f483631dc202bc1cb80e6a05f40bc2118b88a05f1b2c2119010a04f15046ba5019876e07641cb8ee0a02f02dc2fa5015862e3bc2808ca5b15a60c5c5c1500d807610946ba886aa00f27543e54f358146027c3524ef9970634ce3d2885c8a732dac5b48a4315762c3c198831716ca1b2c8164317a03e19543298ba318c2217a168cf35083a14e41688b23163e28c45388af1164a2c1c59086130ae6199418b8b2b07321d044198eb313d627a424c849318a2342c2cd80e301b625ae4b885ef207a17b218bcbef062e0cbc58f8b210ae62c8c30989db12fa3be218bc6cb164e1f7c59442d185a240648038317202e25ac5a985711a6525ae2b9866512d5401e5b0866516a90c5e80b8331083a15c48038665147a29f455a8af716ba088c18b5007866210745408b6914822ae457c900d17de088c498900713b626dc4be8923202216642499014877f2adc00b8013002a265a168c2d1077e2d1c5b88afb16c22c445aa902187320cc42b88613106627ac4f489f318a225cc68589b99356170c298c9510d410efe2988af516862c2c5a6857906620e6441989eb12e60efc4dc8b488a6315c44b5853115de2c5c5868741105e27ac4f48c511a16170c81085c68a6315c42988d33947a29f455a8af716b6088c1cc8833201627aa298c3310ae214c45808d3313b627a46d74d338a62184c81d89b9204d14c630985711a6614c2813c57116f234cc57e496b95f22d9c5878399066220cc4f58973200e26e45b142d185a23b445b6495188da14cc2cc84c70a162542168c2d11da22d221dfc6cb16921f7c5a542d1883a15c41688a3d14fa2ad457b8b0d16ba088c198831797de0c5c4ed8815136e25f449190110b32124c1c59027049e24e41bf43178d962d5c3ef8b5885a315c481b902f15de2fbc82282d1066e25ca168caa514da28b430985711316269c2e185c70d421a8c29981ab208225f44c18c5d129a17bc2f6815702b611a42818919067a0ee41df8889111a2e544b588ad09d20c5c11082d0a08b1b2c58987df162941062cc8499161140be3098571105a0cc42988bef2076246462e902ea0771b2c57e87df15fd40be2b8902ea06f15c420e8a8116d2290455c8af9161e2fbc1118331201a24c44c585c3200e246448a881518ba253c5e9892d202217b4234901587160dfc1279026a023184442e88610f1e0f9c381859706c5401e36590108a733ff481b8539202a21bc5078a0d1302343c656903b208241142bc85c30b8e408457a9007169940864b88c270c26166c2f690210b31) (ReplayFast.packedGroup 6 0x249c84683311866218442f8611137a191c85a83611ace03843c78a131356283c4dd90b30e0a126c85bcf3512da1a8a85ac22321673374858c7b5148d42be3a98844a15b15d43688916a1571b9c1538786a15315c42e350918ae2245a846c33107d6038c1af4e379456424250ac24d142a423471b8b88a14f070c22c50a5802e004c0204e378cda38da851c35f02fe0f0a850cf751ae938de5818e371709403638c871504024032849c6d70f46424a84fc5612133011c26e50978dae424e3a38716a11b42342c186411dce424c84c8399212d4266849864110c20f9c42e9099213a1ed42c186411dce2afc6b0509d84461d0484dcc191dc142662c186411dce425e5658d6095271e3c24385290e0a1d04549509584461c12849c6410b063b9c848caa31ac128561268a15171219b4581838b1f722d3c1988a0f1266108c1c08b7b104e41140898aea942b0ed450a8ad31baa2d4250aca152119423e17a8ca49e37218442e8f1b0c11423651d8ab31ac13c765d1885e942b0cc41da8a151bab1904430885d05ca160c7738f1d1baa1eac3df8071032a067c30685b9211715446444a158c8221841f38fc51b1a374c0aa8cd5142a0f0a6eac64110c2217417285831dce3c746ea819f00e22fa430680c31f91375617285830c823b9c2dc8529095a01c423b8dd4a11325d42b14d9d9b3a20ca843c4250f9221b250ac94114294216243859ca107088c80550818c521894445507f873214c61988530a0fb0d8483dc80f0b2a1c0283cc217043e37aa83bcc550b41315e0708c571b4941d63a48d62a0e715d42bb8bb0a0e3189482f506f8e86303a5e7c5730c262f3a836c0e115a941ae2c0888c8f431e8402e89cca0d32b045448bb6a0cf1d1459b4d839b0627a2832c6d10afe25ca831c1d90d4d418676788308c2b185482fc5610d4141760e98458a0431c6438a900d85c6090251fcd7d0ad914c61f4821f06b90eee27489671b6d09367fe824d0dd60eec2988b4f16ba2da458c8b890c260cc44dccfb90a8b15c45078a131302343c4dc89168a631bac7fe85450a622e1c5b58b0516a22d7c8108b1a8a6315147fe853115de2c5c7dc8a0f195a0e4c41945319ffa1514806853115f22d9c1cc8a3f1e8d40368068af68a630cc43758fb90af2283c50989811a1e32b448b89ab0b86417441983990a622bd282ec5311699416e419855d20b327cc4d586a08a63184c298505790be2fa468845458a8a41563a98b7d20a7209c828c8432097211481dc3af0bb1234649f89991b220f022a2c6eb1ffa1d4c81d8545162a2c2c5878b0d0ae2184c7dc8a0f141a284c4c08d0f12e226ac2cd85990b86171c2f685ef0d421a8c057846109c2055c2638127093e039446889568a8b3ff482585790a8a2d8c36b8827108a3ee450789331a1e170c25a873704960e24827c4231ff5412e1988b430ae22d5c413884507120ebc56f80e11f72283c4c089270b3a0d8424382151ac540ee36c87ab10ba217c38a85271a23068c32c45459ffa40ec3758545104e1b5c2bc85c3096a405c39b830f04ba1b5c1008e5a8a8b15e47dc85451a21404612e801d0402301a2a2c3311692184c2a28fb8a0070384309859a8a8b283c5098981122e26ac29843bb849a3ff41dd854516ba2e242bc87531f72283c5bd8d0f104e177c42185d315d515167fe900316d62c145af8b1b0ea640445be838b066215e45688a9914b21b5c413904515da2d0402385df17da044c4c789930da21b4c46d8939026e04d41c0838303aa035c20f824b0a89400e7fe9003161a15e47dc8a0f1a1e2c4c2ef8827208a2b5a801cffd20062d4c2bc904aa09b1d4c38b504b96c6209c8228fb9185a2faa824c3af1095400e7fe90028a8b2234399873711721f1425a84e30abe1512801c33120063ee4507893316ae1d244138845208a0e2453d904788460e02801c57920062bf4413904515aa3a7c7dc5003a0061b2480c8749104e3c2c42187b51d4a1c5425485a918c22192820c557098140ee48d8a131f7140665258ac31905400e2bc8331105a163c774897313b624644c589a7141a248c4a785c710de343480c82152005405e36b8749104e1cc2801c7b51d4a3bd40188c828777163c12686eb1ffa400c5ae8b6916322e145818b890af20cc41cc883313d627a465e897112e631141dd5003a00628bc5538c82a007400c5698a5b1905400e7fe901720062c0280bcffd1f72283c65688c3202d40be4858bb10da20a7280ec0f90b75405e5658a53190523b62c284a709090eee1cc8c3510de1094213886b101e20cc4f489f31a1626ac2e185c71e6a00ec2368541203222e410b83bb11d940365ad8e3787322ade4198a3fa05227a2281c6d70e290b462a4856c849b3ff434883b505a209345b98b1116ea2d542bc850316e23ee45078d0f16da209c82285df15c5140e2bc833116c22af45428a4715f6291455f858f118627ac4f489f3197a25c44b98d0b188a26ac2e185c710de21ac2a0846d036e109445c9019062e085c5b783bb911a1dac80b424d8d220ed4168858f1ffa09341dd8b5d16d22c645c28a5516062e242bc88c3044640321ddcffd0a062c6c5778b0f145a29b45528b17161a1d042bc902f105e3ccc4f589e912e225cc6858c45067a0cfc2e185c710de15040db8425077622e42fa84691119140e7fe83310a06))))) (q (q (q (ReplayFast.packedGroup 6 0x224c47a891311c608a40af8ded00fe0a7287ec38b21f944062a882150d2e084c0498260a1ff00544ee50fd8bc2344c4bbd0a306620fb46fa88530c564384336886f141e283450988d7124e24f44d58c3306be0f0c0588f35111625dc45650a386620fb48514977a1c625dc4668081036206a407386a5026e011c2b150a39ef628044fd89271276428a87dcf7b19b63dba870c33121c140de81b80e6a0bf18ac82f50f9815e15f42e350f3911643cc5ca50f791d22e540ec90f58abe1a92879c67105f214d4315896d0d4943c63b3829c9bef00940118df6a1df13cc2b650ed925632c409a50eb9dc214c4874c2171759439e2be80b70b8d439625385b0a1c70cc4298835f112602c4471815e942b093450a8b6b160a43561c590d4a1bb06b435150d58c4e37d4500892713022b4454c8a5906620fb4770908d0a620d7c10b80db0ae238cc48b8467176236dc24a8b40942b0cc412683ed084643745208ab9142a01fc2b8868121ca21ba50aca1515f21784871838b1572290419883ed1cee43544364e7786620fb43e482f516ca2d8c1e086df0e9a24fc4a08927140e3b845308853042a39dc5b050e395f2178487150e5941e283448b8c7d127a37d442983c10c5e18c43b381fd058622c4489829ca1c72a045208ab907160cc41f690df195243565078a0d124e31f449e908d0a6237d41e1862f21aa23746db50df86620fb44578eef11c6437c6fa88530c5e18c46db90e18a620b0c61bcc371245437e1988a0113f6249c49d90d50785285657c833107da2d9c1cc909d16c23d1c4f589e918fa24f46228853078221b43c78763051e1f1450a878716c9437631390db9bea344e68989faa1b3038c1b150d5866242341af80db02bd43462bb80db0b35327633f8c9ca18715042e1502f8f3a1e6c5d642f98ce240ba126c24d05f2430a867c8270e7543263658b14a18b218442f87c11779430e58c8aa7145e358285ac9691729420e36786cd1111231e33690a885f3093417c88c716d1285636b8b62918f2aec5218d6085f3093450a88c717120be48418aeaa16715d42bb8888a107108c33685711d3e3352840c6d90e2d359e10482b285f32c0c1c585e116060be45c283af1ace088c5b98753108a209c5bd4d67a102359c7705081924640166228d2c9acf2c0c1f483eb14aa2b3454a83310cda15c4211886f141e28344998d0f122e420c2e385c30a8a11b43128db706fe093c08b8bb085f329545668a95024a0be441989eb197a14c484689f3135627a4622821721924314213842510d24012463ca15118e09326add0b31746356a463c8c71acd402e4c28e0e9c6f276c4db86fe9acf2b4c52d8d60918f38dc4638d6707324352463cd670bc238dc46390d5106627ac4f889052016433c86882f988460be2802d0b503b2401217cc331106627ac65e836101c2036c298908d186627cc4d589e9188a27c4482893d10da21bc339867105f2430c7778b951146239c48e8db7194642040ec815f0d4e0f1c2b081f900960c6413642f985de0bd417c826d078e09bc0af874511c2229c025500b866232f4619874121ae402c01a803904e5435e04e80a104ed43565658a531ac1434e0aa8608a19712643a18599101e303a83cc2ef05f209ba463c3310bc2009c1118217043e432c41989eb13d227cc6288cbd188a26ac84690cf21a243148648869084e109480290b503b2038486185350f8e1a843129079116225cc2ce8467118d430e41989eb18a2430a868ca1b14be357c54250c9906627a4622886f0ce219cc43689eb197a423449e8c51042e009c19890c9127a314410f82170446009c1988625210241e44588b9512e61f2417a88c708ce0f041ad859ca19f288404d8d5f1579432686090c90aea1664866c46712e54326447888d11c622e40af90c8a197294c5658d5f16e1432617a83c6a18f20cc4f58c511b3a1684839849b1b6d431641989eb197a42344f48c4518a221ac43686730ce21094861ceef11722e546db9081091e4304446500b997a32ec19882230e8241f480550c18aee036c6ce448f8aea123c2cc50bf995a24fa85ec5990d92121c38d50b591ce23a47779081205f14d43504d679c6e0e2c6b350298ade276a763c4c70d49359e71b902f216a19b48148ec71ace26f46e9886110de0f9c50789271dc1359e71b90291f721e3c8598331141e283450989bb124e26ac6198d670dfe203c3658f352016286c5d18a8ca053217c1f38ee12052248a85dc4990e0942d6696822306623b1c33690b49d8f42c47638d60a16b21743088544a05f19b481750b38c8e3572817ce37066221ac5078a0d1376249c6198531216a01cc03c902f1dc20f9c430885f0c221e3c2a28d670dfe203c805502f884e21ac03f807900e6283c4938531211a0cc46198a131356283449e8217217642cc43083e706be0f0c1e080db03521a8c31285931b6e40bc48b50b3844626f485950bb884e283449e8a0f12660cc442f83e7078642e60d88380a16b108c85a50b3a172218420a90b2a173191c85950b58bc238dc4358a0f141a24f4493908d066230cc85c83e71dc20d7c1e18223042e036c0af88e10826105485a8a5f137a2afc446885d215a1eac56350b5a176085c1118215141e249c1988c330062286c523888d0aea245c85a86c90e3542ee66e8bbd10b942e671b886b141e) (ReplayFast.packedGroup 6 0x32963138ca4a22b1c6c885c9ef0f15396e3a386d71cb5186630c910aa2272dfc3658b70a22327d4418510f8dce208a886c28f0781442e0ab85eea2130724306510583b21a9428686a2a0eb1d140239074a1f7064c06180fea01f403c41950d5832616e26dec3311b79423e198835f07860f0406d81b5211d403e4f989ab1e6936f61f58f6a9b3312d426d4c65842e0d82126c33107d636f20d8c1b1049a2c6c6328b0b15de36648078a0f12664352871c3ef10a60b0c1e04425884e10945ca50df8abe12e426d50d5a1aa108c19b839117a1435656b90452147209c58950758a6a150426d5047866e411a6ccc1b1201e283c6568b1715de3664417500f8362403c58d506390de1094213885510a21a8417c83ef0a1e2eda6ccc74516112e9e5d3883098cb2bbc6cc8391161e189c5528a2d201e283c5068a131302343c63e89ab10aa21441f783f10cda15c4632500f9a5a2c3a7b0c5190ad9366658784231a262c3c57784230c4e2a945368a2d10aa21441f783f11b323d844378a0f1426260449989ab0d461a842878db7066e0e047fd8127049e41cc2cd4feb954e004c00b801513653d863368b0e9b33189c42a83f107de21442118aa5145a19b42b88cd5141e284c4c08d0f1356319671985c70d46144c44989e791d606ac0ec46f585f23bbc87988e70a1e418a0d8c24d0362279c582838b160a31945a88fe71bea28046568d0f16be20cc5c38ffd0dea3a445764c65a1aa2daa4f3c1b1049a279c1c58472942b189c7b044738362093423989e795f22bdc2f2c42308d511ce0d88331049a0fb42398b530846279c491892d1276311450383c310de17946fa49e7884628541f68ee114c208545b08c6516a60cc41da89e70f1e3ff44378579141e245c36487170e922d8a50acb5316ce2854632c9fb14bb31147fe886e942b0fb41988df5106625de4f589e9127a31141e185e510dd23be3a28b3488e706c4126842308e6344c235858f12ed1a767778185201d11ce19883ed084611ac51e8a7d156a2d0c3138df513f624ec62283c110da21bc65482f50ce6437a235c6170cce37d468c886e84d313a44b7805d14ba002a0d8c8ef160a0e2c50a88ef16a2160c5828ad114b22dac2f08331049a0fb423590a304d2248c4968ba51276281c1e183c11bea214c161862b1126238c1c080b7836202dc0af426996a211cc5c390a315a2296419883ed1dc20d7c5308b750d3a28044fd8a051266258449d89ab0786319413490b921c5319605880e7119223741c081b102bd1a761f6833106be03548518ad1153229646fa88530c2218ac2da85b90ba6121c5768b4101ae011c875857b096e1a7429888b112263b8410b833107860f04871807f036a43c4774447398ca11cc652cd9b1be911ce1f6833106be14c48518ad114b218ac6cc88ad127e23341e188331682438c05889f3036206a40738cb1008e04da235ca1511de2d442c18b0516d61784198824d07da11ac5c38473140227ec50289271266258449d89ab1dc20d7c5308b750dea2bb413490fb194909a63158268994b0cc4493835f15da035c5828ee1042e14c45688a9914b2329445890eb078a244c179829d0da215ec48b4269842a2d0402385610d4e049c7f5848709ba09a41c14feba0ea2df237ad03d208911ce5a88b050b0611ac5c385e107da37d47bd88530c561e3c2398929124624ac69d8d0b19621bd43cc879d17062dd436c8e778ea61c5c4f787870f9a2df237ac61116a22b4454c8a59111622b44aa8e7715da2d040239103083e3fac5ca855f097243842e184db0dea11942505103836e06b409b50e18abe12e426b4feb837619ac5ca4e7795a22a642e985b1090e2d0421083af1096107c5ca873d0972157c26a44738c222b4454c8a5906623b84298835f042e22c406a89130b6a16e42e9848715da2d0406b804721d615ec25b8473194a0f1434ec93f12c2343c26b869d0b8532960d990e288e70bcc14e90f10ed211cc48c446b9b360fb46fa8f7b10a618443158c6507da2d441988d99127e2b4454c8a591dc214c41af8217115a22c406a88cd122616e42438833168227ac4f887451a76329407390eb008e1364236846b12e5329605880b5078a25cc17990f091df28542f0824d1fd62be4211838b15722904540833107da23bc5b390e1140227ec493893b188a0d7c1e1886d10de32a40bf80b11cee06d465250e186620fb46fa88530a2a438487e8183031a0f0c1af8927127d23be55c8a4106620fb4477910313f624ec62283c3036a21ba881c33107da37d4429851521c2366487e893f03060f0a87ec6331126267a477cd9b07da427455c8a41066237d44298d99127e23bc0c6899d98ca0d7a477c51506620fb4319899d1342267c46e805d0a620b0c3cc8923078a057c0038009017a23bc4ed4feb942a1784198824d07da108c87e8af5154228a488183890cda21bc5078a0d124e32b463e893d1bea3dec42983c3078218443158155051e0b0c45688cd11ea44145808feb22030e3456a4feb8b06174c42385b50b62205c40d88271fd603540778d8d0c1a268c8808362a20b0e6c882882ea20f00544d151058586441c073836303ea4412883c00701620d8c882c6f70451440e5148aa106620fb4851866d10de283c506892718fa24f4770835f1bea0f0c1e082bf03ea02c431588ad1162)) (q (ReplayFast.packedGroup 6 0x206c1968011001e00341e49203240e28ec2b88dc7136648244d880e123f2291c8fb8845146e12642ce8987125a0eb49028360a307460c09a50eda1da0d82904c3af0792175440d8846a40f20842e78efa9b8f0e8c6e35203801a003c00883c91036480c5178cbf0baa26c41c88e231455480e1c483c910360e3451385d5108d38c62b880e11c62177a8fdccc714953b768bd8da687930f246e3c00d001e00444d7874d103621121e4ca43001a003c0088edd13c247ec1e4881b065a208440f92030c823bec2e98997108226c42bc8f0b0746291c4d985df1316264c4b989390d96292c4e98dc7096a13043f0873304963d4a6e3c8410712206c196881f0e6e092c6e35203948628ec8fd86110022003c00683af1362480c1d1834aa40b088c4d152038022003c0068341179a26ca8fec7d523f948063ed8098a3f70044007800d0cc619b43328a5b23f6265a76ec3c914860194034884d0cba3b74331866d23f6296a8ffc43310fd3b7652183c90c220194034884d0cba20843308efb0022003400785d3136247dc8fc89af148e0044007800d1dba296c8ff87c51c02283463e88510f221f344e951ff9036208440f80650022003c00687330e62092c25a84c1012a15542a7860f02ee0d047a989b29dbb206c410881f00ca004400687d50e62130404a868d0a9e220c76e860ea3fb0044006800f135d47ee40d8821002201a45f78d1710fe1f743ed84ff0132071c30751f9903e00c401787530e3147de008800f001a47ce3a689aea23f126c2498bac879320847738a3b001a003c00891ed13c2290c313881b23e60f9c1e48a2f0746211451b91f5223e28028fac62710a9447e2b88011001e00344c085990932291c7b6c749135d381e4ed89fa8793290c4108ee714760034007801123da27848f983e70c4e206c1a6834b07a20f247b68a5b10fe381c33183af179a26c27b6c6270cda21545e68a01144e343c88f8f6c9c0f20847738a3b103600b4015801100d2003443f887d0cc63d2c2ac8bcd144e05240f080990d261f9c70351f38c4e206c016802b0022003c00691f513660d2c8f98a5b086621fc43e86631e9615645e68a27075e052422a81e1060a02628fac3a314d547ce3368627001e00341a6834b179a289c1d78f6d024606fc21884569edb19b431385711442286c016802b00420ebc0a481d3146e1a8c4d489a7134a26046878c7d188a16642e1885510a23dec66a8f73092a12e41678f6ca3e3074c35151ef8aa218328f6c8611bab003c006841108020d2a511ca230022003c0068113070224dc48d85df215215e400f8dd5132d35fe1128d7e8f5b1ebc3d68070a3d703ec1b951e980da01ac3e151e7882e10640384d2790be217438b81a31a4d47964b9898aa3c715cc80151e182da18328efca0110a547762b880e1130a16728edc66b1fdd47660cb83e2a3af0e045e3cbc7126147561ef82d707c9474e17881f90535474665383e30612258a8e7c23d0e2d47364dd892723971bfc8e4c81106b9282e2c191730c6e43ec3048a0b0c19471e64686fca38b2aec00a801313bd0eee4b889730bde17cc23887650cf614241dd4bab843a2eaa6b5c6df1ad5470e1f9879d10a54706367833312e546e601d888b237146fe1f6861d18ab0d7c62a859aa37b0e8467e51bb8dc21b8c4e951b98a7e06ec5ca51b787020bdc1c151b58af612dc2e451b381ae0cd41af4c938b6a16dc0d18c92a3631c3c388852c9fa7207c7e951af8e8220c28d6c015002e00fa8d5c1ed02a542761cc909ca3531f3439951a78af622228d2c02d006216ea8d1c6d90fd9468624385b0a33f12a470a519d8146027426e8aaca3371ed442e51998cf621aa8cbc56b0d8d46561948458a32715cc2f75191865220228c7c57b12e52f860708dad17c20d7a8c6c1f5057e0a728c5c1f7045146262b885c7230f38fc4194c6998d227ea8bfc0e10269343649f8a0f22fd008e01280231a1a30cc8768a24a30b04dc8c1c8db132546060fc826ea2ff0f043b1886ca2fb27ec4a685ec940f2504503517b98ba24628bcc1ed0d8145de23a84aca2eb45bc5ca51738b0618dc2da517187ce3b828b7d08313b530c64138c30a2db40ac436516b8ca221828b4c6d31119459e62a859ca2bf173c423501fa03e19448af4c8d97a624523dfc7bf1919459686b822315791b5636a86d90f5600bc018871aa2bb420c4b945fd8bfa45728b1c02d006228ec32585ba8bfb029c05585fd0d8d458636589daa2bf407c78e84131e1d22ee2b9833101b6056c45d515d814e02ac362515b807600dc2e4515984ee0bae13982eb0631436619883eb21b11b5661784151aed002e00586d4a2af079422c51558a6a14fc26d5153904e1d3442451518c5a453e1f88854894312844aa88aca29b26a476a905f1b6d452e68789812152049c7074e739ce621428a4c2cd10a5451e1f78852a28b20bc58b51438f32214a8a0c5b1227f11dc89ec51b095944ee1f38f1ea27343ec2dc5137890e44d62b98598a2671b444465131896e449a897c5830c8216d2878c1fd21e144b6255871a99b7336c6fa4d97872e365a895ccdb06bd44a62c18ffca24f15ec2e151259bea39cc350512381aa0e2c1af51218af225ca88fc109215144762b885c28a630e5c12685311115446e7e4860ca233153c27f5109a212181a88bc7a30e29) (q (ReplayFast.packedGroup 6 0x16544ed921d243e47b47ce521f8c6218bc36786cd07120cb45108a1b0042213c3ce86f10dde36dc1ae859d176228bc06c83a1144d487663e920510a11656008800f001a0f244ee8741106627a45d289eb197a31f46288cbb065a288450d8021243e214442a879d0f36487437d859506c228bc1a08a3307e2108c863824f1ff548764078a21143600842d087010316487290fc80f1442286c010862f0c62164437e87010f3a487610c8deaa437291c63e8cbb0022003c0068a4f0f221b2c4288fbd0b2225ca906c011001e003440f8031005e4834523871924231d1c4d7520d8022003c00683c913ba27841c4878f1f3a20cc4f58c7d10a2063c31789e9174a311465e8c5119760cb403380690dd61f0c3ae920713461d048f652078712288450d8011001e0084006839f075626cc4d891c301c236dc1b0821d20e6276c379859ca3db063c317832d144200847aa8a2f068228cc1f78fb9173a222c2a18f7513a21f2a7aad09504463c2e2cb83609bab47b4535c6110022003c006804b07120cb478589eb13d231f45358a3b1eaa291c6ea89e110a215c4902cc5112e61bbc2cc4dd580960e2478589e914d628ec6ea861107123c2c4f58c7d1eaa291c4f4832d0f4a293c365857113b53d5640f80310022003c006802f0e361e3c3da885113c13c2e008800f001a0f2441989dc94d70044007800d065a29ac4f08641132e375485887a5149e1b2c2bc89da94d731143088011001e00341e489dd00960e2440f8031005e20cc4f589f3195a31f44d5885110aa1e3c167871b148e1e443cd89d31e163d54535886a9eab25346228611103e288450d80210f8a21a417d878509be3d5452186a305f23b54900c1ad176d3d563088011001e003431b89970af217b2785c011001e00344378a6b94d618dc77dc677132d29ae3368a4280970044007800d07922774410881f144200c40168021005e29ac4d9804b003e3bec2dc86111e16296c9088f5513c220bc4f589f113d227cc63e8905188a26ac42888551bea1e3c16783e707ea266c38d8a470f221e6c1c789d31116480420e83d51d2a21b2900c6111442286c008800f001a115422b831506561adc4d18a4304460be47b9826f04a22e527aac00f00220034535804b003e3c2c52d921107922774018802d104216e430892010c96290c41789e913e631144d5886f0d4610740e9845b08ae0cac20081b114653c2e5358a8f951e0034008800f1036481a025ca6b1036012c52d8f0b151e21f443f87dd0fb61fcc7aa8098951f10cc5474f0b9e16207c018802f0e36291c007800d002229ac4d983c913ba0e3c9088011001e00341e489dd065a20d44f58cbd06ba088c5158dd1242d3c2e0258a5b001e00340088a6b1366206c1f3885f13c20fb44cd84331e0221f443f84570fb6070c04c4c1998320d72239c1ed08b5012e008800f001a0f244ee8a6b13660e3c007800d002211cc0258dd18e9e26ba025c00f001a004453589b31ba227ac65e8c7d065a207c018802f1346012c1f3835d0446291c38d878f0f6a214c4f0404b801e00340088a6b136648446e889eb13e2241423989a3009627cc658845d03a63c2c4d880e11ab226d2785c00f001a004453589b324220f246e889eb13e2241423989a30096115422e841d13d22e942c7832d005a00ac0f683810212175c0a7404b997a31f46288cbb0022003c006832d103e288450d8031004200bc18a87fd0e36291c111835d06c209dc1f380e101b6038c83d885f13c2470c4b991c10d9a420c5d888a51b6e012c31790ca88e7003c006801114d626cc6e889f1120a27ac65e9211065a207c016802b1e16291c90b89a304460d741b083e701c2289c90d8315064609bc23981ed08ae0524906812288e7092c008800f001a0f244ee88670b1e26cc40d8821103e019c0328069148611cc4cd8a4b240a1ccc3e287cd0aae1fcc79982b5013213fc42f8997242a1984303521b8022003c006921710ce29ac4d9881b103e115422e81ed03c211cc4cd842f0132097452592198fae1cca90bc02b005e483a908c011001e00341e489dd103e00ac017873d1e16291c3a092109ba30044007800d079227744198011001e00341e489dd005600bc1cc8a2b0656374244cc741044622644185215839e07241f052138d122f92906c02d0056078c905c1cb029148260a781bf024548064108031005a0044007800d0b72190432589970cce290a535d2092402296c9058011001e00341e489dd14d60f9c1a08a33005600bc20889e1241a27ac419882f07261cf4908ca2b241f0cac146520d8022003c006882118fa24f442a8f1f0c2205547738609147618744cb520b868228cc008800f001a29ac1f3832d104228840108663082227847dc8a0f141a343c63e893d21c621544298f1f0c22060c28a8ee71b6e28ec46e861d016e42a2900c81b240221fc43d87dd0fb610dc04c5201a41229ac40d802d005600347a5920b1d3a289c0a4844310fa1f749004e9d8022003c00683c913ba0cb408983951d39482e3318011001e00341e489dd065a00b4015868f0386265c0a485791362177c0898395113948261a08a330022003c006881b083a108c52d920790fa1f544d752059036207c901c73123f31cdc3ec825ca2cf1b343678bb09bab375442f4dc78932303c1b0880f22cd313662690948793) (ReplayFast.packedGroup 6 0x458452352298022003c006916310c2265c308864b148636b433389e913e631144d5886f0d46107482e5163806200b432090b18b0616e26a4c66710de28ce2f7841d02aa0f7a462cba51442286c01090731dde07cc0fa84291e9e3dd44624a2387f2224c4a24595875611ac200802b001e00bc19592171a920a0c3a7842f04c511ae2c68a3308d6288c2ca8a2714b60044007800d13ba278491789b3071e458c9148a43066e42c4498893913ea00c40178571106a25cc39e86c90e32291c3a08a2b0756485a858c1ed001e0034008922f13660e3c21183371442286c016802b00420e041bf810902920eac51b89a31aca093c12885710232045c41a89eb13d225cc6228d0b216221c42e18541246b12dc5ef50b19442286c008800f0042003433b867f132e2e5431d908321622172914c42313d9458e007800d002248bc4d9838f14b6108c61c89ed148530e60068011001e007c2e891628b2b0044007800d13ba278452d8423066e0e5461c801f0b2a290c3258ee70ade160c0898997070219dc49b891b0bbd30e652d800d001e00444f089dd072a48bc4d98423066e00bc0708c3906fe48a452387b5212e26ba914c02b005e092c9148361197a27ac41a873d0e8248f2914c24b00560044007800d005e088c51591ab86563744143459594b61a6c018802d0022003c006922f136636b44f48c451f72199c894859494470034007801108d627842c68a5b245e26cc8d58a4323ee0e3451151f7944e0ebc008800f001a47dc4228827135d288e5198423066e19b451151fb974a2f428d5c00f001a004491789b31466108c19b8edb1f6a47ec2ea91ab1362265c08980e11c320e041f38bc6a35728cc21183370022003c00685d5136219dc511508f875e436a7dac011001e003400f85cf22c511ae519858d08d6423c5178fb52452294a7dac58d211e28bc52d8fb508460cdc5108a1b106627ac4f48cad18fa24f46228ba510da3ee4654838106fe3dd40dc808512260cdc21190e3009600b4008800f001a00bc1ba8377073e0f9c4d188530782093c686829ca11f1a6c52d8011001e003476d91ab211e27728fed1a5003d423e1f68423066e288450d80211f3a20cc4f589e918fa32f449e8c451bea438c4368fb9195225dc6de8515211e43f28d5cedb07da296c21183370022003c00691ab0b9e175451d89b1022603848eb51ab94b6108c8d58011001e00341d683af136247dc008800f001a268c76d834d066e00c44218817022640841c08a47126232f453051aba3ee212a86dc02d005646aa76dc02d00560e241c6838f144e294c2d1c5d5235511ae2c68a5b1466108c008800f001a290c2d189b308d6265c86d8a6b8022003c006862714d6160c00f45a38b1a296c5198423066e012c5108a1b005a00440078021001a00bc914837506ee27741c483e7106627ac4f48c7d127a31145d2885522a2438c1e08f7319520dfc3158db705e23bba2c6c04b00ce00b4008800f001a00bc8fe92470b1a27842d1841d086610d421b88770566026476d8a2f24670dd421f83769db70034008800f0d1a265c2bc868914e615442aa8a33066e198c92183ed2466274c7ea87890d921e3c48b8edaa4670cdc5108a1b00422344499891706fe1b24125873b149532961c78ca4a45714f4273c46309cd168e006800f002247f4919458da3fa16347da8a531e76491c0068f4b0b1a3ed4529800f002248bc4d9838d144e48dc9158a2b1f2e0e24015802f086a098c22482828b1b47f4923800d1e96198c008800f245e26cc197924913ba48d42b7881910fa107421a843701321a342c685a313622276089889d0bbd168e016802b249621842d1814f088e052a925c02d0056110c21f8148a493003c0068011245e26cc197866300ca01a4412887d083a10cc21a843701321a343448a23144e411491b86590886218291ac00f001a004492391fd246a1074919d23310f916562ca8996a46b003c0068011245e26cc197804b246a208c43e86c9086a10dc04c85550d1a265c2bc881512e624e44f5837f106a092c39e87391495491e8fe800f001a0044919887aa37f15cc8df5245903221ea921c389071e0e2c5298a2b104a3a8286ec66f21b9490608c85c6a47f224c4a283f6a47b28ac1958286a4771a3c30352398d1621fa91bc02d00560ebc0a451bf81c246fa914c04b005a00bc91452358022003c0069233905226ba918c9db13d148be025802d005e48b620883769f6b012c1c4838f1f6948ae025838907163ed67da8a2ea4530e8c1ba522787f60f727b8c4271ee14896008800f001a184431d89970ae6166a911c18f0316383a910c3ab1fc5487e12c921b863e0c4a906c68510fd48061f68f9ca3db2e54863c4291eea21b274eca211436008443482fb1daa48043514dd58022003c00687cd135d2a3e157878694d70044007800d0c22189c773801e8b2b19042dc43c9865a2e3a025c011001e00341e48a5b0096206c2ca83a1136247f443e841d1d3916561e48a8f14b50f2602583890022003c00683c913ba0cb4410881f1442286c0188021005e29ac7738a3b1baa278441989eb13d2314463e8cbd241a1c6c523859514560e7c1d589b31362470c0708f6f06c2481c10e862f218d16565238011001e00341e489dd071220cc4f48ba5188a27ac65e8c5119760cb43a0921b0eba)))) (q (q (ReplayFast.packedGroup 6 0x26c4025c5731b4e19dc71e402d88d600340078011004227840158a530b1a296c521840110c21844007800d002200bc79489b323ee19b4197804b0022003c006838d022628ac00f9163132e15e42e3898b132624e41c0897114650086007800d002200bc235802b14a63ca44d9858d14b6012c4268a27003e291c521802d0ba626c4089866d00423b9c2b785830b8e265c53980319316343c63e8971141e21541f38d488043003c0068011005e3ca44d9884d148e00b42e989b1071a290c3368a37065e184451d89a31aca00844d48a01141e417c17c885519aa38041f98e9c8043011c33681131442286c01088d712662584687813524520e0c8db90df0b8e46d405a824f17bd00b60328031005a01a42db91a50b061972523c32f143600c40168011001e0084006869b1db6173c84785b7234a45cc4d8856f103218444cb88470cee0eb408989a3146e011c2ef898b132632f44b8897311b624e47b785ef0bda04d409b9229070611c405881db049e2ea2513c00f001a00440158a53144e291c7b68c389bab04d46f38382987300c4008800f001a00bc6ea4a4b83a60c546d04a2b8cda2f32513c00f001a0044017846b0056294c79489b3065e28ac4df89c118ba24b451d89a30716088c1b080e1144e28dc24c8dd1148628be3138e329457003c0068011005e11ac0158a531e5226cc5258a27075e28dc61c8a2f145537462ea908e987312641978a21143600841c582230e86303c6e390950d9e1b3407180db205d292e007800d002200bc235802b14a63ca44d9832f071a03845258c39134626d46e3c2230e86371a61cc3ad0ea2485a535d12b10a528ee1d68a2f8eb2485a015c46b009600b4017802b145e0fe61fd837680cf097439d402b88d6163452d8011001e003403389a300560fe452345b38f8e3bba1fcc031005e292c3a38d6280570ed4008800f001a00ac4f084010b66250c006800f002227841118741071e0cbc41889eb197632f41b0835d03160fe41678d7f1f4e274a2d9c00d001e00444f082230e820e3c1978a211436008441889eb13d232f44b88c45174a0d842ca85b3144e28ec44c880f0d9e1b345d880b101b602bc00f8c39236e458c5218eef132e199c4358a4f8a7a17d251dc00d001e00444f086f58f1e217a2d9c38f065e088c3a0883113d632f41b0835d031627a46228ba50b2a27cc4d58cbb13ea23745108a1b0022003c010800d01c2035c00f815d22c628ec4cb856f101e15fc77388990e022ec4308864b059e144c12788c114860be4445837f05e62e52015c2230e820e3c19783b51442008441889eb13e227a44fa8cbb18fa32f44828c45174a470c1b0835d07ea02644458db7115a247c46e89550b2a00ac07080d702ba28ec407870108ca12747f48f4f063116562158381037221ba04cc79b212a1444428402b871e088c1978741106227ac65e835d07ea0d841da88dd005602641ddc0b102b902661c7883113d631f48e18021065e32f41ae83f5144221443cd88ad119a27a4622836113e626ac5d28a1b0132290c1dd80e7015e46dc37a43bb99760eea04cccbb01320eee83d92048133289c5108031005a00440078021001a007c07385d1016a0eec4cb86370b0616ca015ca27071e088c1978741106227ac65e835d07ea0f9c1b08c7d238627cc4d589e9174a311465d804b1442286c016802b0022003c010800d109e22647aa90950d961b3c366801f0a22274c5d8888b015e0e048db841d21e62e541ee83df148614bc15781ed0ba202640e2814a80cf0044007800d0b2a37440338a4314d629ca51dc32f143600844b991c10d9a2ec408580d71179019e6e886110b1a296c2ca838f08d60044007800d149e20cc4f48d0b00ce17444d88ee70ade160c77d85de80cf163452d85951ba211ac52790db148e0e3c41989eb0c220cbc4168011001e003451d861d132e176c235804b00ce00c4016802b001e003401783ab03da05240918f4b039615c4049817312e60f9430586c9056a1df438d50db871e20cc4f48ba5188a27c469d89eb197a31f46288cbb146e09941978a21143600b401580210e7e470c86d8a3b0c5e18c424c9207111648bc4528a27009207b426e81490a6a042478b91b71729436e1c7883313d22e94197802b0022003c006802f0ba226c40898383049646aa527ca370c220e3c1978011001e003486d89b1106627ac65d8c5118fa32f47b7832b149e291c39f91c323fa48be5108a1b004218bc0708dc7093236dc10e90730b39293e1c7883313d22e94197804b00ce00ac007802f0eaa293c3d182870f1e092c7ce837f07ce10741ee8307056948a6215810f0701489624b850d09a9436e1d590daa2c320cc71f85c89ba31654008800f001a0cac4da80310022003c006802f1ba2291c3aa8dd59ac626ba6e8c38f0022003c006873f106227ac63e88510f1e1e444e98dd51ba22012527c031005e23163aa871c8b2b0e3c197846b076a163452d8011001e00344f084010b2a26c419592291476038452788610c2218ec5218dad17c236744f589e913e6314465e8c45196226ac2d083611ee60be416588c5128625d41fc8059030e1a9c09c84d30ac5293e51d80e1149d1be648c881512e6317449689eb0b3a0d8437c8834949f28ec0068011001e265c2b9806500d2218442f8659244a1e943da897d149e) (ReplayFast.packedGroup 6 0x2b3c7438109183e20cc4f489eb18fa1844428878f04ce342c33685c1157618dc5599297090e1c526e6c7b515863a1c0848c1f106627a462289eb197a3144044808701161c5438b8487042a3b3c7f58ec11566129c2608dcd01aa16bc6ff4dcd8112021c045912f077e099c33b85b510d620646e64ec1814e02942b8859d01aa03847604ecf8e2e1c542438109014e029411b8ecf156615c46e7c59d01aa052c6e74ecf894e26542c380f50b6a44bc1334c1f814e029460f4e879d0e2acc95180a7014a021c767929b10653b3e2b88ac30112021c04589eb13d2314463e8d0b0b8e296c463929f077e2aec30888a90c76166436b8acf1a73121c69c88509d0f4a8c05580a91d0e184413386370c822aec567866d254a27ac7678c7d0f8a214494ec78f100d3a1e9518ac3253e3a1c2e385cb096a4a944f48ecf188a2e94437929d254e4aa612585bea54f1f147a48739902e1ce2952d29d10653a1e55780ab0152029c4c58d0f123631f450789f3105e1cfc55f886b10de1f1420e88070f1e1ed4567883310a60e2474352a395861d1c39e8aaf158622a494f882f1d9e27a46228d0b236a172c2e390a90ade203c2be8ab310de0bec951874f15454a8e41789e9188a22a44f58cbb0b622abc25c8abf14be026c50f84870e0208644448f1717294a867f78a9ea53f02ac05386630cda1afc55d529d814e0294043929b87120e5454f929982a2054c0608122a52f15c405580a7014a170c2e486630cda042455d86bf0c22166462889eb1066307e1c48151183d4a5607d85b4a5271c044088360a5230cac4024efb90523bea2dfc8130b7d44f65c6913ca51f06846b8801b02014a36158878aa50b0dd41b8819f25094a2e1a083712513100c2028070a50f0d0c36e837506e21c5c38c819f0a524a161728070a04f0bec33688c70ae206dc81385c2a50719b443585c30a8212f2940c6170cce17c293fc439055e1f9c441927d902e1e1a93dc81b07be0f940d182d700e149e61ff816d034949de4a78a12a4eb1b7438d52738a56068c038506b8afe41aa938c9710bda464c437853d036602c40bf82fb115e22e45ca88e3111a420c0ae833d12e549b693686511e1e3374937c40910bd40262fa85ed0366060c804526d90c221742058cdca4d715cc5c744199746106443052698b721c4c1bb52678e9e499612c87329bf71e6c6fd5263a0be1a84351855f030e2eda930c43710fd497e3f5843510f94976195880ca4b70d1436f881b0686299c1a08fd308fa1cc439d874f04b9496601480270e09495e02e89cd0f3d495637891c89a6f108c5ce837f0f8a34da8f7c58323de3632929ca9f002a005c00989b0a4a3031c081524f833e03fa8f3c38102262b92786c375018e3c32893c0a9014a0a1c420828288c31184893400d801a479a8d6c00d23591efe00687be8f5b00343d64f1d801a3c7218bc00d062d349e0068d26992700346494f1b801a3c6a862c00d2189356e0068d5aa14b00348524fe1801a3f827ecc00d1fb13fd60068ff4811f00340474fb3801a3eca7ebc00d1fad295e0068a56811b0034046403f801a00fa048c00d012101060068040808700340214a67801a299a4a9c00d12a53e960068fa49e2300347884887801a221a787c00d1e1d33b60068cec9f0700347c14f0d801a3c326c5c00d1b1535ce0068d7299bb003466e4c83801a320a6afc00d1abd35de0068d7698c300346304d61801a35825dec00d177930260068c0880e300340384bb9801a2ee25d1c00d17452eee0068bbaa49b386c41a524b8346065c1f052498a5212b2923c67710d5490e28d84fca47b06540bb52378c962172917c2d50565485e208819d10c10f2620883c90f7a217a1e4c41107922182903c19908b10f260069207074627741cf89a3071226546b0899708223c4400f857310be1e9466e87b513a606844d682430d961d041e48376a40f2654208920706560ca442f800d19ba1ed460081a110c1481e006841112a611728fec38f065e30628fbc6df10521cea8d5c3410879407e006901ea34b0f1c0fc8252a2c719b43504bab8936124c5d5512b801a0104021873d135e43a636f87cd0e6914fe2e4853f0b8d436e11082191759423e10e833306c104ce08981329a5734ac2ce502f8ae23ed60708e9c9edb1d644254cdb99b630427aac6df0fc62a3a77dc7df10f93b9e02390990aca136276dc7f10d850bae44588ad123e255424e804705d63fa274ec7430932316c5d44e3d8af219942e14e19822219e48544dd18c4621526e3c67d10dd35960f2845a987318747594a5b8af2296a5d4c2231b8e20446074a73891a1b343804a5b8cee171a529c5691005291e33b886e948715e433285c6947712645174a378ae21722519c607145715643c24a27835a06bc43741fb83f607cc1ae4a21867615dc4b945658a66159250dc48b175926160e483e4917b011c4988935126e314469d8cb1123638cc84c8137215218442ae81d31b651d4620e8c848b1b187442a44cb8ae618742cd446b81b622f210fc6271be901a63a7873280cb0abc21c83e4805f087c874402d8cfe12e42e1402b8d9a2232010c75110910046070857123ba0d7c491892b1a1632c4265400f81c226146d3400d8022003c006802f0b1a296c235802b14a63ca44d9802113c210044308611005a3ed470c8dd1132e)) (q (ReplayFast.packedGroup 6 0x3c96146828b0402091a731c08700be398c00c82b102ed398e0448061132a05d41594e3984ce19b455d4e0d81aa0d7c07d8aa68e53198c61d886a8bfb05d46c64483803205da133c26709062acc3948acf015602a405385fd0d86173c3318acb155e38343428ad3258627ac4f48c7d188a21ac43787c5083a202422c878f1e4938362418ab30bfa021c044808b077e15e405580a704ce1b0c34c85cf1596174454f86631c363832133c483156618dc13344838ae238e473185d515962abc96189eb18a24af43088482a58f21bc962c1b70b8d120e3948acf1c72398c2ea8acb155e120c56992c313d231142c780ab0152029c7d5866310de1074561845908b63b5c1f383891f394b0e05480a50112021c045882f10661cf439f874507122afc55192c1851a08f41c78feaa57b120c5698e391cc617545658aaf0e522b3c05580a9014e029404480870116018c707859901aa126455f92c1257a19dc1df92b7105e4b0c41952b7815602a405389eb13d231f4622885110aa1e3c1f38809256e116295ec5992582398c5578499157e383c06a848315a638e42ea8acb0e522b3c2c780ab0152029c0528089010e022c03192bd1f5620bc419826725871cf41c4880d08b605243d1843d1d36048a960c48315a638e473185d515962abc3948acf015602a433192bd105e1cf4264880d0b861e3c95fc89713154af605480a713d627a463e8c4510aa368443752b98ae23aca94fc63110a93a7e31784950b31398e2418ad3253e38e42ea85fc9bb317b442884df0f1e1e12241ce631c7217f42ea8acb155e376439e8ac30e8e1d3c55f8aa3093238cc62889eb0905398e3948acf0156029c3088e630d8538e654f8e391d3e384c5654e9f9d3e2b4c2b88a9f0e522b3c05580a7137a1b0c55786631cc64ae46e752bb8e92211295cc5710a76314463e859910a2121c24c878f157e1c543a48ac29c7302ac0538e390cc64aec361449fa43a127a71cc9e91a1615c471c4e9f815602a405392bb0d86198c74f886b0f8a202c6f892b89d3f02ac05392bb0d86198c2b88e9f153d4aee2c785fd137a176a95cc58f0bb617f295bc41d1d714ad61018376a563162441150c382221a042e34fc38a86430a64ecd0b188a32725eac58b17a93a9611b83769c77283c506898118fa34e42cc4cd999b2132a6ebc80f0d9a1b3c6eb859c9bbf0d1c4ca4dbf86820dda6dac4fb0c0d1ca639480ab014e02942fe86c30cc636d43c78ddf159636fc1c48395153e17445578ab30ae21ed43d28abf17f63f0c24c873f02921c140848e3b136d36fe752872910c236fc6ef8acb157e1ca443083e71b6a1e3c2fe8aaf0e7e20d44f58cbb197a472c3d28bfa9d4b1ed46da4e0d872a381670688349bbf17f42e78ab30baa2a7c5578db50156029c39486c30cc63a943d28abf09321e3c5638bfb0d961c0c72589b69b6b2174394c63b04cd14ee29d8ab31bbe2afc55784990e522b2c73c8db5159e3b9436492b1107227ac65d8e050df933d61cd8be101c233d2959c1d50d454ac63948acb1b6a1aa456752af9dca33aa29dc0631bbe449c29d4f85905e2f8c380453b9b6a2b3c6ef8ee5103a16e455f85b11f0a14ea956c64104cd4aae0ba83e29a8331446a052a78f221bfa952c32f1fd54a763cd8850820f05140834f858dbe2b0a6f0ccbd18fa0fd47c283649b6b1ca4565884d0d9237846ef8abf15861b7c94e8ac717f61e446da8e16a54717b43b0886a9bc337845698729253f307c5654de1909a3784561929d80c2018c36f86d70f853b3e07785dc9d7b3af44284de1815602a46f088089cc70224043808b0c4e187455d8685077d1ca63948abf1bbf1b5c5614c1b8c3a2142394cac30e523b2436f874d1836226a394cac30dd63b2440b86e31cc61ca46ef8ecf15454a6e23d84b0a52f05d43064e93815602a43c787911d2545be5e98a0310a1449e23d84ac9b5302a40538da8a05711ec9244ecf80c2388c12391269d832f8c6d14e8792e639364988bd09bff116c219841a9b9f262c2ef4dcd8af240ac5234bd99e8a0972066c0cd17b132be05380a5010e4a6260fcac3183e1d1c6574c6586663192657cc1f0e7a3a1c08480a7014a0224043808b157e22a494f882f13d627a465e8c4510de32bc409837b02262a7c0a8814b07420eac06a8e4d1fd532be60f873d157e20bc4f48c4511524a7c5578e871a1621bc43582fb036e297c04d802d172a297c50f811706fa45ba60fce8702122abc56180ab0152018c60f883313d627a465d8c45195e1b2440e86d70dc22afc45484ad253e16c44358ab30f8a4a746d14caf955e2b0c7438109183e20cc4f48c4513d631440458dcd157e22a494f8dcf156621ac3e28dff098216146574dff8212029c052808900c61cd439888190b6212b4089801d153e09741d581509b9f042405380a50ae212646e74dcd955e2b0c7438109183e20cc4f48c451a1627ac63e8a5f0136022450f8dcd159e37fc94f886f10d610740db87c505f63b043c78f9d10a20f9c0c78ecf156615c4317802d0b862e5425a888b0e6a0fcc1f78aa715563d14784825c9d9f3b3c897c58521c93b3e94f808b09821cd439888190b6a044c7dc8a9f155603bc7a289949d8302ac05488069bff37345678e870212307c41989e9188a27ac63e80ab01521844428878f1bfe38b44354dff9b9a) (q (ReplayFast.packedGroup 6 0x2b4c13380870116075c2c186932489075e37588a900562b4c0eb85b0857b12d4023839d03aa099c55d883513e227a44f98d3b1a1632c434f84da83af2f145fd41d580562b4c39f8ddb1595043e0158ad3105214ec125810f0e7a34c2087c02b15a60bac1338abb155e092c414853b0e561cec39984b50e9e1d345518acb049e0944023883513e227cc69d8cb109b613642af8561091a043c0ea8136821f297c04d8a1f021e042c5ef41d584ce2aec41a89f3196227a45d289f1120a27ac49e80470056297c04d8a1f03aa075c5ca8085111622244a4822102160cec7f4813507020b1c15e80b1078a10b234fc1131fde1a7c09b49ff8d9e07cc37f472b80561f54569469d803a1302175c391072a2a8c7cb8aca80571bac05480a50112021c030808b0d3a2b2c3958feb1b7227ac4f48cbd174a00ac39e874113fe2a8c54f8395065e0bac1ae83e702260e041c1841d0846092c5558287048e278c549c34707b90bae01589ff153e1a74565874115461cf46dc89e9174a02a405282151c160a1c12581131b7500ae6dc89f1120a27ac65e808b0112021c3958feb0d3a2b2c04d8a1f1c1a2a7c1cd8e631546088c015880f102622647c2835d06c2397c167851308ca0374175402b81160224043872b1fd6398c551822304ce2aec6dc89eb18fa32ec52f809b143e2a4c5678f7b238602648e088ad00560cd44468a73155d00ae50f809b0d3a2b2c0458089010e1cac7f582671576383454f839b1b7227ac63e8a93159e470c7bd8cbb1cc62a8c04c88ad2382088c65e8a5f06c225cc06b802a95271bac454869d1596022c04480870e563fac13388671cc606c45558aa30446383454f839b1b7227ac65e8cbb00c2017c2008e9906c2397c06a8ab310c62a4c756c5dd0b753a660458089010e1cac9524e8d88022192731c26715761a745658db913d231147318e8d1c1a2a7c4f58cbd01160224043872b1fd60e6c1268f71066209945d2893d14be026c2118fb9173a0e047fd86671eea2e5445c8ca311f602dc8d24e8d84ce2aec3388fb89cc7383454f8267157636e44f48d0b188a2aac7318e798ce221ac2a08fee9cc71a74565808b0112021c3958feb04ce2aec7068a9f1b7227ac63e8e63159e470c7bd89e9174a311404d8a1f1d1a1e6c445839b14be026c73c4e8d84ce2aec7bd839b14be026c50f88510c56222c73cc32f245247b2731c4010dd63b944304e0d9c1a2acc6dc89e91a1631141338abb0cda42a466a837d0ae2099c55d866d1b7227a46858c4513d6297c04d8cd510d625cc36590269c1b022c04480870e563fac34e8acb071e398c6dc89e9174a27ac65e808b0112021c3958feb0d3a2b2c05480a7014a0cbc73c821504462a8c141824b06fe0e0c20e810908a605241f38e0c9cf30cbc05480a7014a47f41b083e701aa114c74c81489cc7099c55d866d0d3a2b2c6dc89e91a162abc898858f024a27cc4d58ba513d632f40458089010e1cac7f58a5f0136287c1d58aa304460cbc8fe8361031643e407388c911962ec4127837f085210ac87b4db981160224043872b1fd61a745658dad153e20bc4ffc72b0d3a2b2c37580610e7a1d0455183ab257a382a395c69d15961cac4f5889ba5862aba395ce8d1566021c044808b11362b3c1338abb1d7e185c1df858318fa1a7456588670dd614ec05580a9014e029403080631b722b1c3e18ded07ce398c39e874115462b0c1cf828b117e201c39589ff1045398e44d8acf158e1e443658e8d1566021c044808b04ce2aec75f8617077e160c3088cbb0d3a2b2c70b86fd17f646826dcc69d159639e4756826715761a745658e8d156620bc4f48c45010e0224045889b159e3afc30b83bf0b0618444b888671cc63f1463e826715761a74565889b159e1e3c42983e7105e27a462280870112022c75f8617077e13ec3be8de51f3e10742118db89f3f099c66a8aba9cc714ec3c287871cc64b6c4378fb9083a2e7c5554ebf98fa226c5678851256e1a745658ebf105d3a3644d8acf0d3a2b2c1338abb0c4e3a345078a0d195a31f441788511d7f1cf475f8ac29d1b1a7456582671576226c56786270a7602a40538e8d07f60d047cf8453071220cc4f58c7d12e2214473f878f158e0f745cf8e631d5a1e12731c15504ce2aec04480870116137c9408e63077d3e7e1338f9f15753aee75d882e9d1b099c55d8d2d155527fe04480872355226e37592ae8d3b1a7455989bd0dd6017c0318ac3104e226c4ff8dd30b7616d42c284ac9c8702a40538089010e390a65bc383196e09ca44dcac3155e219c7cb8aa30e86226c05580a90e9a1f344054e4388b6390c22e48b7865e22da6e9d045197e03fa4ffc01b0b0e27fa60bc01b01fd1a761338abb14be026c5618c17159e4b4c3138851140227ec5028981188a26ac3368cd51c02383c35182f921ba0bec8a5869c982f2b0c4138089010e022c60b8dd31f2e3fac551874d108a088c1c483af153e0cbc72f8923174a3a3296fce8110d94b762e991529d8719b42b886271d854b6e1338abb0112021c04586630cce0efc7318608a5b3145428786a6a1eb19c487a52d78d96385a95ed2bd048d398e27d8e62a5ab160c1df52d38e9a3afa968c7910d9637b437f92cf87ce08541b852cd8c2e39fa965c20104854b2641d85b09f8b3f1430352bd8152029414682010515) (ReplayFast.packedGroup 6 0x2b2a02fc05f00c62acc1338abb0c4e01864c08d1480bf018c55982671576189c68a89951596022c04480871fd601840318ab304ce2aec313853b1a1e369c7078e33153e035424380a500be3824411405f8b16017a052c02b157e099c55d853b014e0294044808701160efc52181090292052c1d88841107e40847458822932b018c55982671576032e31388a080c3018c55982671576189c04480870116018456580cb1fd60e3c45040cb80c62acc1338abb0c4e00ac55f80a9014a21445008cad106620bc1c483930e7a399c55140c587da29aa030c32d00c62acc1338abb0c4e0224043808b132a006400d80c50692032c1a28aab1fd60fb442c8a01124e018454f89e581c20e341af406180562afc29d80a7014a01840a4814b076221041208c06932b00ac55f8753132a206c614499593ca099c55d80631566189c0158abf0a760224043808b1fd6395460f8a9f01c237c438c848720ee14ec4f28e5500562afc5518c1f153e018c559808b0112021c7f58df10e320cb440d8d9707da2aac1a3899504ba11d472b4c1f80c6017e1d7805f020a367a4f2c0631566099c55d862700562afc05480a50112021c045875713ca3fac1d6828d042a2144500892718e6307c54f4c73865a319e1c68e5e929327941d68948983f017c4f28105014e029404383b11a612b1e25385b893cb00ac55f87570152029463349bd81f617f61d283748ac303ec2ee409b99d22802031cac3013600ac55f80631052158400d84a70b0a17f47718acb01160224043802b157e2e5c7f5853b0e961c6410a85b901aa26f22b0c0631052026c0158abf0e9614ec04584c10faa1cc2031c09b01162b4c031856f0ac216142c38ac7132a13044f28aca80c72b4c04d8089010e022c60f8c731fd632bc00d801d00c60d2a674ccad1b5932be6578aab0692377a657c2671576313c2118d1298e700ac55f8de5094e2e5a60fcad3013600ac55f874b015202940318aab183e2b2c71c8fb9141a31f46278aa718cf08f46e04c4f87da214a60fc09b00562afc3a580a9014a0224043808b183e0e249604c1f813600ac55f8f9d24020f9c553823d073e0dc2031c26715a6026c0158abf0e9602a405380a50112021c04580630bfa2b2c60f85dd02460eac1468149042a08f406a8feb137b0e3c63345fd80562afc04589bd0bfa16e42538995098227922fec02b157e017c2fe85d30b5a2e5c07f45fd904e00ac55f874b00be36ec62783b101fd018e00d8ad304ce2aec04d802b157e0224043808b0d2e130433685fd00c60efc2bc8ac71596405c3e2886b141e343c2ef8a9f0ba60ec46574ac784ce2aec3368aaf10a228045028d0f195a26ac41788370b85018e0158abf0116018c6748e9a8bfb099c55d8089010e022c30886170bfa0efa04dcaa301362b1c7208aca958f026c5618ddb15a6209c39e853b1c722b1c12587330e6e1f1425a886b141e343c76485d325412b1e04d873d158600ac55f8ddb15a638e4413853b0112022c56387c5202e1ccc34ec69d04b92b1e5518ac31bb62b4c4358a0f1266343c56385d3153e0e446ff8fee958f026c39e8db88137026c5614a5f85960b1c137409b98e62b2c5518393106227ac63e885101362b4c3ea80890ac2026c56988290a7600ac55f8823057a287e3a38732857b082c12e409b98e62b2c5518393106227ac63e885110a6099c55d83e70c5a18ac5658aa3072620c44f48c451ee6342c4f8890513d631f40158abf0a76297c04d8a1f0e8e33a45638dd70f921f1c15e8b95153e222c16582c704de044c1258f4919a90af61338abb00562afc52f80ab0152026c50f87c50f9222ac4038aa701f60af41d0871306f1375e1338e01157531ce0158abf0a7602247648ac30e92209c63984b50e6e375c2d2825d1c17082c4114dff8b7e177a6ebc02b157e2b0c3a488270a7631cc25a873701121c64691c20104b931ce5518ac3104e00ac55f874904ce2aec5578d23153e011c29d8ddb15a619b46eb84d9090e1c6410a83911fde263c6878905141e09cc700824b18e5375e1338abb0cda25746858fee9b771d2441388489b7300ac55f80ab015202240458ec51862203440587a30fd936a608981369a4700ac55f85d30ea64122087c825208900ae087802b1a462b4a6cfc0a7014a021c698c1230291348e6ed8ac297f7080c121469f81aa0de215ec267157618443138561156603ec2dc41d785621e1a087c02b15a6386c565810f153e02a405381d7159e1a7c15e83a108ba2f161f38bb5976a20ba15ec02b15a6022c04480871fd60e3c567810f153e25241d58aa3057a270a4a4c0a9014e018402f8dff08b90af665e8c7d0d3e00ac5698a61057a214a0ebc1d7159522a62c381228e5732ec65e91ca83af2b0c0158ad3155e02a405587d510121e3c6cf8ac70d961bac772872b13d632ec37e8da30dfe121c5598bfb0b6220840eb472b99d60224043808b1a463faa34fc02b1d262b4a2b0c26715760224043808b0c4e185c96a8ab2821f043c561455f8f9e0bae219887c857b2aac1f38da8821f043c55741d5865e0e0a087c02b15a6376c56587d503aa099c55d810f10521bac29d80ab01520224031880b10121d3c3c78aa3073a011c15e873b1886097400e820b106a12b44f589f118a2241469d82730442075c5598da30932427c6eb41d78056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c92e5317886e21f298ac0f706e517ce30e85f2a627103c2068070a62315cc3098d9ca61b4c34304530f8b063634986c60702da13cc038530b93ee2b2a984c5890b1626ba982c4091ef900366c5930510be2174329800ca60f08bc1b853058f760032820c73320821cda981c7db00294c0640c93010fba1f6c00a9239886e48e2156c2ad00294c0640c924510fa073c344843500294bfe3f5887ca5fb0ffc1fe8070a5f7102c2048070a5f321b46548d74a5ef0a941ee52f58fa21f4c00952f3a5e61b9437389a2a5e71e143c5830b0fa2441a978cb6d0e822bf2939cb730e822c0a015c02b24e549ee015927aa50b00ac942528b80564a2a936c02b24d94a1e0159286a03f00ac80f400d805600323dfc02b0f7d1eb601587ac9e3b00ac78e431780560c5a36ac02b0da9349e0158d26992700ac6494f1b80563c6a862c02b21893f860158fe09fb300ac7ec4ff580563fd27ebc02b1fad00560158014802700ac00940178056005a7d2c02b1f493c460158f10910f00ac4434f0f80563c3a676c02b19d93e0e0158f829dd700ac7754d8b8056362a6b9c02b1ae533760158cdc990700ac6414d5f8056357a6bbc02b1aed31860158c609ac300ac6b04bbd80562ef2606c02b181930160158c04981300ac604404d805601325f8c02b17e101c60158070977300ac5dc4ba380562e8a5ddc02b17754bbe167923ea5db15c4975d23110654ba60158aa70026005c00a80430cb54b9e01586430c7e01c2972c0fb033606748f588210b694a9e36592a6a5c70b8412350ff8056005c87f4ef380561a343478ef2a5c314a429585b8a5b700ac11e91cf0e3214a494252d59876291a944c02b25114b4e17282e306f14b0e07b83a118014b0641789e91a16231c4f989ab188a27ac63e8c51195a19b42b886271c022144759859b0d463b5443788550a26049c17d82cf21e54af641789f3135627a462289eb18fa19b42b886271c023dec3518e5105f221bc51382fb1b3d4ade3138e7ea55f00ac5d18786a20f00ac00b9106823b030408e48d9839e2362956c81b103e1cdc796830f04b94a9625685b8a54300ac324864d00e14a3631f860ca5031e2c3c2830b0565499e08f81d0a49b00ac00a8013002e266a8f6c78523da1e22917c81710ea1e128fbc02b0f9e3f5c3c4887d23db1b9c8e5c309056546fe01586450c8e003478e44198056106442e51bb83420dca6adc02b1ab500864138020a35b20944234f6d875a3db28d5c54f08fa13f28d2c01d09ee0ad28d0c02b09e601c431e81670c11467e1a483471365452e3f588829c73071471c44d58e7e126426a50f78d9637b43c88e7f0f921bfc6fd818f0596224c445899f172a19cc33e8632a1e305b41f150db83da1b12485c90b1b6d0eee2f985ed036a0eea852c6cb171d427e21b84351fd541de194845ca0d300ac4028803065215ac7878c6110c940f64c08e32a06b072c069502b901620142ae878f1ce61a82813c5471ec140962118337070d3fa608d808c9fbb07943604fd583622c1a7e2c02b0d6607ac7c188089f83095c1444fbf88463e7e4b98ee5941a21c273dce7b1cfd3b8e2aa8aaa9daf0b841ee4ec9988a2534437886b0bda0bec29e8d749d7f1b2c7df4ea789f213ec2604e99866e2c1a749c51d09fd398e2b88e579c0e214272acb2504462bc2721c60f0c0e065c0bb4e4180d6198271cc0c902ed38c60158013235938ae50a8b450c3a2d4a70dc5270cc138363f3887c978f2f1c5e84e098056005400b801313c137c61118c569bcb0c3c553c02b154d34de19b8d3692a3203c4a84be187362f826edc34d1bb536e61978db89aff1d747e047398f2a35fa39ac02b032601c232dc7390e69195e32b806d0cb525ae2bc896a97531d0c5d44ddf804e436a5d5c0271755376e43381b09baf0cc48df4dc1873222626dcc38d1c61367e04f8ea69acf29248344d318f6e467a68fc4692049345623890349a2715647ea4ce98e8a3fa2665c7d924cd32be3718fdc98e71b9c9464c1f8fbe47da569c82520792b3e16190f091db1b6c4764acb860e359a561c70920552afe101922e95771b7c8dd4ab3805600540098017135d2abe0158013002e00545334aab8056332a553c0152149226e64088388d532d3c4638b888a77236c4c3426788022182055c6d121d500ae0158aae8153011c6d440a581aa168202fc347104500ae0528e2b0056017c567402b805614ec565402b814a00ac5538c1515a62b2c1338abb11362b3a045ca2724c5022633386170d4100ae565834d00be2b3c29d80a5159e00ac55f8267015602a4044808b101220343aa874703621fb45558401185d14ee29d84870d522acc052885c95671844956924d156627ac551cc511c65017e02f8ed71585226e96189e9188a2a7c02f878f00562afc05580a91136201a54fc7c51c0129ae6448606932b347c2ec494993de0f7229dc94900562afc29d80a50e2925260158abf11371d1c56140a7803203fa052c02b157e1e3c3da805f159d018e00d817680bf017c56582671576018c559862710a22804656889a80bf017c0158abf0746021c4128e42810f1d4c614405f80be018c55982671576189c4288a05135628044c080a5011602240438feb00c62acc1338abb0c4e21341c58aa312922abc5698e330cda3c1c76140a5811602240438feb071e) (ReplayFast.packedGroup 6 0x1cf421e8bff27ea121c5378726a7eb1a343038d938b12162c04847278e4e1834305801700262aac704881d0ade206443c8685003e47144e989ad0e76189c6c98d7e94df005c0098a6f09614fce3318683275e21bc5078a0d195a31f44178b4d16e22dfc5c292b716cd4fc691e8862a7df030c9cb53ed86060c449f18808a7d716242c5808ea7d3211c22386c6a7cf3f1c5c453e5895e12cc00d8a6ea7c7148425953e186060c4498993d78a4220229d2c475095d1c969eb8725274a4f6c2178014a7bb283c65693baa7b3339c95353d78e4a4e949ed801506120c442c193d70dba12a43c393d91912181c00a831106064f7434b93df8d5e20229eec30306221a142b68808a7b7073c0e38d8ca7b3160c00c85b5272e4d629ebd3d70dce4f3a9ebc093274a007400c9359279305dc03684aca74b1c9400e93c9274a1b7438893d7002a05cc0e7860b191213cc25553d7868e0c349eac2ab04254f4e21c843b00294f2639293c8a7a306c49dd8b2aa79f0c441848786a79b26dc5e98c4513e221bc4188b86a793007425784ab0dba1c44036851b27924f2e0e781c70c154f2600c8015155605dc184860d1042084a9cbc19302ed1c9604a8725012e4e5c21e53c583622cb29cbd3c50b061c9404b809500321a345d0860723de13ac2a9817700d60adc9cb4cfb866233ea9cbc01d095a1c449cb4e0b9052382c39d53978dba1d543a39397103621ea9e2c01d278a13ac2554d2b9a5620ba9e2c725012e02549e2843ca78f15c458f53c58e4a025400e80190e4e4f0e0bb806d09554e0e9c18b468e4f1a343054725812e0d1c39391ef07b21c9436e87110eaa1d1c9cb47258e4e160c00e841d090e1cf4392874d095a146c63993790c0e198c9e1821516fa4efc9ca89bb0e022db29e1c5830c0e1d343318c730eb247bc1e68863083a1cf49e0cf2916f62df49de93bf941e21ba9dec9bb275b2db49ccd39514131c046bf8b1504462bfa392c72723de0f34431841d090e1cf49d693990cc6154463993af0e4a1d3c9c58b788e4b1c9c8f783cd10c64e642a88c730e7a121c9d68683275e152c2ac8663068e10749da886f141e32b43928215276228248f593bb9ffe20c29dcc82f276f2dfc5b88ebf17091c962c1875b0dc61c929dac4451011282650493b0a7670e848f553b196fe2dc45c28b67254e339c66a4a099fda28229ccc7270b0600749cc8606a75f2e1c5c4882f17c63f1a9d6c01d26f24e6627584ac8e4f00743938753095d1c9e00e84870e7a4e9436e87110eaa1d1c255806d0e4e4e643418d61068e025c00c82611056084c41183cb0ade4e7c9d093a8a75721bc5078981195a20bc5a68b670c4e16629d4cb8717122d449c88b6aa7334e9400e84ab0a361d1c3aa87110dba0d1c04b93990c154e9e4178b788e4f1a343ed8726a74b007425753a3812e4e5a9d0d2bd16f54de63469378a57b2a245b18b7916924af4589539f86ee46f4080539d971219b45b4539b8cda2d8a5fbc6e317ed4e661ec939784c2084a9cacef116d91c961a388230c1a1c941ec8212a7272dac5178b50a723189c759538f868e4e129c6c66d16cd4e2e69f886ea7131c9410953878cda2d829c2c82b10454e0e3138b60a7031b2c7c2537f8e4a208a9bec86f1f8d4dee197837e8e4f1c4436e8347003a12ac28d85210c16156c1ec84c30e4e084a667c829199d4de630393778b0612ba9bac40b00e14dce29084aaa6e3143487e536f8a0e43f29b6c16d033e0f8a9b5c1a103461844009801710364dac9b6899b10660cdc4f589e918fa2e946fa89b306e60e849298bd108464cdc4148ab2a6d7005c00981a103464db4419819700da49ec9b58433266d4dae035881b0346065c1f182b500da49ec20e89e9188a27ac63e86110026005c40b885110da21bc3c787c50cc61e1427e936b0c7a277a9b5c06b02f601b400b80131322252c40c83b502da18245de864324f6382400f841d0cda4daa9b6c81b07120e3c1b989b2a6d721bc5078a0d142632b463e89ab0c4e20cc6f988550d420e3c28792eea6d31e6c1678bb6a6cf01c42798fd6a1e34a2487840c9838a0324091536596f618745ab536380da01bc20d4db58b1236d2210c41f08422e529b0c23d26bf0e7c1bc516b87da2cba6bbd16b1aed4cde00a9336a6bb148429386c6a6b70cac3a7828a9bff262c4988dfea6b3160c8f78c890c194d5e98f8376933b16e406a899ca6ab205c7eb8f8322794c56038931326293f061178fc0867f0cfc4ed53538fbe220a9a8c82306860d14021534f903e0dd29a6c6d70e621cec3a5825ca6971b5c3a593498462301a9a3c23906f14d1636b874b0e653be60ab8ef8a6870fb46278a0707854d0646e815ca67f1f7443e40ff8b6e2a0c07f40698faa01a299ecde50e6d4cee1948fe308b14ce61818808a66f004c00b89d8a66b1574405533391ea22b2998c4fb25014cbe0d081008acb13642b284dca65b01c425485b0a65731f479f4cb3873a011c41c8cb30269308e1ce804718454ca62a484c0a64f174495085b4a64b08dc1ba5323809e05428d0c68723414c861d581ed02994c7e1a2834313b14c765e68e5f1b72189c3148625044a288a98dc52b2636116422a819d075e01c416c83e107ba363c0de83490c7605e298dc52b05be01c40cb924b07be0bfc1a387a5056916ce3e485b2a633)) (q (ReplayFast.packedGroup 6 0x513e31e8070a8435084a1381cf0d0a1a3400b93f326715086a2780cf288a18dca109426a89f033ca2292e70c6e509c34693f310f24642a17c571169d4e460479390a84f033ca13801b0b1250baa26cb4f25722e1289ec981195a44f2a25d2b9169d50c60d081a306ed506e04a941aa84f509c06794450b5e3fe431b85830e22149c3aa874728924f8491984b1068650c2a24c1b1164d511e0898ad8a86f4c4c9b05427819e3fe4a2285832846190497385af0c8618dc38886110e7a1d543a38753284e4fcc2a68801012e151c43d860f103605dc919801905720b9c1f38b791ffe50dc5bd5427a5ce160c21a9429284d51166b880cea8872c7c9e38eb2a883111c362543d9a5238caa1bc855287a2802a18d3c90c1d3fe606794372862073c2fc8ff9285a2e34a1fc559002d47ee8fd89e8a87b32b4a1cc83116f150de06788750c6e50dca1c9421839e5082a1dd31306e54ce61889338a87321d4a1b85832872508c21e52d783622ca45928b2d165639543c892d6a873033c43a8583012e3224a16801b284950de06788750c6e149ca1881cf10f21a349f99339002e12b2a1ace091de6351e00b80150026274c4d687911a8e3eeaa19c6c90e764e52a18c8750b06033ca16801b285f11dca12542d819e50ae29384aca8531f6c8c85427a846322400994258962183aa11c095038e322430754218d2e506e04b843ca7b7025c34b53c1937e2f4c62e89f1227b20bc7198b4c90eb033c392c527096512c60cb81c702ed033e20e873d0e4a033c25893c10e0e1c449e7913d094e4f6c43a9421281e0244a0d5421a61e363415483cd0f0e507e3fb82e690eb160c43a887910ee1e1c1ea882290eb160c9878d8d05520f5c3c388751a0544f689e81cf0962033c9e08707279e507c392841d0e7a5064a0e8559002e506e3a9941aa27b033c258941922794f369448376a7834f3425893c12842033c9ed8583227e5074306855907b21e2c36f8ab2a84312c40678311227e50729e0d3c12799507e21984b0a80f1f3c3c353cd8962033c3928bff27964a5c89e9407283a15649e6541d8f0a1e2440e83d90c19501e1888b8d011d44f6303860b103a0f643c544b1896244f49ed80cf0e0e4f3ca03843ca837004c3935407a27a4f6c06784b10e0e4f3c39294071a2621e4342878727e60acca08c2d31011501e9e78d8d1f5e05dc03591cb0f0e1f3c21e513d819e12c438393cf0e4a44f40e78d13002e29ba9c8c01321fe005c00f86852722471289ec0cf09621c1c3928db514dd3ebe2c58faf002529bea0c9407095512c6a088725019e12c49ed843d0e4a033c25893db2822160c5d08017278221e489e8a6f095950460678311227a3fe294dc39515c512c65ff93cb1ff212c46c986071a26156494d8a6f80de47b2258cbff14de005c30684b1103a501e03792809ff30c447fc91ec8e4f2764331938b13b9033e39387530e4a1c9c38880cf2822501c20e873d0866506c331940f279250742c484a50c1a0f641e6816d00e20ca4173541d93ba4e2c4ec541b97aa505440c85891b2627744ec8043105e27a4622886d0f8a4d34559541597aa4f243035411812e0c2418193eb19124a5c306808f079a05b42529410a81f004c2a892978b164a5a9c8c5712721033e42e80cea7c34c4c735c3451cd54f0e593833107da343462753438ec60f02067c7270ea6033a535c3312685033e0679407087a025c644872527d61c9c388841d14d6206c303860d27de48cc9f04a6b819e1c9c392841d14d64f0c9f0c6630e7a1d543a393dd96fa2de49ee886ea7871c9439380cf14d61d1c0679407087a025c644872527d61c9c388841d0e7a4f849e18389281d4f0e1bc93ef0c1929aea03843d27d61c1c53540cf8e4e1c949e1858309524d64067887510ee181c6448547279205ac9fe40cfa80e4fbc39387110e0e1c9453588230d1a21e434280cf27e60d2c98993b506f14f0e21a94070e0e4f0ca0a88770c0e506628d84770955505e9898376a78715bc2c4858b1b264f244f0801f0ea6121c39e90ff27861a149c891c4a7874f0c3055415a80e29ac3468879002e004c55789aea2f745ec719541396562c5c19883c2a8230b9c038540f8cc62de441889e9188a21bc5be540d9bee2892a05d3c70bbe2b62a04c9e1003e277c9c889dca80f025464493caa80b06c45974c35986a28c2535c8230c12181c06793c88e4f1c9420e873d0e4e160c9ed8a6b26b205d41e6816d10c64f24303842f08664fe4a0086830b9e16d46e99403904e2acaa00c6971f6615642a584a327fb464403853f98cc6121c9dc53c9991211dc0484e559caa2c1a535c72727b64f2421e831114d64ff418193f8a7ff0e3c58d53fda7921c9c9ed843d012e1a5c53553b9a75e21bc50789bb195a4ee29fdc6cb16514fe69ef935927de45ca535c7270b06025c53553ed88ea13029e4c72726b2071c9f6868d10f21a149f99339002e004c9e453f7874a0dca9f9c5210ad94fb639393c18b0644fc303472790ba1c9a9dbc24505cd1c9e3928727276e4fcc9f68bff083a121c39e87590e9a12bc259858900de181c121866327814fce9f68bff27961074243873d27ee4fcc9e653f797fe181c2c484aea7db2ffc9e593f5279b005c25753b7885e1c9a9d2d3cd27ce21bc5078cad10624eda393c72527da21745ff93cb274a) (ReplayFast.packedGroup 6 0x28bc587523b8d1e0254067887f103248ec304851b19121f3ca365391819e4e442c194010d0a52b430354af802605aca448070a95b1a14a5194ab8f9e2202a50cc33145950069c8858328022e849f988790e0e1f3ca41878710120ca419182b29f1706547c5540190f24e443a3858326b21c1c06794010d1a4fcca50887310120c8c55954a190463a8c0ca819108b21fdc43e54018b06528c3035391819e52842c588192956121c39e868d28024e425f5c82f13d2342c5a48d2b1d660354313814b17d552ae40c887ea40f067c90354a980d605ac04782b2a94f3cd455c4def9bde181a9c8c68d27222782a52c45508b20eac6c754a399124ddc3468880a943506425586070c1a01b4290868d28ba527e3ee9464844f4ccc113549d9a5606347595231a46220baa4dcaaf195e299aa4ccb511c8e2bb2060c0c1007d525e19b83c4a92b189c5b15493873e0dd29d5d38d08464eaaa48c78506161e2aa47cfb9164d52361c7835ea9172d3c58c8c9115d552263f382a30f0d521e0b8808ca6a720a49a9547f84720dc2a15cc4f161d4f6e2b891c6a6ef154c6444a1d85ae0dda43cd377285621e489f910890f321e450e947f284a0cac036806f0a3612bca35860d28f63f242da801925ea4f7c3c493db056552161f683c4a9071b9c1568786a9031b9c153878aa8db059c0b8946d00e151fe7148a1ca8fb01c415980f3011d51ee30393e70c1938a689f875b0f9a38a2a36d0ab01193a661978e98943b4ddc50e53e783924fba50eca1d190612ba50ec87928d62874a298663090e1cf425793e70e9e51ec9d753e78cc61cf4a3693e6a8ef1f64a32546d99ce4e94a3685d11fd9339e5958b7116fe2e143c88fb919ce3eeaa36d3a51fda4a547ff53a5a74a20c4a3a89eb197651b29f3cb8727ce2c145e9839318412876a3588790cc6121c39e913f095a12bc9d7806d251a3f2450e874f28f5287639e947725ae0e8450e547b96f220bc4f589e9197631145bd946d10dd51e65bc882f13d632ec5b68b7b1afe2ddaa3bd3af28ee2cac5808ae908460e449d25477905e3fb44f593a5197651b4a3ac423165951b6211946ca413054c50e9208a8e72dd45c18b8927ce2e4473f5471a8e647eca3889b7137e2f4c6228ba5127625944f88a03233a20bc5288b2b16022ba41c8946ea3f72cb45c28aeb066e108c4178fed23f551c6a388b711d7e2dfaa38c82f1fda27ac4f889e913e631f449e8d3b188a2e94658919d28e151ce5c393e715da2f4c1ca8c20a8e35034a37946da8da2c92a37c33708463c7c5ce90470b2a438c65483f11eea00dc5db546d9d7e2ca2a35d13f095a149c3034879a6ee21e2a34c2231631519e3208d6ea8cb0c8c40454358d1a1a3ca1a545d802605daa29c6371add1ba63749401a67e005285fd0bf105d4ec65b88b4727064ae243cc0cf190a44fc25684af0eb601b42908527251a4de491d817700261f74190880890eb088c9c040cfa7621d4c43c93b128a6033c43a92e70b5e00743ac83fd28025084122942d87460dcaa00c0cf10ea4b9c43c93b128a61624a1f942308ee11d4a1686370c86007400d940128b950b621c942d288a2fbc2a68016a8c71a0c2ad5453a762033c29393dca8430d04a1053dd8ea612b29d8cd6127614f36184830305cd4ec69d8871110f24f342c4943f284611d423b80cf0a4e4f7431e807128a651762c4860f07b20f34173880128b94f769d88747019e149c43c93cd08ee11d42c4943f2846129ca3187550e22107439e866102da068430790c50cc64f72a31c589087250b400b854b0ad2183c0cb8660a87f11ec23b85890f164f3c5c683d90c1e073ca1f544588721a3400b53b1a79a11ec23b8879019e21d4973945f279a21d4067864108f611dc2c48879083a1cf421993b127f25112a30c38f16214ec606788750c82121c43c93cd08ee11d431b92e70b12508c219847b003a107439e874f085e0ff4194801704ba1f5c39d93af27f24ee440d860f0ab60f642ae82e7042a09149d893b3105e27c469d946127024e1aa30caff16764264573545f85521e2aa22d4450c1d517617393390fee156c00b544587ae4e12a16c4390876005c34687db0ab54f360678527279a50963aa84aca847073ca1153cd819e51143208637279a4b9c15d85af10f2149c308841d0e7a50b43888747218a0ff419482e705522df45bc93bb13d627a463e8c4516f621b44378ca910a2215458983f516ee50943398b62a84b1e5c3e48d66a8430d1c12253cd886621e2896cb19116e2baa862c34127993fe64158d029c63072c7184925977a10248624879819e149c7fc87070e2250849e78879284a24943a48757225a160c31b85af087a5174a245425803a509468981cf002d249606789250b0635c2492c0cf288a18dc49253d18b5235c2492c87928423fe438393cf0e22033c20e873d1ae216bc21e945d0eaa06c49e88b23124a2cbaa2ed427103648caa2ac1b1249921e6a108ff90e0e033ca2a85f910f21e12a2ad421019e5094a2a945b8c6e35c2a2ccb2b1bea2c5aa2ac0cf28425094a22945525cd515e640882ea8ab50847fc87070f9e1e143c384f905a64fcc40454258b125092a28d43d003d509e4118695068a0232a12c01b09f65092a10d421284e514406754538d061aac99c8016a8a3073ca0d843d0d2e0c4418186ab1011))) (q (q (ReplayFast.packedGroup 6 0x3a34068436d85620f920e2c0d1019e0d040e2836d0a4e16bc97392891e7243121b6c1c50b0603441a0836d07f21ba42d68841107612b41ba882300de081c3ac82428dd30db43a681c50b0616d407a94d301a20db41fc80cf227e51ac3748fb306da03440e2858307f2534c94a80cf0b6a51ac07e8fe3107a081c794483d8682208c41e8f2a8dd3160c88485b501ea0d04412868d104626bc4128c730dd1534e0e2836d019e160c06883f9227e12b4a35910900de1a0ca69875904863ca2a69c341002a0aac91343f986821c1c38884a9104620f4945436d81a207141b683f90bba3afe1a083fb276535c683089d887f307142c1836d01a216b46b8946b095a1484037913f22120d0475f874f29a6090c1fc54d38d0651dc00a4ebf838a03441b685ad1ae20d0489f92970eb626bc11794929ae31c44300c4a921890db60688cef038a160c06784870b6a4a5406a80fd06da18043a3946b1fc61d3c714874f0e7a0fec22b83891ae22c045c28b3d16e22dfc57480470d961e4408986fd026a236c4e04d71905e27ac65d8d7116062cfc9088aea9ae335c475f8ae3166e484457d4d7196762b9c9088afe8c0303440e28583019e4a542da80fd01ea0db46b886010a364a346c7875b07f622fa300c341251218040384d7186821c1c38884a91fc24a24300c3dd054a26ba1b6c1c50b0616d407a80d5252a0344067873d1ae20db43a7913f28d6442430089dd136a26c44d19211822632ca300c6830c020c8c00a436d8b0616d46b880f5252a44fc3ad804d28d6442434189af068208bc00a82ab04aa0c841ee836d050535c607a80fd068212a4944807107ba0a9490841c59ae20712a68c6832895533e40c8606838b071425754cd8c4e2d2a300c3410dc6005412d82ab06260f9439086011045514e6bf8b911bd9512e00a939f1fbe0c0440453c1a7621c047c293c1169a2e143138b66a7634ec45b9540182e61a1c30553d581aa34aa9cfd3d50029071606880cf038a1c44255806d252e4e461a083fb273d2ffe3e79366838b0d0428d8bff25121c441ee8ca7218a05d439a82a9054a4f22068c1c50e9a514c0e294010b064e44a2593dd227e01b40378527298620ec303860d22123f2434b801901a2025c3e894cc9f6f025c7db54cd85661e22a61c58328f616d2a4ac81b107a52541708372a8a70714a0085cf22e64e44a298583227e51eaa4ac81b107a0dd2a2dc58328f64d64644809527dd512e06781c528024e442c1882527ba21fc89f806d251a21f4347868d0fba5172a00c4af27231d4c0e2520d969221e6a4a8b7a88e70ddc1b883a902010ade412920c838b071415b86411ae10ade43c8747056e071429388790e221cf43aa8d710b5e18dc2398b2b03624f84a0b834313b911ce31b847328914d5e86e926288e74c4c2399356856f2de406781c510f20adc9c892e70b5e190c29386110e221cf43aa882f13d631f4a2594011c9e2deaa00c32908b211541739401288651660f083b2a8974644440854b27e5510e3ee87cf0fb6005415c5401a82e0e8440d8fe310fd4e4629386110e22121c39e866127222e145a68e3313022804a2c943106860d144ee5391834606843089443105e512c4f58c5118fa37d4a00943106f20d0c1a2838928a10adea2d81c59ac24e4443c873d038a1d1c3aa82b70b062df4a61847316f1530e5bc8b7d298653249dd89eb195a31f45938b7b27872ddc58984232785530e5be8fed105e27a45d28b2715ca51be0899046856f21e43a384870e7a0adca634473905e27a4622946e856f21e43a38b790e7a4e4443c87470eaa2df42558521056e033c7d586630d06530c19188090f8a41841c484731fd9532e400845aa993174494a54c18c1653040bb54c7a74e27ac6288b7b169228bc5b154c597022d945178b4aa987005400989aea983162c303509993d6392261fcc3f213152de6278b12a95303541bb538da81a52da15bc1c5272221e438887070e7a025464487470eaa4e3415b546fa736523a15bc0951912024c24384ab00de0adc130946f011a05c430586630d0e4ea45bc9497905e27a4a3ecc45291d51be10988212211509e40c9108a7572cb45918627163d4ea65f593a8a71b160c8844f47a71a2e1a5f5c57116a107169c888790e221c1c0678747038a160c2548a332756509c3c3948317d636347a3858314661a5aa13c7d315654eae43c8707038a160c25493910e8e1d54537882b284e51227a3cf4723220b5c19491f58d6611627a3c2b328fa0c8c9ef85b497d752a47f082a328b929be3438d8d28da06f43fa86c2838b21e43aa874727221c1c06784870e7a50642558a6f0f0a1e2c29087c50fee1f4414782ad2982530c884856f275214041f39363038a182c33181c310d6116c5078a0d07120e846568c7d23f62d248fa8f46838b4ea42eb804f02aa07140de845b07120e848fd93ab17d620bca4b89eb13e227a40128c7d127a34ec6228ba5233a19b4a3754c388b2070c0de860aa9831a1c30581bd0d8552fe07c9326946713e451954bd8f8a4182a5dc2a306370c6c1734a2b89f228aaa5cc66d16454eae9d58b2aa92f20bc69589eb163e24f4a4b546fa8de2c8aa5bcdbd21f952d627c86830c0d4e4642e9390a9671824306868d191152c60d9815ea95b177c5725391a4764e4214ec3c507860bcc14e54019616) (ReplayFast.packedGroup 6 0xa3c15080170a5e1a0c9fc93af1e7229445648b17170a2dfc5b88b3d16022d9c3c886cb212a26dc4df89bb17e626ac8a6877320be3e4a79cc82f13d627c44f48cad197634ec622919d10d60bec79c9381149a2e0459d8b650f96273c8a64f39905e27a4622886b13d631f45b78f1729a53b361c78b128dd30a8437482e69ae3198c243873d0d064ebc5bc93f916f64d5ca6e4c6d84462c0213fc03f08ee11ec38385890c1a05b488480cf04fe1d3c636834107f611ec1ee8d7105fe3ce26b8c01d1ae20ad2636c27f0e9e00fc23b85890c1a442423d870718da05b4067873d1d9a406400b87d9234e1484a3251a784fe00fc2c4847722121cf4306816d08f61c1c636874f019e3b3480c80170fb20f4c1e8807105ba4dfc189501987ce198c243852f0d063f7c9d782dd277201c425193b1020a53548d386cb162e08749e04ecd803a091423d84751d9a01c429090190fb2202417f830107ba206c39d5019803a005c15a825d07ba206ca004ecd88f635c418e8f3905cd35c600b8fdf05a60f7440d82bd280109fe6b8803f08ee1624306910908f61c1c636816d0cc6121c39e875b275e09fc1f3938f2032005c9f983211d99406624393a31fbe128c193807084ff1cf42438c6d0eb605b4067827f00e2128c9d180170642529213fc3271fbe005c150827f05cd3f7e2a58559101135c601f84770b1218348848c6d0cc61a0c00b803f08ee11ec38385890c1a05b406784870e7a1d6c1908d711e720f741f3938f275a3b3429092fc9e730a8418593d700e135c63ad8321090e1cf41e883db275e09fc17380710a423b345bc427f84fe1152636c16d0b12121c39e8711094e1d1c25280712746005c150831d05ce0f4441584ae8e0f16248848a332922005a01fc85d007d12be383882284ab2094780403f9e72071412a803f07ce121c39e87530eb21d345bd93bd140252ca01fcf3904aa00fc06881c5019e218c257941529b20d1c97b44afa116121c39e87530eb21d342578d71068e0f741088823107616d406a8afd16262db490d822313820cbc1c58c6c9e73095401f8f390c0e146c9ee4f39819e034497982550ea6034489f8d71a52e47ca12ac0cf01a209547ef92f30cc600fc0e2873d1e724064a12851b252e18344ee89b307a60e3c3c487c50f9e35c2979cc730c060db2765c81f0c063b2a79cc2551e7203440678f312032509428d9388a4772ffc9b38e2f266d3cc61a38f30a0333ce43ad87550e221c1c7ef82551e7200fc06881c5019e1cf491d9019068e0ac47a28212a03328cc80c866325e6180c1ef8349135d4bce94b91090f0a4bcc4ee89b313b21f148e350198f9e1a3c80c9483135d48ee3838fdf04aa00fc06881c5019e1cf491d940f0a36180c1b6866328d252f61a483cf13ba27647ff94bd0f0d51a6a07860307ca0aa41ff8070a81f18349bcc3d30f1548ee38380d10f9e1e1c15483ff26cd0db61a3836ca0331a3c1a4817500ca503a7efc03f0c0e146ca12901904aa034401f930d055218240b9860709f23ce40678fdf07ba33dca10941e9fbf2f545f382e1135e1b9c7fa8fdf002940660688255007e4c3415487070f0e1c44a0f825501a200fc1fe930c84ab3ce491d8255203212ba12ac03f01a24de484591090cc63ce412a9469068e48ec06784870e7a537c1ee82ab002a1a0c9d793b916f62de441794db26af4e5441789eb13e227a44f98cbb1a7631144d5919d16da21ac37e8f851afe0bec3ce884f004e2a3459d935716c9537e91d8f39090e1cf41f3938f29bb2dec41794db93d631f4a59c85328972db43c88b769d9b20243e28ecca75b2dd45c1945317114de691d803f28d5486e9d68b7a84ab51a491d803f01a2033ca598173289644fc9bc80150fba0aac12a921aa89748ec79c875aa71f2dfc5c2945316e148ee79c87070e2251a43aa923b01a200fc9c753a38d06531a91dc0d1007e0d1c91d93a30d1a1a149f9944aa7470d1c30394d919120a949d154d98c0e182428d94d782da01c2a34cf39007e0344a0a908b27134a5c4d74f399e721d1c714c74f1c51471e1cc90609e7300fc06881c50e7a1d1c3a784af227e12b49ac929700de0924a3483470dc63ce4431882307a64e2279cc03f0e8e0344a35913f22121cf40e2874f252e033c6429469095a01bc12483471e721a0c29781f10cc6140424393af2772469c58a8ac5151a29345c08105085610a41fa83f3176d469ea6a8a5115222b2458b8b8516e20cbc21584290f221b2c8e38b950afa469aa6ac82f1ffe27ac4f89061197631f469d919d270210aca695381a7023eec3c883f8a9a71f245228a8516222d844558b72820b2dfc5b78b15020a2bfaa68c113196d51a6243883ca8131b8c02f54018aaa156439d539f868e3ce6371939f04b6005243ac2a5042500fe2c184af0ea6160c01f84ae907b27744d989ad134621d44e946e984f60c4a1fcd4691605041611191fc807f1d1c98480d10e2200fc2c193732832175ca0086e8807f1d1c388858b0b060714243873d095601b408283f9107a277401e801f136600fc1c7883513d6314464889b103da052a41ec0d10b065064a0084ab0a421ba6410881d29a23eaa1fcc3f90b16160c2b784870e7a50242c181c507f2121c39e86e927424ea2374c5830956148438888211032207406880cf247621fc346944a87f3)) (q (ReplayFast.packedGroup 6 0x2d849c08b648e4b3204392803e99031d1c0e2c03f0a4e071464084b29ba718f435b919500e135c635c845899031d4c0e2803f0c22121c39e8b790dd34ae45a444af86524bf422c845503da0eca0e2c067019e071481f81c500ce00fc293875327ba006c89f863725ce190c2c180cf0c1e12bc3748177012a024c9f987ed23212826862834105aa4062374c32925fa116422a83af1b1d12be0e28753227e160c033860f007e149c89393dd25ce033c5c68baf29221f443fb82d7002e06f422c41c5838a00fc257864125ce16bc321858300ce1844067887f1036282400d84770c1e1d6c3748177037a35bc6408239292532063ad8327090e1cf422c83e719023f8a6b7c7cf17191ba60678067038a00fc2578a0908ee28ac973875b064e21fc2c1860f102e190430884870e7a517c0b980170fba1ba41f38f3894571f6c4404a09807e149c25784ac87a31f6c55941c5807e1904257863725ce160c0338611019e121c39e81c508ee183c3ad83d128e62dec5bc882f13d627a463e8c4510a22db43c88b650cda44f466a43d186522ebc16b94a4838b12bc01f864125ce190c29380cf090e1cf406881c5284a4bf450483d107be0f740ba82a510790f46a10834706920f440488b7b011a351c4ee4a09a5fa0aa479882450d5912be01f92e70a4e033c38884a701a212bc356c32925fa0b9a257c4a725ce160c29382a5095e49ec0ba89ae895f35bc1a484ae84ff4bf41f0406780ce00fc29380cf27ba09fc01f80670ea6149c25986370c824b9c2d786430b524f7400e87590e9a17ec06784870e7a3edc3568a2b05722824a4a8cbe941309140d8832905ce4f141f38a08945749ec97e904526751ab601f80670ea6149c259863725ce449c9ee80cf171a2ebc51587f705ae429c34b425f88b2488422a40679ac200fc293806704be12cc243873d0e8e531a12fc03f0a4e18f403886ad0d56097c9d680671f66184406784870e7a0c7440487c51ae21a143438663289a51cc4358a0d18fa21541f392969ae3097c9d6803f0d56149c31e8071063a20243ec86850e7a4dfc01f863d04be374c9d640679f6600fc3208d7104be129c31b86430a4e033c243873d1e96019a7f1cb17170a2cac1f6938e80cf129c23d8475003a198c243873d27121d3c96b931319ce070c7f186972766025c2ac881b00cd35c601f864104be129c31b8fb3090e1cf46b88f4b8d1a469ca1a4f39a71e32064178c8116f535c612f801b019e00fc2fd92e723aa3d2c1a085270c6e19042d785a9094e3ecc3318611090e1cf49fc8d71038644f43a792fd1e7144f69d78b7b16f24d5ca2b4f39809e052c1d984569ae300fc31b85270d2e4bf401f8641019e17ec97391d50682190c12f84a71f66149c39e83e105a635c43a78f389f67097c23d801d007e17e429384870e7a2e345d78a2b29221f149d680171f6644f4940806b05ae217c330513d8d1e198c30882a9177a4ea4435913d141d3ece12f803f0bf211eca488a2b002e2ebc97382d305ae070c067845884bf00fc2fd85f70a4e184406784870e7a034493d825f1f66519c5de8641095e4bcc1a4801f257227727d9c5270956149c2fd927b0bee4b9c31b92f323aa0d24243873d1ade3eca979c347054a0f927d9c08f286a3eca6b7c4af0e8e0d1c4d7425f807e033c06881c50bf21844243873d25e6097c40f8349233e1e2c4ee838f05524b9ca28425f8a4e17ec93d85f707ca12bc15492e71add00fe01f858908ee097c30353b18b9e1b0288dd39522354eb63418687002d4e96a668b64a47b0d041fd83a31f91446e4dd86fd16d940be8178fbb162940be7dd909515fd3f261ee82ff08a93cbe59d8aff162a2d2c8178ae69ba71c4425283d1a5fa0c6c038427f904a374a12fc03f08ee097c13f85890036033c1e84dd38d1a1a3c43e87dd002d0f463a983d1096601b488d4a099652514c59243d1a98621043068f8b1f91097e42e825f04fe1d343a9803f08ee11ec38383d10eb20074259806f0486121c39e8f2916f64e549de8a0116da2d2450489bf18ba531495b8b6287a300fc13f858908ee44241e8860d02da097c25180710d2e0ca47ef43d18d1a095400b425f90ba00fc13f825f08ee1624343875307a24f9430643d18b9e530a12fc03f0d0e1a0c00b827f08ee1624306816d019e0adc23d94910e9a1d4c3ac8663003a121c39e825f0d661ac41e884b300de090c19181ed1e5220243e28b7d10d6283c4c093bd29150f4600d84a30b6a01c415092fd1ba6206c1ee425f88ee1624306816d0d0e1a0c00b875308f6097c9f186c71076208c1e8929684bf1d343ac801d0b9e128c363807104be20043fa8f2e84ff00fc23b85890c0e00fc23b8589003609fc91e860d22124fc29d1c57116994e262439478a6ff198c5bc949716f94bfe2118b26a5ef20a497f523da47a1a1434693f3007e162423b9109293e005a91ec487019e00fc13f858908ee442423d87070c1a006c91e8fc903224bdc3318ce788ae1cf467352978d064a5a673c389275e4e9467352f7894e006c23b85890c1a3f240c89109247a121c39e874727464a5e00b921b864611628f9cb0b04462bd213fc27f0802218c13fc03f0b1211dc13f868522121a3400b91a7a7e6527a80cd28907b93e4ea1083dc86370a8418d4f39803a0914331845f090e178403882bb05ce) (q (ReplayFast.packedGroup 6 0x73c2178c1d0b064b9c30691ef002e13fa60ec6630e7a3f8c5be44d3a5fa05b42698341218a4a2ca188b9f03320e2420e86c316fa2de464d8c1c89a705b499d938f1f56134a9c7c611033a11741c49439271327ac63e938590a22dea9c0c45508b2079c1d9533ba5ce363296bd221167d4aae219881710fe1a34347933aa4432cc43138b349457022c219803f0e3628ac11b823f25ae022c1fd83410e4a0f740ba816d056a390403893eb011e13bc9104a2b807e1c6c96b875501164aac12089ef086608041a383e502e64dfc00a868d14554dfe3ee832306254aae3aa89ef01160b6c1708235247639049559357887210ec5594e419c824fd2955c9ef019e0f7495581c910363f7c99dcf0115654c0e3468be4a5e71f6c40452d7807e1c6c04592d7047e08dc1fd92f287a305cc44087dd07a14bce1a087250bf610cc1ee88810fba0ad296bc755011627bc96b92f304820d1c99d81a300e210cc29183e5293e17ec0b9930311014cee1a3843307b94bce3aa89ef01160b6c17082351c5248ec9798439087626bc00b87db09ea20242a488eca5e727bc06785fb25554b5e3aa89ef0d0a465416d82e1255610e421d8c9515654aae1ee881b10fd2496492885ca52f162c9c24c9ba736326a91dc3492555022e6b0808aa44313142424d1b9a3621b2908d2e70b7147ee2c486090c0e05b42778070a1ff184426f86068e4f05d45ea91d507be183c9739195034617de28e8660877b0ff47a2887481172df404586d9151e450c3aa803f077a1c9c7fc8173039e0db487f8341194e47542fb50ff839e1c6c067c9ef019e0902393c3bd01161b643aa803f0e7a43fc1a0871b047e08dc39388d90bef1014944936709e61fd4296882b0bee208a393c6630db22a3c8a1801700261c9c20e882f13d2311491d816d080a329a8e3c3a1262943fe36c8a8f2286298c3318baf0f0e1e2c3e2860321fe073c90a836d297a0f9287fc663002a004c7f591c713450ef61de8b789ff3004c87f43bd81161b6401f83bd0e3608dc1a091fb1ff216242c5808ca3f71b64547914315650ef604586d9151e450c3aa803f0e7a0ef279cc41d0f8a31221dec6d9105e1c6c4f787870f161f14624841d15660ef40b9882107c90ef627989ef156605cc1de86091e72492c3304a8f8fa62a3a8cac639289d3b5e76b8240a28713e43e88784877b05cc06791a081172df41de8755007e1cf48a1808b16f144f6217921a8117198c673858315822a245248b7b15fa2ce441789eb13d227cc63e8c45135644f45b1808b0ac144f62c18637299244f42dc4ce786820d3433183b519ce1a0c3438ac115122dec59c8b7716924e9c559857113d627a41748c9d18a231f46228d0b1d3e21ac43790a9083a06dc2d988c9232a04948d386311ace1e6442983e707423f228d3ce0f10aa062c05780e4a32b15c4a565143877a1d545bc803f0e7a198c7f1858316f620bc4f589e913e62b045448a4915fa2ce45bb8b1318fa31144d5886b10de0bec20e914316c622ac04581a70b6216e434b85dd028a152c2a881410a5a4bf422b51438b0618dc2d885b90ba244f606a921115c93f8e5bc882f13d627a46288c7d188a342c435886f16ee2dec59c8b4916260bec3e3857121523a7c0db8fe30c62359c80cc3f322853f8e707885501c60fcc6b34ce7905e27ac4f98cad18fa26aca538a4916f62ce45a48b631daa21e46f9907119034bbc42a44af87e62152045c86f10d60bec30892e710aa1a8c15d808a877b2df425783bd0b061d5401f8fe319021584973823f19ce1c6a2b0c5b10ac216e27f1cb790e7a2dec2c1882f13d627a44f98c7d188a342c4d58ac11512292457e8b7716264e6c5b18399193621ac20e87c9115606dc86e85c70c22204c2d885b9133a17740a283e70282115a640c3410b0600640ba8bd501ea320431f823f21893ece8ea92e69e973bbc48e83189e7336341f0857585c24b9a257c3bd0b0600fc31b8c6f17aa16c42dc85d121f60d044158ce710450ef63aa873d095e134c1de8b7c89a74e845be43bd96f220bc4f989ab196227a462289f1120a27ac63e8c51069a0ed45bd8ac11512292457e8b3916ee2d245b188791be60e4c7b9885505f21e5c977818b030e166c2d086a70aea15dc269813915ca46f410a8273049e0ef2720c4f5012138e627a80169c5301bc7204ce78db61b744d74c818c1e14749448725994e0f8c18482b4895f1c945ea87550e7a3eac2b58569090205b403884af047e4e4244bcc9d1acd1c9631c863d00e21d5439e84af068208fc94591bd2722176c0ba8e9b23aa15a4a2044af895e1074217843116f22df47ff883113d2311443687c5232215a455940cf85c20f82033c3a3143100fe0e2874d038a019c0678d09007d0c6e98982e681a3162400b81730c1d00fe01f80d10c82149c64084b281a30714033803f019e320418d80d11c52149c2c484770c1e065c71c801b02ee06f40aa8611090e1cf425985a90b5e18dc9d7874f009e4b5c0a5931308ae339c1c48f47270e20c4a3891fb13d61e6c44b431b990244fc392858300ce183c0b981c5007e149c64091770c6e033c97385af14121844243873d1c521d3ca35801d048a4bf4194831b002e1f5c2ad855d08b2074c79c8b0116e22e145b38b7f162e088c35392a7137626a279cc82f13d627cc65d89ab0d4e) (ReplayFast.packedGroup 6 0x7a42ed45fd8dce450c1a1822f2906077c36085db01ee17f218dc7d329050a8e3028663011650841518b73270e2c9455e8a4505761d7439e831b168e20bc4f58c7d14de2c446fa8c4f253e18bc92b4a6f86360c9c035823928e61844727839f18ea51941bc946702010a8e302866301160a8c18d939d0116198c30282a3063600fca108a6f1b1a4ae492780c32161493e6c68db5064e01ac01f8177135e071c0de822d08b60eac92790b0a573160c2b04a6f8c0a0a8ca10873d0c2229bc41789eb18fa44ee5938df516253ebe5918df5161d29be308873d047220bc4f58c7d1c9e39ac3088583064e00fc95c86e509f612148a184c48637160c037863718de36d453793ef25490a8e302866322764e7439e882f13d231144f58c7d257a38a46da9421064e01bc11c92f50b1618240b88faf05460c6a97ad2b9275640d485587c517394ae611c8e4f045a1c3a89dc73d16f625fc95c860528421cf44179497064e01ac331873d0bc227ac4f489f3197632f449e8cb1287252cc2c58609296a05540b8945d25ea0a8c3c386c91d32276c9e3913b0d360aeca5d9465042a1c0437f85130b222ac4585891d271952ce3318db5135e1b9c85591430fea1f4c36181e5002950e66da832710aa0f9c11694390b161824a5a817100264bd415194bb0f0e3a6410a86c913b64f1c6fa8b091c3e2c2a116c22d054e0b9aa4bc66328e708e4193806b00de0e7c9898f3928ca52ec1bc8faf02014ae6a10873d0c224ae45bd897f28e551e602484dca8e71cf441789eb18a20c9c308885507ce5194a38cb491626369c57254698ae22c2aa33c1e50d724bd44045465875651460f6845ca873266c6fa89b2a5731cf44bf92b8a7e31b9427d89f6a5731cf4a1092b904720c9c72793f105ce1b9415191431e72005a95ccb3f169e126495c53f184720c9c3318e4f05ce0a9c151870f0b163aec30784f900263ce60f28c749d770d149f8470f807a01041cf82828c0b198c39e86050f523e0c0b6882f13d631f45bd878f10a2214c30883e70e1d36fe0cd86c28c0b022c6df94210cc600fc39e882f270e27a462289eb18fa2dcca2793c50c0a46540388bd5261a05b479c89ac8c0b513c15486051d7618445ea8609296a26b40b994389d7721541f386ad247608b44d64dbf8cc6513ca10873d1b7e160c98782a916f620bc4f58c7d1d7618445ea8d8d0c0e26bc0b984f928713aee037885507ce1ab491d822d135d36fe39e8ebb105e27ac65d8c5118fa2ce45a48b7b10f2126442a85990b420f9c06a907b042a0d6c6df8b12a06b007c31389de8c0b208440e87870f161f14302886d083a0f92393c3490e4e40d4009544f8dca13ec8a18a8f01a146ee8dd8070a1e30d0487880709d7700fc33194210e7a4f144178ebb232a01c46da8bd5261a05b44d78f39903a3ce275dcb4916722dec24c93c505520c9c5d78ebb17aa26bc11686ac9d770aa45d7882f13d631443088599101e3aea79cc2b106da3ce43c354398dce2a3c00a4ebb9d760b9c91d8215045a387c4da53c58ad64f12a1ac403064e0aa47fac23905cd388637383471fe925ee1a487268ac70174445897b172a158c7105425885e10c47fc542181161d6a987d2e7261d503e9088070a72f1844973885505520f9c67b53099b1a36d498490b128da4e5a9fcc013220d4dd617b930526e94fc60618376a29f18c48a753e59f064ff29ebd28906820bde1ef83dd02da4f5a176d07910da0bb417b826ea7c71e9c01f93c493f31b944fc53dd8a2a1bf29ebc2a900e14f163d384f3278718e429653c1977a4c329dec51310a14a7e1fa929ea53b18ac94e4e618e7a121c73081c4a7770b545fd4c819be6189c76a906319014ee6318922310a94ebe24d879b0df92516449894510d621bc3e3901307ed4ea611192a6a1ff271463e8e7f21fe2fd29d3c9f31c914c7e2b58070a61303d48584481812a1a1c2404a1193922842045cd6101154a5e07b83789717160c5c54e95832e183a5edccbd18fa313c608878f17b530764f58c7d195a0fb4627878f1d2930661c78b08923b0e3c585408b81163f8c48e86d90f46307460c871b047e08dc94084fb263e4a5c4ec4eaf808e2bb260ccb89165e1d543d186d91fc62c6c19883ed0e362e1c5828b1b07321cf410a8c18983b3f8c60e891d0f461b6438d823f011608dc94084fb10564c2475789aea423160c07e9210a74305ac3044c1d983a2de274ac93f141e0f04436828f1d293076045891d0f461d547f1873d183906be0dc81aea71f0fb419883c0983b4eec4f48c45164e1b645ce87c514c61e1a0d7c1af026d24765be8b7b183a022c3aa86eb0e7a2de448e882e99cf0e4c578491d869a27ac4f48cad18fa24f46228ba5164e2bf45608a8916722ddc19b8393084616545ce837f21c616cc12788f1045624746868852923b2ddc4f48c45173a2a24560833715fa0e4c5d285950b6624743e489eb127a31f421190e3149227c448283f10632339c6db8ce9271218bc57286110c562d245b1858329913f8e38681c499cf2b045448a4916ee1e5c19b8595173a16cc6db4c1d8e7a022c3aa8b7d16f62de49dd89eb195a31f49e18b268e1f4c3430588210efa0f8a269c3fd05b20f72045c08b0e1e1e3c39e87a30eaa1ee43db88870ffa1fec2698c1d218a03f45be8ce716f1307697e816d2702))))) (q (q (q (ReplayFast.packedGroup 6 0x43be00a936a80cb019440d8f00a17f004c9268feb220e26b41f6909c9f23160c30493ef0b712ffe140808b0f9e1cf43ad9211065620245ff90ef255e42fc7c850efa1de1a342b64bff80da01bc5ff50ef8f9e21ec4408817245e450c8774f918f9e3aec3428c9510f6220474c8817083a10d484f8787249a38241f6910c9d973b2c7c852af8c7634ca383c6e509f61c1a908c75b01161f3c19584330abe202444088170d1a1a148778784a37f1a847d74f91977a2172765c06b0f9e205c95782d710bd0f4e40b8ecb10fd0a0604587cf0502160c1e98f830f521e9c32180fd10ee3e442da8ac3227e12b43ad878d0c1a181c00e91cb032a1a1443e870f0bb90f4e04582810f9e00fc3ad88771d760f4c97393d317fd0f4e1cf887700de181411c840d07a631d41bc80fb03dd21de03592108503022c3e7873d05021e3c3fe8f830f521e9c41789eb18fa3aec2078877073e31d422a8199086a17f46f7c81b06e521de3e78ebb237e37bc43b92cb0486081c5fd878d09f2005421a937e90ef3aec43b887d260647de21a8ab290ef206440d94170326481c43b86089bdf18449c2470f903603dc9fb45fda6062aca140c28101161f3c2fe8ebb06361d6c19588090e1e01b42b68d9317411c3e3e78ebb1bde2ffc206870f03de31d25ffcbff23ee01c275dc4370d1e22024fcc58913f137be219855f27ae205c40c84f31bdd1c3e3e790ab04720c9ca0e91430f0e1e14a4482d709f63aec387541d874a1b949a780ed0e1d3aee2c58ebb00261a3c30453d38f9e2ffc038881709e6507443e45fd8502022c8df87cf1c524f4ca6a81a3033a31d42fe87870f0a17e444091cb086e0c6aa6ace2917fe47dc33053d3886622042fd8b9ea74310ec9e980170026007a8fbc81709e647da2fec81f0dce090ca18428181161f3c34292f5110221ec40b881b0bfa450c9e7878708664c4c55f875b06e20a049d04bab81b62eaaa3dd47b2161534e5d1864717762182a66d0fb26b1531e32292fb10bd52f60ba8090a977204c2cd54b59746218a878c4870e093e460b68f9121e146fe8df8418a5a727dc98749a1a5a64b9a31ac05d134218d26e2c38f1b8952ce0cc819b06e5525e05a80e6a8f3219422e81e719b9022e0458b7ca8e70e54576546783d631d219fcdb720e60cfc5d84875868e21d2a1cc31b266e2764157923aa86b0d1c1f14dbf8ff636fc66e50a7839e429aa12d42507bd508618483dea7cb0cc44ed53e387fa4bf48ca8f8ca78b0c8c3e98fc4a7430cac97a93a118ea3ce455581eb139e01c29cbc6411dd7362c699885d19ba3bac0ca935921614c2687d90b0a57b1ef42098864a38b005c8e251e1a5fa10bc22c507d997632f483e8972a28f006408049cf873e08e414148a5914a51e2045cd61011525165918331161d14de3368b34854706f4a2e41c58146027c353408b96f21cf404582a3038a2dec5b6939515822a245248b3916ee1e444178e1713d627a465d8c7d188a342c6fd85371cfe37b4898818f128a36dc10e834f176215f44ed45378f3a385c1658852838b2de439e8d3f038a0a8ca4743d38c6e160c2d890b101fa3e0c0389309064e4f7a0e2c73d1a7e2dec4e785370b060a8c04594210e7a21ac43787c5083a20bc4f58c7d23c207142c1832b07a6451c2ee83ab25fa114c0a090b087a71e9c279928d0f120f4ca5251e1a5ce1ea49cb49cf8a6e0a8c04594210e7a34fc2c18637038a4bd4435886f0f8a10744e79146838b071489f91e11f05320697e82f6939f0cac97e84590d7607ac9f2453796f21d74151808b0e7a32045608a4916722db45a48b7b162620bc4f589f113d232ec6288c7d1a7631148e1929f10d621bc17d90711b6e273c3e585410a6e1352838cdfb101e3a7a1a9c3530b3932065bd92bd0546022ca10873d19022b045448a4916722d24593882f13d627a44f98c7d188a26ac87b886b10de107417d8427274221e45b1926310a932061a6873d148a2af45428b37168e20bc4f589e913e632b463e8c45135621bc20e93a116c241c464053a1a5ea4cc29c6c41d26630cac1cf931308a94bd62b593e2a57b2dec151808b0e7a4af459c8b49093220bc4f48c4510de10749eb87a7007e4f1443c86e8a57b0d3439e8a45157a2a145a3882f13d627a44f98cad18fa31144d5886f083a4f5c28087a7007e4f146408b609bd71ce45c891c285470a8c5bc45fd8ff61ea42fe8f82983b16842cc80e31bd518163d494348547022c5b68b7b0c0a0a8c60e8dc8a28f160c2d8513b880608e41a08370a1ef1e748a34c1d8e7a27ac5bb8c7d1976160c2c786630f2243fc92c87c715822a2487b8b388c0b022c5b682a301164e546e48b7b169227ac65d8b770f22368c59c42a385463e0c3d487fb0f1e198c045873d0c0a160c973933b0c0e064c537d13f2161181633185fd105e27ac63e8b7b257a21422fed19514dd0a8e151803f0cc618142fe8b7a8c0b160c973933b0c0e13cc39a90b08bfb1cf44178605054627ac63e85fd183a44ec95ecb632573189c5a4524fa38636da60ed2b9007e198c9e2919500e2493c59389af0dce2c4c1988423183917f615194210bfa4e6a18dc6e722860c6c00a469f842a1a7a95cc01d0dca4cc22fec03f0cc64f148ca80710bfa493e2c593a08bfb198c8ca8db5007e4f1403889af0bfa1fd4537c6bd0d86) (ReplayFast.packedGroup 6 0x14449ee51438c6e3a52886d1950c113e8e3f28fa2a20f46548d086069fc7520ca57808e9f5f13e44fb4e398622384621b8ab29b030e7c1178378979704646e24bc9873e50ea515c4f3179517f621a84371c110a065a78da71631022e0458b7884bf1f7421a88808117097c0458281124a3604346868f1c2217f451587b7110e1fbc0b68ab308724bf45e44e1180ca2aca492c7b51249360612f82810116360470885fd14561fbc9ab88809c23022c14087db086622026c0c6d90f9e1e8c93f944f0f0e0a8c1588ab3135f10ec046897b8b1625ea2fed2ab01150a8e36c91428503097c04582810d1a1a3c34282a30f6a217442f8bbd0c8a0b742b68e1110110a8e04582810d0a097c347868d0cc63f8c39e85fd16f620bc4f58c7d054647dc559920d0646215442883e70f1e116422a949f074215b403681ee854720bc4f989ab13d631f490682a28bfb2dec2c186850d1e1a34331882f13d627cc63e89ab0bfa158443b84b125ce18fc4438329081a15b41739443101117f62c191f70546184485885b10bba05140a080f907a7116c22b832908350a8e42a8851237e39843c7855d293d0a0612f8d5f04be1d547f1808b0e7a0a0443f8817103222043f787f50fba1fdc3e787db0e360f4c5bd88810fb61f3c3ee88190546232c8ca85fd05c2455a465c6090d8617de0de819128b90a8e10a8819105e27ac63e88cb0bee0f9c207836b10aa116c30882a30c1117de22c84550742363c304860f033a17da465c82f13d632f463e8e991ffe2d8c465885506ba189c58548cb87ce26bc73043d391962dec38d84b1105e27ac63e8d811b1a42c42d893ef21f606f41e94d818c22190c31f8e4f17fe26be22c945908a9232e31b8c6f21621b0c374c1bd27dd12c611f92e70ac10a065bd808b04be3f8c6c088cb096210dc21a82810b12162c98089ae850317f47d586070ad615a414045fda32a18f431c87b9065232545ff44b19196022c20e825f0eaa1cf42eb84b1086e10d42fe881910363ebc304860727de38e4919823f046e1ba481a816b0026434e27580708dd30d3441789eb18fa215437483e7071237ba7d7c81b10320d3441789eb18fa1844714885507ce1ba41c48fed1bde4c549f78ecb8a3a183a374c82f13d631f44288855059e27a45d28ac118a234d45a486e9164e488c289833707022f4445688cd234d12c639e87551fc620bc4f5841d09623ffc7d793ab1d962c4a7d7c82f086a10dc4f58c7d18a2013c42888550f1e39843ed92451f5e181a258c82f13d631f4628804f0c2238a442888550f1e10dc21a8e610fb64c0c92288170e36090400c84b10c1e3ebe2a38809276a112494c94709cc33fac1f6924c9b031f3c3d18e609197097c7f1858f0b063a5431b864325ce18fc5bd808b04be3f8c44390d30c221d5439e882f13d627cc63e8cbd13562b0442a83e7119608fc38d93cd102e1b7443d82b9283d232e308885507ce214444390d305763ebc1948437086a3a647ff8bff29424c0ca1488170aba151c38d91bf0d4e183c10a866f03a6061c258845d015a0ecc09281d911d2232c44580e70f2e360458a50d38f9e3982765c93d17b633ec40e90d29d2b363485881c727dd398636c93cf0f0e372655f871a951f2ef43de926e87a7051422d406587a63e0c0b6806487a70abc3ee8439151e0f4c3c44d7f869217ea19ec4f9067a3a545d0496789f24b4a19fc7cf0f4a3b2c43d425f84be2de219ecf83228509f60e38f9084bf2db412f808b04fa0cf46b08b770d0a1cf441789eb18fa44343088fab0fea15ac2b492451d762204303843505010cf66b0808b067a10cc12f873d105e27cc4d589e913d6271463e8cbb04fa4e542f08b77067e372433194a716f6259c9538d7f1cfe0cb41a091f30b22276a6e4c87f103239845bd433f8e7a22d443c910c867b358412f873d105e27ac4f4827d272a0cf439e882f13d631f465d873d25ad0cf663e8c5119762b145468a4d16962e045b292cb298a2ca49d7857110a2124c8a8921d0f3a0cf419f425f96da4dac045858304be1a1431b8c6f0c0e44fc6e483d188660f426e4c08b272e37244f5937f16f5398687f87c51101097e3ad936b01164e5c2c1827d272a1cf4195882f13d632ec63e8e61220e097c2198b7b1cfe37b430883e708aa16c41d585dca20f160c2b08611220d097e9cb8b7b01164e5c13e93950e7a20bc4f58cbb1cc231f4195936b0f2239fc6f6861107ce4dfc346868f242210d4957825ea6ff31f473f86110b0643fc3e28ebb1f214dae13e8b76a4570e645304fb3802a005c4d649679cfe35fc6f68791254e00a428883e7031e0b2c1ee8db7051e259c3b8922b0ee517ee2fd8fb2a5af443496b8b7b1afe12645a452cba74a2e02886ce7f169e2cfc24c944ca20f39fc5bd4e118fba2aca5ffd45d002e3842140ce3909fd09f604587cf05022ffc3fe87a51f061e9c13e84330abe4bf440d82f6862707ac361427d81163aec3c7873d220e1a348869211086a21f440c882f13d631f413e83e710a62dea13ec45508b24e040c8827d0c1a1df41895211a4223822957c583240e16d42ee875b03ce48be1d5845aa42349347f5897f189d44360ce81a308ba11641c48435213e49349008e08a20f3aec39e924510f6220421a882f13d631f48838ba1249a427c6278e08a20f065c30784f91c12)) (q (ReplayFast.packedGroup 6 0x410c48b8919134e28345008c5d0c52358443c906316f55386346868f29ba2aca706c4351c19537e6d38aeca9bb209421a933ea9b7004c00b94da936b004c00b80151369536e00a801ea9b30b7440454d580222de2a65c32b2983013414654af93922452314c0e30c52166aa44c0e30b3549c62b9927091571f244554bc7865e2f1a611c7451845521634d8dda90b7216c7a652c3881e4b0a2f9c5730be511ae19a846a9af334147878cea9aef35dc6bc8c60a6ff1f7c412887b0d0a1b7c344887d039e2aac8678aaf06121e349e7851f2355418e79a9062a4e3009493845639e6a158a98ec38d2639498e79a92628963160c258472782ea1c9a790d2591e414c6e9bf91dc9b7f00ac6df4f4b81423d2a7e4c42f1f911c961a08724877b0d1c1de4dd38c72374a705c6e31c1532ce3a28cb290b7216c98d52c380d64b0a8e8c34123a10cf6346833ca47b10bc91e46ad80de1ab2504c06f1411516e2d7945aa69700749a552ad803a4ab2062c331018911ae2bb846a939f0c944e754838f7a4642a38c331290951160e7944480d320a4034528d8b064a328a5c829229531961cc8c649fb31b9c7ec47c18dba1f029d7c55509814c961a19324a34b025c8d244e78a0a139a947c5af251d497e414925e9a631b5c698519f8682467a921c477248500ae172802aa62b06a40af42a38f460a8a943c0b1053949860708d9ca21b4e544b94bfb901a3e542b640119ac2004215bc8dd02bd004600886e9056e0e8c5fd91dd1852205c40c881b221a4c4c31c86072832147c38a510d86e20dcc11f8101221937e62be8df8a13f08dc9434bfb8dd2004415b83a31eae30a498a881717f6221c33089b98a4e1c5215bc6e90bc23a644dc869b23ba0adc5968a55159a2d3c58c8aeb071a044ca388b8928ea411c5e3893107d20fac6288da72916144431a42b7964e1ba48ee82b716fa3a645a48b1315ca0fb42118bc781c20e345e342b7a3ba3a6441282b724c2097c4229303002a004c73080170712427c929801f275e26d24dcc9b916f551c6412903f260617f24dcce9900221bac3749471164e2d249068b6316fa19b44dc547d926222daa38c825207e097c4229303086e0e241d78e61002e427c00a801324a640d4007801ea8b31754a2c545d8baa0ea4425510b8db21e8c38a87172832442aa2cc3b11095513e3dc8714a89b08541bc54498db21e8c38a8717283208fc11b9280a88708dc603543ba9222afc3c55429833a0742008c01116f547762ea904880cf0cdc1f6838d23b90046033838916920e8c1d683af1d32507c5928b1115c62cdc08983ed0021507e5898afd15ca507459c406780ce2c9aa0ec5711c730e5c7da48bd86560a2c146820125c6091c22e82e31eb5019e03386e9109638e42ea804d27de2bf45a48b6d16722df43a18423093222f29f7c32b05160a341008263061e0c3440586bb08b538e641282b72606097c708406780ce20945f7903f260638e29eec2e100e1019e5b180670dd24c545938b7b16922df45b6920d162651249cd83310ae20cac90e902b141a2a7a98ac6e918520e8c40c884b0c12181c2ec9315262613cc28f851909d6200c40683050fd90406061819302014c566f7814127de071c22b4bdd865a204c5ee83729c0f0cdc70340678c22019c1c483a3075a4c52033c6e900ce0cac239941f0cc111ce29593dc80cf51243748845103620642398bfb0cc214ac28e85230c1e200c40683050fda02549f781770032019a239c6e908e60cac1d6941d283f068c0ce845ca83b3e0c33093dd8a46203298ac3af1d324c540d893c7160e395462b8ad8a62b06c458f447388e65122650cca1029111ce37483a308e6212a5fdc40f034237ba239c6e91852206c40b83a31c5218442ec931500da1e9c28e8a2b25021e2c3e2801917f611cc1f38b2716f6361c5be53d3893245ea374cd610dd14f36261855aa75f044c0085399861a098a140c28115d54e162c186370b9e16c29c0d3132966115a883c49916813ece036806f09e618e488394c09d2b004c7d946e981161d4c3ac804f1d2a345c5938afd16fa4e04374939b03624824a478423066e2b9450783911266479a9c0c08b0ea62db459c8b4909323a5468b8b7d0eb22bf4593873d2702108c9bf88bd964e0cdc5728391022622f48f3538196f63a545a4808b16722d8c68b8b7d0ea62db424c939b145e51f44be520981f60ea42e99208a6ff1d6402783af03da17540a886c52532072ca65536b83da17540a892990396115a34fc49919c20cb44ed89b712fa303c34f859c99c312641b9837101aa0854670527f941a34b274ace9501161d4c9ca87590e7a49fc5938afd16da2a245608b6316fa2ddc59c8b7b2736523c19b8a0f141a245c4dd8c7d0af615f49538dfb22a2377a96bc499273149fe04587530e7a49fc374c5830c6e31bc2e793b10dd216d2969c423163d3a560458825207e4c0c43d87dd0fde00fc96985831d2a18fc321843717fd4b4e04587530e7a49fe9ca8b2716ee49fc5bd52af85b60b8422c52ab902e21ea694cd291c1d450e8a18880a4ff2db45a48b390f22126419b93daa4df15ac989524587162c5a5d5c0e31755475e08b80db23ad48ce21a84371ff1398e3138e628f831f0411a871aa42308fc38d51f797a22b9a8dfcb1f278e166a8d3c095003613d40bb860ea2af) (q (ReplayFast.packedGroup 6 0x46c0818431085e2a4c08d8753156615a4341847b0aa6231c7ca87b9110e46540f58eda88f715a4341880b065211248ca86c2820711ec081811b020e024ca7188bc82070c8c08d87530206337c18592fd23c20f740f5881b110e3d6c421447b823649b492887c52216041c0278b7b08f60474a8f95210ad2154c3e892d70fde1fdc01f93c325fa116422a81eb071201c47978f93051e2d249ca8d55138e4f8c3b84f939f261ab29f1c79116d94b5e08d926d24a2442c083804f08f60474a8f95210fa24e542a9856916f61f144638f950f1e4f8c22a83891e5e4b5c4e38771051e0f74410881b0c0e374c42152d7969235565b68d5525ae2ce2797cf2f16dd4f8e9f1844d0056533c422510b82361d4c8ee804d27de442c3f685690d06154c4638cdf1f2a4bf4a0fcf51110d231e19491950d86181c22888c6a4a3046c0818a93820e013c23d88bd9692507c5b6447ba6361a1c892411d8d061a1ca9041078eb222f4a2c804c8207046c3a991dd009a4fbc88581030ad64bf408e8805020e0ca44f78a93048104762b592fd0f72221c3ff919503d605b490381a4820f1d4c77a847b0e2d040e405880306521edc443919525fa07ac0b681a50d861b1c22b8481020604749288683020d4fbe1d693ef1ed954ae6aa8b6caa5321bca93cd1910a5549640d8817055e33b296bc9bb25ae2db2a91c9bf18ba38caa90d25327f23a544da94db283a3faaa8fc09529e61fb2a8ec2e3048d546e8ca91faa4f7206493d8608aa330cbc5895517803a4082155cbd505560a848fd808e88f711ec2555299a3ba0ebc0f685d525321d5c0275515833211729b5c3af26d5544e36c82a90f5a1e2aa88d44f0e2a147c03849e5865e2792a87d195261953cea79817312f60db404654f381260254a79550582020dda083c34902ea004c0699421033e041aa80ca4d151a2b145db54f9948a2a1455e8bb69d430eb475054d3812a024c0b9808d01a20ad428e827e90b7216c133405f8dba017aa10d42107c5531e4098e38a87f1e4458a543990aa214c96587912705443e1a3910ea63b038409c523d91e208a2749c60f1d26182290ec04701c23752906c23b0e2d12ce29484b2a3e3534ca6350a1aa02517a463c8191089046e4168d5b0236231c1a08f2907f64284219950927760f72850c8c7074620b46ad834107f60dcc06a8d6116922d8c5be8b7b241a4e6c7078bc118a210744d391f108ad27f64fe93ba918f20b46ad88c7104a537498194f71565231e08d8d61118e4e545a48b6316262db45bb8b7b0f220cbc73148c7823635843ae8a8915822d245b18b1316da2df45bd920d0ae20cbc90e89311316269c50688c705f238047b98cd506f642826f8cb051be22bb28b4c32f0ae2177c4c58cbd2639046e4168d5b1abe45a479483fb074608dc11f8753010e3d5c40b923d02361c94a8281750f6e35f438a8803094a02443f6411b8ea608fc11b82a329f61e8c243943f26e6200c3e294f92872543c7008a0f130228bc00f811b29b5543e4ef811b238950e64ec811b287153e64f0811b1c112f06313866d10de2f0470753a189f2364c30651699abe20b46ad875322d2209421993a129ba53e47ab930310fe53dc1d786631c1247149298627179945a66af950f16922d8c2b886eb16f6189c5248a8915822c4c5be8b7727360cbc2a28e011e2e1f1c3e488ab117228044c08917215a43448b4503ba076210aa87c7530db20a8c3d1910b0ea60caca86ca3f1019542e3e29290a87f1294a1f93d6aa13209471151bb86762232393c1192151046e0ba858b0682025408d872706de48ec46c91ba8e4f05d42c580d31f9e1c9a08dc0ed0236034a8ddc1750b160d04986897b0c1e0f2c27991baaa0f01ac11f8c08aa0b4a24038816d0e494a2e1a0928925160dcc11f80f700e1540e38d803f0e2d54062ff83e0a9ff475415a54fd822e0752a7cc82529f153ee3a99116a9f309549818feb29ef1a3ca7ac43b10fd4e86412825526064e84a6d868f207d531ea63885c935f10ec0b9836d01261a3c4d794f389f603429d0c43927412a3e5478266a9e321bc435841d0f8a3882958c6e525612eae5d5835ca8930cbc72b4e4f80221a1c34183a30d0a1d4c42594490d621abc727832308b60c444054e4f8fda10f4727503180221a1c34186850746198c5a48ab316fa15c4a789395206153c619187d3278a117498992f50a4953b6989845ca9c33e0c4044d5b9ab62de2816c337205934e63138c5118fa34e45175381a7024c0c7799233267d4e0643f9303246534166828bbd19d5445e36c91169ab7004433193810d92203c4088d5b16c62d2443c8b7b29c22df4a768c5118fa48745178df316da121c3c794ef8ea61c52a76ca0d291d3da60898f68a70300443318b490ae253845be9031964e40c4a474e4f8ea60e8c614880310361edc9c0888697bb314463e89731c9e2f72a6ac3230f461f4c402512583da0ebc2ea92989b73535489286870cc636e46b08b7a9b732d2459383ed29c636e457254eb95a6210aa71d1dd03da0ebc2ea8759009e4a6245ec3ad117a3db2892d4d529c6356c5a48b63164e203c331887916f644946fa8a01167226046878a2f098e170aa74c3af1089539e55f87869ab7357c6ad9394a9cb202c776ceed1009538ea6a866315122d8c5a48a49164e15c419894e116fa) (ReplayFast.packedGroup 6 0x18441948b7b17f61e3c443896710a13bfe99e827d0c7e4b9c6bf80650866022c194888110fe1f6c40d856d09a620326a8c04d050d09f6032933d01163bfc2c18d7f0c12181c9bc80c904fa516c64494a31aa216d4222832b08921774a15c04f029109f62c18d7f0c124cf42b0827d28134e5c2c1860911021f6c2fb8f91216216c40b390fb028a0f4a9bcc0650b0635fc1e88608a17f1b7411a87169dff35fc12f431d863a547a767c0fb06f135fe032933d01161a14347868d15661f7419194e4995f2c4c1f68b7a92ff2dcc58c8dc1160505c60b88e9280cb01943ef882910f601943ef86df24be2e624b3ca01195a20bc419870d98321cfca3044b18e1a00fa032ced100ca1d1c25840658faa1a3c346806524be4ba2032d397267a20a4346868f195e1cf4032861124be3bcca69897e80cb1d3c9cb88290d1a1a3c657868500ca4cf42c1925f1de6534c0098e0912ce158485f4967807e4d648f48176896320a4346868f195e1b5c25884a729fd0476a158b2280cb20a408e86df0fbe01945cc896726a610ec5574b9990521a343478aae823b20a408e91fe93671b845cc8016823b04743a3873d10524cf4346868f195e26cc30886411d9e35fc779897f80263a5470489d312fe39fa6bfc4391afe023a4d9c8290d1e1a346578685023a1d3c3a387d5267a160c1338ecf09823c047798013154e2abc74a93f91c12274ca1993790f2237042b089b29d9f51146424e419d9e16c245ec6d7094e017ca968822823b20a42c18eff14221f54441843b25d2047445e860717aa390245ed2e90b064b9ca04809102ea183c2a3854f0cb60974193880705ca22f208ec8290dc20472720c8291c8154b61a48e4e9c83040c3718e4098a707846294eff90521a3434787d51dfd547e2b68806aa372dfc5b887911709301639f874115e512c6342868f0d1a20a499e86d7289e1c64a7f811b09620904a698c0504b24d12a7fc68d0d1e4a62a7dc2590cb53bfe77f92e8a9c7209429c54df8faa2fbaa69c68d0d1e005aa67c1f1175951662c1868d0fca13e44b3860f0dca52f29f7c013002e00f21a5c01b003a0d2c7d84b8b81de16da4d0c5d30b064a5407d83a91342174c1d48b8b007e21226ffca0118fa343c6ff8feea7d744fc3c48ac3a27e2b0c3c653e38f1e4ce29bccac3007d4dd63468ccea67b4cf4412930329ba4dae5598f278e9a3c9a99ec68f086e40fa932c7e324c94a66260811aa34f1f8c3c6514b8c1e181c0cb91a6a0a30044413804129ee010400888270e9a09549818f278faa4ba2657c01d002a13043f58cae942310e48a5411d8fd212fc398404180221d34413905100221d3479386d70082209c42185d51d4230a494c811c8eeb28443ba4f2780223c9c020868720a54b5e049808d069240c2829c74d20a53c9e008882700821d3491d869724764a6400a8f26a5331f641918d6d0a4a1acc8f04e819d0221aa933c25d28013d6e5f58f5aa4a31e3c84b523b8aaa15643985031a9fe0f92793c687275a004c7274c71860a0c043994bf18d5e210a463c30706161cca020c011104e01047d688c7103a1b8437186df0dae1d3442185d51d4230a46388bf1011e0234a904c7181221f5c23d897a918f0104008882718e21d343eb85690206231c4054ecb962222dc5714e9b963622dc5764e7b8932369c56d4d538932088c5794ca1a9be2d42638c011104e1d34638801d068e35ec00a8173108a130439b820907c610fc1f24c7180220104650874d104e299c5f88e4f18e2546c31c92fd065239ec00b84311aa63c9a73dc74d104e0c746b686b5108532863a688270f9a35ac547951b09812a3e15487a90f0d27669539030808300443a68a8f13b2207437186df008205d45ea8bf10c1e38a404b84eb1cf52fc60ba8bf117a92766008874d13b2209c7658019003a0d1c74d80950fae4864398825704020824994804f02463ca44058449088a110442583e319421762765c0110e9a209c5338e9b0fae040c398860f097e52f274dc9d90022209c3a6843113bd39ee33082b5034648ea5f8cecb1d35299e2c4858b1c9d277e08d8aab17e21cca4ecca8f12f600443a688270082299c3eb92190e6212fc2a480911e8a202c225884480831b8437186d7157627644ef801f0082010c4f089ad0c4e19b432d87c51cf5299e547897b00221d344138a67068e35ec00a817307be21141d7844d24cd299e547897b00221d344138a671c9e16246388e2929a6005c19187d929c9393e02080430e6d31c6303860902e6046c23e804294cf25eca798e4f0f9a3e0c5578a6702da4fac6384b99897e2e62885c9e515c142861a38bf6a06342ec59d4f93865e2c427adcb5116822c6c5828aed1c722dd2727c97b29e63d5400b8015008636e699e949a97cf191497d8bbd0c8e2e8c15490a08f671ecc41093750f6213cc43193790c151ece41193c117ce1ecc4314c81968e2dd49c3911c82371cdc6f287308207154c2a787308023046c0818685002220948ff4a93952632026aac75928b12a4e0378639261922f616c923a8207046c41681031b722c4c72790308207046c08183411e520fec1d18373117a2a4c026810107c64eec3ac93ee952747749b58759009d22f61d188bd08620fec7948087253208dc11f881902024654392860d283253ea45ec3fb173e115c0f681008207)))) (q (q (ReplayFast.packedGroup 6 0xcfe104825c85ef25ec5cc868d00ca0bdc8f889af0fca13e46018d9327ea183c714816d02ea01c44ee86e514550bde219897b17ce205c40c881b067e1f947d18ba1005628ac17b433f97ce0cfc346897b00ca2e643e794f31c12206c40c881719da0aa498690ef145619825f3c68d12f61f3c44147b397ce1eca19fc97b0d1a0cfa4bdc0650d1a25ec6528ed11ab532964bd8b990d1a10cc9c0881911021f6c9848ff892f74904346897b0dd235845cc8c4b0ae22dec6828b771a8e32944194e078402098a652cb63164e32941c98b1313fa2bf26a3c9eb13d227cc6288c7d16c6342c4d58c970c4e071451b88550c4e15c4593831d25d227f46a34d05a72a2c9c7038fd2989701945a449fd86560e7c625909f04c525ee032868d1ac249045a4843312f62e649ab9377011621fc440881710321f6c70d89fd1a0a1c524fec43311021f1443f881b1032019472083fb173e0f740b689fd2721386e0328c890c1e181c0b68e1a9c83189c2b893951c8227ac6288e0f18fa25cc9c4885506a22c529c4c97321fe3e4a9bbc43317321a3443f888110321f6c98491c4a6af10cc5cc868d10fe220440c87db1c124c260b9927b1d2613bc30752e9866e20cc97689eb13d21b443698c7d174a342c42a885122a219bc1f787971f2149d636590ab871e42aa7c8c8ad1b6e22347c88117236d49365d8888d1b6e238414983e902be0f12920c68d1da145e63718a18a2ef1cfc59f516585aa0ad28a1c23d074a0dc2855c32f25d928de01d8037146d3e467778bb1022e14fa793c013002e00549268e951fd615c47c889d29de712646954d5f967a12645b84b9b968a2e6c5b04a1f8dae287a6a3c39315f9341644387b702da49ea5ccc68d04bd2496604823b00e119be33792408d1f1b2c774468d80ca1a343479143124a3c9c008411b8e921b5c08d4925a2861a343478ab322863bcc032868d0d1e536c00a94d30026010c5538c1f124a38243ea89b517324ba439e86d71d2a12646a34925a9a61a3c3468013002a2a9c0218c1f13a63bcc492924d066e0054009806529b6357c1e48e951fd61b2c1c792ec924b1a3c34694d3154e00540098043183e0194a6d8d050faa24944da92e91d2a126439e874f107914ce313857113d627a44f98cad18a2342c4d58ed51c1e4474854915b0d421a8c29990aaa28701948a1925f0021450e21a868d00ca497c8a18d5b0fba0c8c04593810a4a201440d92fd09a6535ca125143a4be10d43318d610fba0c8c0458525100a202c3c7855d22960e248a18832a297115422d92fd26260b940cd841aa2872dec5b189eb13e631f44d588530d4a41761f3905ca15706ac0938d9ea13b2ce47f1c73f16d93f4e5bb8b6316f64adc5b64fb397da2ba27c8c6cb27c93d8619488049cd74bc44184e419d9a20ca6fecaa522ca2a826dacaab22ee1cea6bfcaeb16320e6c6fe4caf812a13e47214c6f96f62c4c9008b2691970e3c1ca8ad682ef01b4277808d02ed142e11b9274867b205c43f431d995e2c9a18dc5110a161a82151cb2d27ca2c6213ecb810d962dca032c06504fa1f3c720831b1afe4cf42c1863718de3ecc5d08db5119621ec8a18ff9102e51ac3d18fe280cb09f43e780651afe3904374831d0db21e8c1518a3f0f0e0bfe38b880705fe2afa18ec27d1afe1f3c72080650dd2160c18e809526ae232a18ed33d063609f46bf87cf1c82019437485831cd6190c973863f1f060c7419e881727010c7618e8ff89cd709f46bf8e411f2135be21a87e7110126be4d78ff8863735fc13e8065267a160c18d863718de2e846da860709e61f3c04588cb10f6205c50e8f910f463f8c8bc4a1d951e4c3a18dcd7f04fa019499e87cf0116390418d8e6b143a1b643d182a3222e541c65c87170f0e35bc99d8fe3157d39ae2c180951196190c973863f1f0642ac2b6880705a60b7416d8baf1cd6023250ec31b1c8209f43e78d7f1f22190c9738f8326ee42ac2c1809709f2452c04887891fa603d455f8a1c919736d4303860909e6059c7c1946c863709f43e78065267a022c7209389063602549848d7f067e160c59c8b13164e32bc5b6909d0e7e2bf44178f6113d6071c63e8883102e232a9c4c6d90f460a8c51f87170f0e201c55f832113dd4dde7208065267a022c13e8d7f0f9e3e449abc6430c7e3e0c2b688029f23160c6da946b1f210c6e984933d04fa35fc72080650b062ce45898b2716da1cfc41789eb18fa37d462786110f1e2e846da8ab328d60c6a984c27d1afe0cfc0328b7aa2f3539c38b4f618b06183c99d8f610f520c9c4034e4180ca09f46bf87cf261e3904547881726ae220a77fc6d9289d39063f284f9180651625ffc58326121822465cc4f1bea1e3c30887851b6a1824279946c8bef52c41e243d1a27e12b43c485210bed0c6e18d83d1011d17de17f880687a3160c72090b084fb09f42c18d7f0c6e181c6378065267a022c12f83d117fe1f6c9bb85f711963e442b587f902ce10dc0388459081a50225ffc5830c6e181c8a1888108f632224b3c5d122f109f699e827d00ca2de213ec96704fa18fc98986411dfe01946bf86e925ce190c308858304be0ca45fd878f05c64f84a2287db17fe10dc22a8389271220caa22c80b29ca3aec2a38e42a6f30c9c11c828c9c5b1574716496784fa190477f80651afe1ba431f92e70c86) (ReplayFast.packedGroup 6 0x2e944fe8c4513a60cbc4f589b1071e004c00a80171322252c019846b07060dfc08b8429172a222436989730b7a21aa235c9e9174a27f462289d3065e27ac4d889f5071e206c0098015002e26444a5803312d2203c3698a3b172a222408b8dc5208e10744cd903102aa22cc23580d501ae007c929886b0cee19b44cb91c50ba245ca51dcc451f3525a64d889730af225a45ca8429236e16f443849b18af61b444b9496992d227144b98dc30afa07e444449a39c021f143368f7310ce004c00a80171322252c0198043154e20b4415865b0e7a20bc96089e9003e2e9468593b324a6177c08983951fde204c2bd857d070615045ca88951112256c12784bd134626c43a58e949363005400b801313460d6c54f8ab286b71cfc41789eb18fa314465d869b0026005400b801f206a126442a8eb30b420f9c06a907b042a0d6c9af8fea8d2f26d439f882f13d6314400b801500261a5c51d801e8d2f26d4433869b0d2e26c254fc8670d36004c00b801500862a9c34b8e010f8a196c3a789b527f226c67008cd505f619b454f89f3135627c469d890513d631f4656884d0026005400b8991129600cc7dc8f730726266c95b82bb23861e741108feb1f3a214475f82c719d226c295bd05f1daa453487990751ddd2a7e0098017002a010c553882f0e7a2acc54f865aa2571a6c0098015002e26444a5803327de2a9c00f9035225621bc7b98429256e20cc1c4839315664da69ad89a2a56f27ac4f98cad18fa26ac76a8df310aa0be49b4512b802e00540098a0f141a32b463e882f256e44ac4e94e079c0e0a32a3fc1a30cbd51b629085270d8551665a8862717113bb66b68c710fb23bb2795c41d1e5549c6938886aa3f3209c36b91f9202d49a640d8817073e4b6a89dc81b103203f4934510788223aaa3cfc585094e16e4015871a8be71d0441a8be3254d127e1cf913a89172ad40328ad0816731f462885730b1a21442cc82cf0316144c6db889300ba233c4ab89cd091602cc072835128b2441c4b940b3801202cc24f448b98a215cc2cc851312e21264245879f28b2039405980b112e61d942f9545998a2166428990d121de2ec2a22c4b1270950960e68150a3bf2e4484a51cda39a477aa04c5cf22e54fd63c78f3ea7c30f9c74053cb9d522b8a8fdc29707812a8e551898a9fcf3f9c5c44bd5903a16242c58e4f04ae41024d8c61115d6185c56f91fb17aa26c29c8c6e108ea480a9c4c57116894e063368cd5185a44725f5cbeb00ca3c8a9bbc25d0cb53f2e7e58b88a6eb2d545ae879116b14d5e265859d267b2cfc24c8b72a61b1d346144f238ae23c8a6b6cc711ad94c263a69303904e30a281ed03d13514ba641389dd0fae046a972c85110aa14240c092eea4f751fc0384b8b8ba6161c5c5524184960752917c201208104a619789b713822e9444f892d03aa09cc09483609c5738ac5ae8b690c262d3a8f8c38f065e1cfc9355107a2ce1b443cf50efa3820ccc3cf90d38da625ca7bbcb2f16462c1c7bb8ad89fa707343494fa396a22fac2ce4f1b903e20842424eeb886e115a349c69300ca1a5a75dc52b0cb1273e4e78070863f096418f828a9d274c4c9a380709c870c3c2924e418036048a714c1cb0879386e1cd833501ae0d82708ccbb254e087439c8c7d0d9639fc6f69157069e0fd44b988ad20d643f26c9c54d0ab21b126b7c3a31fe1357e07e83a90ba64b940a943059ab6025c1828a3f1005356e7ca950c8cd70b8c03844bb84a623e447e8889010a15ec33584bb0b85031659580c5162d349628e80709a0b092c32d4caf97d619ba5f3c1ad03560e02250c31b09412f2e31d8eea93fb10ac5e5468596a2441c5ba40ab9abe2d32032d33d015601943428caf012e1f944fe8be6995f02ac0328685135e35bc3e78ebb156529de3d48a77100931be547950e85bf0b7c1728458989708fc38b49fd89f21f9403286851806364ca87860f27e252f2346c15f053912063a591ce815702ac6828b7881571a34032868501564dd43748d24815732bc05589d300ca48e44148b7681571a346828caf090201946ad8819102e312c0328e1103ca10dc05583890726116c1958afc81572134708843700ca2c9c19b85710d0a1ba441992ed13d627a49ca8c7d197a27f457e80ab2a0e465430386091912059ca8840ab95122b04524884d18de2c4c18e8797253e02aa4fec32b13fa0bdc589831d13ca2b92708c0650d0a005c00a81769ab748e45594d4787f64e448b283dc8d1b34146a38caf1a0a1a345594d4780ca1a140458d258ad24c0c3ed88031016206416f91950d86181c304819121a534763cb87991159274e00b8013002a274a055c33127ca0d7c06d80aa890312046828b7a8d1b0194342843b02e653dc93d88190c721822240c4810d1a32bc0328d0524262aca682c0650d0a3b42240c0650d0a1a3443f863b038e4f2c5f4848099db25cc692837e995f0194342825e8fd720a43f5887a8d1b206403286850c763c6a17bc1e1245d019603282f700221a34a6f4ca588fa13020bbc0131d26390c009817709fd2eae0b98e9297331ee440349dd8dae1d1c398497b98a232f45d5859885ef27744bd868d17320bdc3f28be790f613e440b88191f5e1e34657801905652e860af81f5078928ae21b94aa93bb2e644ee8e110d1a52ac4bd49dd92f61a344d7c8291a39)) (q (ReplayFast.packedGroup 6 0x5c00a80131322252c01988690a8637145ca81170b7a25cc84188b28d2f05dc0208ff9153e27a46228ab3002a005c009869710da21bc3e286630cda291c8e289970daa274c37a8abb155d1bd640b881918dd1b560208ff90792382454f89e9188a1a5c4378ab310da1f143408015002e004c0218aa70cb61cf40bb83b513d631f465d803d27f2264401985b312861d1c4d68ded1cfe4a9c0c7822107ed1a5e0bb8feb07f6005c8cf80411ff20f247048a9f13d231144f58ab3002a004c20e84290d2e1f1443586630dea205c40c89a30e420f748e29247132e1ecc4e982b52a0e1b523d9c2a92a1d1bd61e48e0900823fe454f89e9188a1a5c3e2886b0cc610740bb8ab30f9a1f140098015002e0ed40208ff9153e27ac63e8cbb156600f49fc80431322252c4e986f524061cf43a389ad136a37b473f92a70d9637ec0c78221247d1bd64e980411ff22a7c4f58ab3002e0054009881d0dae25a436ad0ff13591a5e0098feb002a005c20e817707f6467c1da80411ff20f247048a9f13d631f465d8ab3008626444a58aa70cb61cf434b8aaf269a1b2455d86df135a0f7415a8ded1cfe0aec0c79157247d1a5e5598015002e004c0218aa70cb63fac20e842902ee0fec8cf80411ff20f247048a9f13d2342c622881913462e7c1ee91c50d2e25a415a896302da01bc169803f1a8e13fc31b85b127be181a34bcab3002a005c0098043154e196c8cf8feb05521a5c1df817914b601b408991c724a51a5e97a93d682ef005c00a80131336108c00b8013002a266c0208ff9153e27a45d28c45156600f49fc8043132200cc436886f0f8a198c33b8681132e1a5ca4d881902ee1d741c983371eea4be234bcab3002e005440e86df02ed0f2601e93f900823fe400b801500260f247f588c313d2311434b86d5173a266a36ac013002e00541e48feb007a4fe436a89ad00823fe43a08ab30dea2aec4e98697118627a4622886710da21ac20e8663144601047fc901f0f663ccc8e24a238cc6206440d901f260a4f047fe483d86c20d740c582cf14451b5637a89d3002600f400b80150792219c36a81b121791bd634b803d27f201047fc8013002e00541e48feb118627a4622886d10d6108c4cd84010dea3a546bb936a8deb00f49fc80411ff2004c00b801507923fac36586f51b811a5e0098017002a0f24559803d0082010c55387c50cb61cf434b8747136a26b441e84991906007a34bc7c500823fe40098017002a0f247f58ab300861b7ca4d901f0d2e22ca88ac31b0b3142f64cd84011f4d3cce79983be9f5b00f49fc804107263fe23d5c7ab0db244527a0cc51217a25ca624c21d20d625ca4b4c017002a004c7f5919f206205e403584051e810d6e0208ff918922a7a01ec03d238a25a499b866d002e005400993691f5a266c78489ad069a467c1fd835b007a47140208ff912d24cdc1e48e09153e27a4622839f10de44ac20e8ff103de22fa7d6c0411ff200f48e28969266e4d7c54f435b807a47140208ff912d24cdc0098017002a2a7c4f48c451f5a4da44da8013002e00541e48e09007a47140208ff91e123afc1ad89aca6d301047fc8feb071e4da29b5c66d23894da69b4803d238a25a499b80411f123fe29b4c015002e004c0218aa70f8a3c9c559535fa00a27a27d6cd2d13353b6617c8e619b3e1a8a5e5c6130ae6315a4b4c03d15660cac3a787d529c900f601e874f156500f601e9337154e005400b801300862acc3ea865a807b1a6c0208ff9002a005c0098043154e26d45598969132e3b644f589e9188a2f2c7048fad0cc600f43a586d70cb61cdc3e28819103649a44368b9d1fd610744cd8a9308d500f60208ff9197a005400b80130086264401e894b00662a9c4d6873f0e9e0cac9ad90e91cc20e7c4e98e111fd543a63a790e89f5b31140098015002e010c553886b0f8a3c9e3a7865a9797005c00a80130792407c5e58fad1aee3c9c00f4ed980822a7c7fc49698cee15e40208ff9002a005c00980431322252c0198aa7153e27ac4f48c451a163274523886b14b606dc3e282fb0cb62e543a589691359398600b8015002600f4553828b050e0e241cf83ab042a3fac929832f1cbd358652d86771db101069b58aa7002e0054009803d18d601047f59309156531ae3ac8c6a80834cdc00a80170026010c6b08e6100820efc9af8e9525d22aca9afc9b5002a005c009801f0ae60cbc1a68043007a1bac24c9521224a4714309917b0d962acc4e992c1904e1d346b54e61a80639828aec71f03a9398673091c50b9e331c5594e61936a004c00a801727f2010c5538ab325d21d3432d8d6b135a1f144e982230e86320c70493d91c0135869fc838b065e0d3499b8015002e004c4cd842322ba500c8229253116e044c4988937197a246c52d89971ac23824730835f01aa5024a2a515da806005400b8013003e4fe41c5832f069a010c55992e90e9a35ac4d6884504460ebc9298e5f1e4e248a81ac64b1a6507a607c81e902952a7e4198ab30712005c00a8013007a2a9c1c993689477477487d83a3109525a608b837d22b91a5e4168867238a004c00b801500862a9c415865b071e20cc4f48c450e9e1cf400b801500264fe4111869723fa27841f38fa69167005c009801510ce20b441587c500862a9c32d87471d2911ae4f48c4508d619fc435446b93d2) (q (ReplayFast.packedGroup 6 0x1c28cfc0fd22d719342da512ba4ce004a87fc573205942f6171824286df1d2c1b74f0d90423c323bbc6df0a3e46ac3bb50378cce2d127fcd25914893fae40d83709f7b10c41ee47e38fc21f8c009427b8e6209ec39d4309a3960c247c7c4310025353e6a78411073e0cac66e8c75033a51e26a7c411073e353c208839f1f1e33ac2958fad9d26067463a4f8f811e4cbc6754d4f868a353c1b880f105c601c42958cea9e6727a46228d0b10de108ca054e4f8b161624046472da53620ca1b7c6d725b5023e3968b970a5214ac1b7839f011e36e612b822f1a871d3c195828486df03d42c385b8811f023c396839f011a161479980fb06de01343a7920e811f1cb45cb85290a3e0e7c1b9837101ea08bc04686e10b0a12146a1872310450236046808e9a871cb42c28b970a520e7c8f5851f0dc214ac2d88485009a0c7c25f8d43002536d647381da9a874c2479c85dc972f0e7c7f8931324f51cb61cf881f10360d0c1a2874f1c9e1cb46418b97094e14a48f48e9301f60da46dc4b978e9e20841cf832b172e14ac2dc80fb06d253025cbcc830e9e1cb45cb91e9073e3a4c03880fb012301349bc408f8122023c009472d9b6a0da41a1881b01fa03ec07a86df073e393c6dc872d1a851dde3bb87309b7314a46a1c071009a350a396c81b0dbe4994410851f24b61214396804d051136d636f874f1b723ccc40d926525c236d2799c39f06e62f2401585290b7136e640c88210b0e1614a49822f1c9d36d65e487cd24b5077e36f8b870f9a077c5b58db90f1e1e8c3d287a71f062e247c78b2f1f5a3ccc4f58c7d1e7e313c429885116be2c6c1f39459065631d41cf84551fe221dc0ee941b103636d27d6c39527fe2bb40f3931318e93e3e6dc87a316ea077c5c38f8f13362d027c7c74f0f9a0cac40587a517123e0c3c78b6b13d631f479f8b5f02da409c5c48f3f16be3e3c30894590b0618327c7c85117113cce4198b869d2b092c8744e098d0a4e4a6dcc1df06561f343a788070dbe409c3c24ccb8f9a1b7c3d388070a321e12561c1670c19299e5a886850c3a38ca0efc32b03bd1cbe3d3856b1005077e3a787cd170e2014292880b0f1e1e8c3d28f830f5215742b48b751712332c00981df1b72095c5a087a316ea1cfc3d28b890f523e0c3c787cd0dbe2b0c3c6872f1ad6206440d91a116be20bc4f58c7d10a621441f386110c3a2d442dc80fd03262c6c1f1916a8e5f1cbc5334db98e9e1f3436f90e90e6620646dc878c83bf1d3c3e6880b0ad220143c78f830aba1e8c5ba87a51712332c00987a90a4a3a540ef932921d1077e0ef82571c113a563e6874f100a3e0c40585690f1e15743d18b750f4a2e24665801303be1ea4292801d1c11332e5a0873f0dbe096466590e9103212d426093ed08fa20bc5fe89eb13e20abc63e8d3b165e214426a8c4f0c222d4458d80fd0b7138260498e070565299e36f91ab14ce36e2703d2fd086211626dcd1a12355362e3ac85d3009a381c1454d478e9a209ca744c998baa331a637cb4d0c3a2d6a60fc7d90fae004a55dc5db0d812ace36f87d7105226bc2af855128024c2c5fe44718dbe46a20fec93f133228041e183c10bda21640fe84710a120b0c77c4aaf8d962b9c9bf8ae4954f1b7c7eb4a9f901e00ec01b85cc952727a462289eb12e24a8a511c6671ee61bd493145bd988a2e947dc85bd208d27f619c833b111a139480449e18ae6395a4daca47185a296a4d6c91b14b5268e10e8007211e0d740c5903693371cfc41749978c2e203c63e897110a226463b285ec92d319dc7c7494ba5ce51ea459c0370072075237ac86b05f621ba36ac3ab19311a5e219885a88ff2064a2e94c901f65254950446b90ba1c541e4c5271a4d010e29485b0807b126456d40338682101c1f1872500d601bc16c865919dd007e2bc85ee802f16c42da85290e690056820847f0e6d004e0bb933700ca0efc00a80170026010c5598aa7183e20a47d6803d27f201047fc87d5136a2774a198745135a20d44f58c51197a00cc4f083c91fd633ac00686111dee007a1e4c745065e49ac111835d003e0f9c6c5403380823fe401e93f9154e05dc99b8015002e004c0218ab3136a1d147d688290faa27744d6883513d631f465d8aaf103e207460f94330cb601941df89d31322252c01992cd0daa39fc95387911bf637b48e28feb0c22063c30e8215044208647de83e71b6e22b400f848d06ee2ec483594c901aa25cc92980b9196505de0208ff90792382454f89eb197600f49fc869702ee274c37a87b31d2a11ac55986d7002a005c00980430e8e36e23d9c741275111ae020846b1ff11bd60bb89d30d2e01047fc83c91c122a7c4f58cbb156600f49fc8015002e004c0218aa70f8a196c36ac73d0e8e4ea44d645438c5e0d6e3cb885082ef2acc36f81770f9a2aba0bbc0411ff22a7c4f48c450a8621ac331835b083a05dc00b80150026206440d8e01248e471454989968a872acc36f803d27f201047fc869707320f247048a9f13d2342c5d289eb197a31f465d8015002e004c0218991129600cc55387c50cb6526c39e89fd065e3dd42a186d50132470c1118de106c2222c6db88ad21f22e5446691670a8241f47f780e68dab1f1455986df002a005c0098043293601044598ff88a8701047fc8a9f13d22e9401e93f907320cbc7ba89fd13d6) (ReplayFast.packedGroup 6 0x4bfc68886111a66443491a8b489a2311ac329874d065e34446999266a5ff4bfc5be52d3a5a62d4291ac32f13162b045b18afd146e0e2c1bf838114922ce45be866f005a170c128824f022e48d2688c46b0ca61d643a69397065e2ef4800861127a639ec59392671a22148c5be8b49084654541c58afcaa2b3e9c1f3832f0ca61d64027874d0702402c08480d523ce0ebc0a4844f03c253fe9968808a7a71e94933d4ff169140069cb86530e9a1d6423582671e9a18443c787a50ffa3e941c483af24cd39eea7986530e9a24c46288e7b04ce2d2430894e90b3139eea798653126232ac49b891b197a31443a6832f0eb211ac886901f1a663e9c5a48b630c220f9c5608b2715fa434451b862920021664821838b08ce43aa5dec32f272e194c3a6846b104a320c34b8f23177a24c4886901f0f4a1f3c68b8fa710fa4c5c3498551082647b25ded39719063c8c329874d0eb21a5ca6e8825065e53cc39e846b177a107421b80130a5e1f6c5f292130a961544a4194f71cf60e2c5a493d315ed39ee791832f06fe0e045b181191cf62d22a7bc7a523d939ee1979395102a24544ed8b27125a2f4c4be8b77211a400439c8d6704a22bf25ded39719063c8c329874d104a11ac43f887d177a156434987ef0fee1f3c0e1885d272a116c30889db075e25f45a48e7b1c6553ce329874d08d62db29cbc6530e9a4e5c00853bf93163aa25e5d3d317962c3c86493bf16114f4e57f8af915e61b2c9dfc61327a52f2ea0e822317962cd27dacb5516662bdc5868adf283a2d0a772cb07163e2c945788fb5163937c6578833115dd35ce5788743163933b620a8cdc90b724cc9df40d381a60232329c65319ba216c6ae4bbda67e2b4e9b5887e90b7194c56987f310b6209443e84451089216e569832b08d6194c3d287bd1ae62ef47888ad319ba06840ce81970056216c6768ee5103650b2676c61119da4e547918b6d29ee2d22676c32d1d3250841ef83e3088a10c415a884b0032048ca79485b88d6194c3d287bd1ae62ef47888ad30fe6184429c93090712209c7fe8f23088a0ebc42d8e9919da2dd46f88b5099db3a64a8a85df1316264c6288973127243246d392d319d943268648b10aa2b2b645718ae708461b2c3478e531a0b12d4682420d8cb61cc4106825c97df004c34987dd17dd543e21b8458aa1b065c925820f87be083c15a4ad38ca61e942358ad3108a1ef47888d73207553fe9ca8b6d29ef45eca74c4991671499ea95939516da315e48a8bd30dfe315c8f94edd965e0cc458d4df19be22c6a62bcc57162a2bbc58692671611315e62b8aff15aa1b2c76e4c578446315c56f8ae715b6499e365874318153b9642186530f7a3c4423587a51ae62652569c65319ba0684015881b285a3b9440586530f7a3c443d28cdd033a00ac413882515a61fb418884589dcb194c3de8f1108d61e946b9881b19ba06840ce802b0f7615b4a168ad388ba209c58983af104a2b4c41384592836499c5724d27904e5462329cd2710ba217ca7484730c9e19143298523182a200c3e28f23104a3ff441383e70c2211ac7a6832b16fa3a644138b1316922db45608a8915fa2c9c1c5900b084625ec77254f3a8561762a74cc6110bd539e33b8b56a9b719dc5aa4d2790ba217c0d188431a4e01c416e880d0d6a2fea693c845089611ca235c7530f6a349c2358817108a112c42f446b8f6a1d4c23543c987922172693c7b50ea6203469387b50ea6203440b884310ba1ad42398bfa9a4f35f46934301861e0c0440242eb904a0baaa6bc323086a116aa69d10725863372a5ecaff0f222beaa5bc4a70e35134e295802b09a541de83b8f0ea9671f1496f54b183da4c8a83bc41320ed00f601e8adca947192c43253d786864f5a94bc3a5252d526e128826ca92b055c1e14ebb90c23aec42f4f199e3219b40328b1a8e3f044c1c885df0e3e411aa21c01d0dba510aa49c1cf0d2551ee2088cdd0f7a1ff4a8a8c009a232174688885ea8bb1b741204e158dae3852a2ac343068a0232a1acf0f10b9500e0f9822a81e303c4046536b8d124daa9fcc24b266d4fbe2ac8692a3f311d48fc53d98e3e3aa29ebc341068a4a0423b808ca7831b643d1904c8f572fa429387aaa6d71a2c009434986920232668c4c1265233429b4c01d0dc641029a6c5cf29d522f645e902081d304dc09c80af01d14cde90c873720824fb4a8b532f8fea1b1c0e186bca65b1f443e98012a3434684884504b8e92412c618517da2fa2142985c113136914e6413853889232224248888a98d31e943e68c6916f53ea61a083e298d31f3c3e68b7d0f9e1f343d287a30fa61f44009930b18d1394e19b8e5298d307043f987c5083a2db4218845d071231a49968c7507462bf45bc87411f514cb6593878f296d4c2e3e2878f07ce10745bd885313f631144368b7ca60b207497ac7870aa61e2a970c7870f1a147c27e52db90f621f478092cd839e004a951c5c30b92199453d529b81f2068c2da414f8ba60ea407d814ea093174c824527b8cce39f2269c3df09a6065c03850e58b9e47142da90e501e703cc046526780222d245ab804b0c22099c9b24c67865e319a92dccd9183514a636b8d630e2e14a494241efa96607ba50dc5730996166474f80df01b2286a929c2b12869483e30b917d1e7d4716950932ca3531c5c38a823f0952))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b966a38b26977f2c9c984874d177e3b9458f4bbf88d62efa6b9c5cf10852efe5938bbf0dae1d24596954115b254ec58388271d42331c29c8e99163a4cdc57885cf0712511c023824b164637540ea80dd126e246c4d58ea9164201945978f770cda417a5dfd53b160e2cb4aa08ad9177e2c9c4138b250e9a3a844228b1d1ae62bc472a83891d32011ca238cb7049611c4594879122de4ea2aa0cb272a7f209c822553d8e2e46a411f8237154d54ee9848b26a99f1a540464bbf964e2efc58f94cf2a6f173c66354cf977e2c7c5938b2308d64c2459686170c5a18ac59080652a7a3ddc6638b269eef11ac5968b270e9a209c2e98ea11eee2ca46b5953708e13dde56c8b1d15e2011c583838d288e2cbc591866d1d322c9c4138a31155229c4a9d933704963ddc6ff8dd5096a12dc80c80d7299e480aa9dcaf1160e28c45548a71164a39543c886cb1ae654eaa9ece99160e11ac5968b2714622aa453886c90dae1b7c5928f971caa2ca43c88af10716331c2e98b1d1ae6511c56c80472a7737ac95e8cb71b6e093c6fc55398ba6305aa9bc4b504963ddaa9ac20104812efe2c78bbf0d3611ac9d54e759cea27025dfcb2726122efaa99c10d01b214ee2ce853b026934862ea8d20977f2c9c3a68b23177e1754772cb0715b203842b8858f1d32044c583838d163a2c9c4138f9715e23b9402386d727f237525dfcbbf164d54c63a98842aa5f1b6c046552d8b9e3db402781be9093174c4245521843a53cc8e0551f988a3dcaa8eccdf0f6a318484b886504763c3aa8ccc09081e4a5a5f1c73f13362f8c7dd53bd8c62037c6ce4eb1906627ac63e862f277a3ac2a8bc73f254d545651381d8a9ef19cc51386a28167314405984caa9e7203c409907c8923420c37f86fd043a1242a09c1b50376504a503cc4f140e4e3aa6ec1e50d85505619b888d111222e421091faa72317442da912f01dd4b5e2638598a3af03d44114bad804a2eb2094c39102510f463e983d09297160c4a550e5803a4e4274bc32f23ad2a9e07a90e48d2f007434b49b382de4b5a2c4ce4f2829161e3e68aa68b0b16244d941799d2e0d2207ac58502f1023607a808c82d305a4046416382c602320b7c16f011903ae075808c81df03bc04640ed81da02320bac1750119031e063808c82f3161c04640c381860232056c0ad0119006e00d8178823f006c08f4019803205e2091c0190245308e5818c23167d533656e8adf0b1a2baaa58caeb160632cc59f5003873e400a393c6790e4d51ee5ae866516d150961a48d028337066c0c892528ca7194c5a453dd8c3a012a066c0cd023d439632690e48fcf209481f887d0fce4daa53fca7f1f6202329b2d36516914f665c48b2d16061c7c57553d3883a115a9e4d45916d54e5ea3a912ca34346548d04d419472350464b416b82d6023298dc57119393ac62b88eb110650d261a38348a4f7203c42885910df942963a090a4a3d710446a7885ea24b0d842ce8461005d14ce4f48533188a1bd278ec187031e1a8a6afc08f09012e2e30b86650af227ac4f489f3195a31f468589ab1daa215433786150d460fbc4b64345809e168a0dfc3af03da4494a12931a829f03ec1d485d3009e357c742814f037e2e2c0919209068a12a48f593dd06e92e2e0a783a90ba63a140df8b8b02452eee30b927a976f05645db4bad8bde17b40bf84631759102678e840917763c4442e4f1d90c2195478e53778212296a9a4c07f01021f2a730c66d12fa31444c08c45193a269c76a8f170dea398297fcc5921294af619782231c6d4aee2198456a52b174c4235213904e4aea672cce506b9400e207845293bf073c4ef4d958c2612643a18d9487631d642c585cf1096162c1d883a7242526863ac83ad1eda0cac6c5809729c915d61d385831342174c07d929510364fdc2ba83749da7207c7699002a4cf0e345704247983e196a0b8d51d048e01bc5fd40ff8b0605c430793c901fd484ea0491f7a70a18dca6640218762175401050779eda041c2ec458b9f2e00420b8c58b003602540b85057812e4dda801c6e10dc60232667cae727b247da3f5d03f199e1fac21d8012861b0c341304e7b8ea63b1271ccea10361315e57c8e3916c11a5e36e93488ca72b945ab8b6320062c4a235c46b0ca61d346418b4888d739ec329874d0eb211ac62b8bcb0d2e194c3ac8bbd809e0ebc89285d526360734a58469798ae1a5c329874d1cf64e5c7fe8bbc98af194c3ac846b25792f2e5b692ff16711ade35b90768fdf193c63046978ca61d642358697075e499c329882529ba1fbc0098be50cc61d3473d8bbd977a2c4a34bc6530eb21a5c9cb882529ba1fbc00987db10fa163c909865917ca1544a7b90570a9639ec39e85d9108e32fc1c4843f276a3a64a7988610f1e184462b47ef8ca61d6434b88250b1e39ec9cb846b262e10dc91c87ef0fee1f3c43f9057182a21740e18e990c2253cc22d917b07120ebc7da8bcb0079415e9cb86530e9a11ac36493951a661e943e790570f094bfe5898afd1c722b9295ec3a324cf1044a3d885ea06f40dc5a1523596ae15cc5a4500196aa15cc5a3465980de01ac32c92bc9cf7194c3a693971b6315e45ab4d118af22d7a5decc830ca61d3419794f30eb21cf42358bbd203e4e5448a8bd316722bf46d88b48977b0cbc5de86530e9a400473d875908d6) (ReplayFast.packedGroup 6 0x1e6c3cb8b6ea417355caad514d8aaa153c30350f58606004a79cc6f52ad52a6e4198c47248d0e1e60f8aab0cb507663a28afb0f1e20cca3081d906560e1c79c458b8b160ec44d04425900a3e543f642a385461d34a2542a3884a0d3434d90f52ab62a6c151944aa1eb06c4873c3af1ead3a0603281b0953710941a6869b036110964268a9b084a3f2a54dc8251d4110963ac869b2ace1094313956508463ee45078933116e4124aad44258eb20fb43c7950b1d010a8e4129515109a01949ba943f0e9a0a8c3ea87310e6612d412586651ea50a8e235869f0e9a1b242128b7307f20a8c54d85d31d8a06c254dc42508d61b8437180ad1536553c6424a9b88d62bac5b98b810f2a1e4c58c8b0314aa2b3454a869f076a3f2c9ce93d9022651bc2bd8a9b1262223465e824d11590a8e2358b1906620ed45a7942f1a8e2bac72f82a31245109636b94bd08d61a7c36490e7261254dc64c943f2aca556cab1833107da396421250e78a720e8c3c7874d104e06c43ea9551262e2fba869d46f1cbb39746964f878e9a1e3c6168c1f114e200c40280970a9211142258bd90cb530b64268f5f1f96044c34f88270e9a30a4a1f8095086230b400e93690dc61304125873103aa1f144998f86985b024c3a6882704ba26cc37092030e6612d43e28fef185a3802800d0012ab60ebc86950019b2e5454ab2884d2ac6209c3a68c291f2640049c1943f16de1e645228a8501c20e346d2897d130e3144622892d134e0d7c1f68bbf1ebe41447e58a2326e940067bf90009b2f2db43a68d96a1a714e45b650398c3a02ca7bfc0651b87004498490510b162ece0d88bbe899b44c45b78799157a291454285790c2e13344d389a518fa25c442a85ef0bda060487387651a3a223419c89da899b185c5218e3d0af21a8c35084cd105e27ac6568971229a17bc46e8b8b2071272e426878f14a6365ca8d95630ad615745b78797157a291494888050d3e52f4027831506521d14038883502f627c468e8d3b12aa272cab28f7f0c9a011caad85d103d207344b349cb96de1e643cb8abd148a05ec45889cb1a3a23d4ab1884d0d3e52f43a2883513d2342c5d28c4513e224146db89eb009e15ac0f281a7150a15c46e1955b1eb250fc8778bb3164a3d7c7e5802d065e431cab54bb3997a0fb419889b117660d7a7acc3a1262603dc90584569b8752f43a2884d0d3e2dbc3cc8dc3008e33a45928275084a500a529cc1f14a6229a6e1c395109a3d7c7e5857116de1e5c3cc8abd148a2a1441993bd13d236dc6228d0b26364b1cab585b31f35365e41391dd1ae6556cab29309287e21340838425177e3d7c8288fcb27ba4dd2212d4bd109a1a7c2b88b6f0f2e1e6455e8a45150a375c1f6833126ea365c00780651246249c3188fcb111632742128d0c93cf10dc68448a7983e004c19188048e5b0ce486944a18a4615b21c3d26f101907665b787970f322af45228a852a2a559c09681ad0c5a21ac6db8f170b6506b6a8a8a0f195a266c522812d0c5a559c50989ab294e2dbc68e88a70f32343c8988627094221344178b6d150a1cf450689c512c224cc30b851502561a7c132878f06561cb4092804903b2069c60f88070aba1a9426b81ad035612d42e3865b10260a56125838683b31e6444988eb00ba25bc6db91310b66076435290f5099a55ac2e1880f1bf20a546e1412d8256559ca8a8f59141e28345098d0f195a31f44d5882f13362154a53905f0d421a8c2668a45059e3c742e58893025a279a7acc84d02561a7cab395150f1e21bc37a886b0f8a3d64aae905f0d4243742ae956b1daa32b4417873d0656201aaaed5152ace21ac7ac886f0dea2134095869f1352269c4c08cad18fa266c42a8b6f2aba45447bd9223164a50fc45a8ebf0e5955763cb956c9eb31f1c17c8b6f1eb226a2095d5672a2a20cc4f489f3195a31144d58ed520be04ac17c956eaa2b55745b0412baace20cc28a89f31356529c4f48c4510d6342c4f88d3b0c5a55bc3e38cc3097229345b785cb0f3a1cfc44990df11d604aca8a556f906627a462286f510de55b6215956baac22dbc3ce9500aac31e643c894f8a8c715a4a318683232213acab055678cda559aab4d3c323225586038919506251a7eab094bd0d3e0e4ca8d5567a70e55763c88b64a58f1a04963469faace5584aae83892612558c9ca952b029e559400893750c3a1a7a0dfc5d5037d1a7e98480111e4655a419b8bbf07f61a7c5b655699e4645ec24c8b6caacf5584a5e838b287d55965a58791168d558e59d8791166d5586581956107162c62ab0cb030726546caafd30916f550fea1f8b10aabb5574581839115d55576a5e83912ab72b9c3c88ae2aab34c4c22b845503d6555e1948070aaab4dac4405553866e0e4c852554f9ebe2cb45b98b8100ca4dd43c785fd066e553caa8c7d51006152c768554f8e9e1d34581951b072655362bc90a49ebf1f542198f5eaa9720a43ea8747212e287c1808d22aa93199c55b48a58d564fb42d8450d83ca543a248c05b0a2a143424890951149551e24c873f101e3e146d18223044a087483988a31b6e145428785a109ba03840245545944e076aaa1c74b011555061c7832f0b293dae197838f07ea3dac44d553b88e229dc565516f8e9e4a42825c5d10b753c2e0f686d49dcb1bcc7854bbf9dca2efa7bbc8272095)) (q (ReplayFast.packedGroup 6 0x1e3c42680a91f9601944f393752522200c33186170d3e416a054c84d02564dd4433869b00fa04b441989e9188a02bc2188187015104b603e8095003e21343c7869f0656201c813856d0a46509c5ea910882571a6c30b812a8103199c30b89e913e632b462289ab1daa0be43b4407d803e1e3c4268a532a2a01f49ba861701023f2c095c12d2ac50206aa888a680fb1e3c00f8a5300ca01f40409402815f500c19b84232a2a20cc4f589e918fa2e9486380ae810321347e595151a5a06b4ab1407d80ca1e3c00f8a5300fa10bc040801280fb01943c7801f14a601f4054d43f109a0e3c7e5951527b2559c7c48d01106627ac4f489f3195a31f46228ba51a16547c4d58ed50dea22cc79a956b115615045b78fef0f3a43ca03ec0650f1e007c5298c1f06820fec5cf83dd02da01f4040c52f2ac621347e595672a2a04b40d6862d0ed101f6009869306460a8415588070a4601c200fc84d0f1e02a400f8065007e3f2c03e86630102307c00982e92acd02060958ac500fa213439e874f297a1a7c41a89f1120a27a46228ba5003e01947e581f9010220b49ec81a71826108ca018187287e04141fa846e825701f4426873d0e9e52f434f883513e224144f48c45174a007c0328fcb03f202044f58cbd195a4f643c8812b034e0bbc237c67f2ad50bbe42680651f963daca1f81872806108c19b83f11a19061e0b98b9e825701f4331884d0152007c0328fcb0f1e00fc60f82ef002501f6426873d0e9e52f434f80a9106a27c448289e9188a2e9400f80651f9607e43c7803f010227ac65e8cad27b241844378fb90856500c03e87990f221f1ca7c817b1ed650fc1fd8341173e0f740b993bb002616140ba86e3077a01c42b384eb27863b54a8a407d909a007c0328fcb0e7a1d3ca5e869f015220d44f48c4510de10ac83089f1120a2e940fc8a8d158a01f4009852f1ae901f600f884d00ca3f2c39e874f297a1a7cab180a9106a27a46228fb9280621bc21590610f8a27c44828ba503f2020441693d9012a05cc5cf943f020a0fd41f3956b07be2f64095881f10360d2439d951508fa4eb4068401f81021cf43a7884d0d3e558c054883513e626ac4f48d0b26ea061c00f8fcb0faa3d7caaa94032a2a3cd4266401f830e02a400f8013034e21349ba873d0e9e52f434f9563106a27a462289f11a7627ac4b88cbd105a4f6437a90611f72500c237956b00ee01f429a854120ea1f1caad8a4d16de1e7426a88ad2aca3afca1f8105065e268c427906b1d9111be0288623113606042f885ef08de14f43b084e9151a42d20c3c0a9003e004c0d3884d26ea020439e874f297a1a7cab1883513e632c44f48ba5188a27c448289eb197a4f643318d091f96199c33d951503ca07e4ab58f6b0c4650fc44d83e7030e062c22b83a1241507e68638429066e21b4a0187c903f1007e42693750102007ca8a8a9f0cc6199c6848fca953f007ca8a884d0e7a1d3c34f9563106a27cc4d593750c2e071429789e91a1631146568ed50ed23f2c7af9403099b3a442668b8b0f2229323b4d3d91ee63ce200fc7d70a5e21349ba80810e7a1d3c34f80a9106a27a462289eb12e24f64aaa8fcb0ed21bd4437842b2ad6188c44d8181003d1da6426867726e909a62b984991871020639e874f109a1a7c41a89e9188a10740408f5f1f9621bc134879129b61cf43a7884d0d3e02a441a80811ebe3f2c218801304d227a46228c1f083a21bc3c886630f1e00fc177d38705d315a4a31854f2ad109a639e874f297a213434f883513d231140408f5f1f96107478b886d174a27c44828ac5182607e65b79563218e094417682ef10260cbc13a82150df650fc02383fb2ab60e8475f837927aa5592040c41d0e7a1d3ca5e884d0d3e02a441a89e9174a31144f5893d28060cdc1748a8d158a02047fd825103f24be47e541f996de1e7420e93d9109a019421b9375002614bca8083f1292902065b7879d149a500c20e884d27b2069c21e806526ea20d40ac8081066e27ac4f4893d12e22e941e183c71ff60e0442783f103f204540dc85f10bde11bc13442e9909a500c19b841d27b20ba47e58065086e4dd4009852f106a27ac4f48a9f127a25c45d2815907020f0c1e381b9109e1da42f84a9f8f222af45228a850f320cdc4f589e9127a41945d28ffb04a2093cab08ef907e20f0a174c337083a219c418843d13d232b40d38c45174a343465490c707e25582054c84d0e9e1a7c39e93d905d202a420e842f086a3f2c41889e9195a31145d28ca928060cdc2ca956b00a20fc46868c12815f32a443793d90ce655ac0289151256e304a054c84d015e02a47e540af8646558c426874f0d3e1cf43c780651a123d7ca4f93750cc6157482c86b30ad611642bc83e7262620d4a1f8e9913d627c44f48973197a24f44828d0b153e49548e481f729420d7c6fe91310b86171c5b78b25015e12e408c9414a0b3545430b90591061500e59492b78f222c92609ca8d25f104ae41889f3135627a462289f11a7632b403b807d0ce2304c83092b70f8e1e745b740a9909a1d3c34f873d106227a4622832305d2558ca5e93d90f1e04ac78b94770ad602a4ab5867f106227a462289f11a760c8c7dc906120ea1f1caad8b2903da4782054c12b106227cc65889eb197a05ec7b58071287e1034aac84590742074c054955aa7b3) (ReplayFast.packedGroup 6 0x2d44413874d26122c6c7ad80e1072e1b5c99b900d090e044c29d4f578f1e216279cc0ef0b693cd60f28e069e5f071c00c4f1d8f0e1e2c2a984fc9423025c049869314212a8e551911c98732d4c5878c3915c138c62aa865a9c33209c81d8f5690931b5c8e74517875e2122244c4890a2d365e1d18f569aeb25f46858a5a992719dc38f4c59a30a296a61cc579071a0cbc7434c2d8b9e32fa609c66517d9302e1f689e48a071d242814bd78f9a1e1a5eac0f101a52e2e5c594210c1218342a88012971705cc5eb4ad387e645248e44ac59052497c5694aaf8caa08fc64985b706e6129ca2a465586ea19541bc479f81ce001c94346798cea19e445c4655903e1e7ca2a44179e22105c32a47c18dba54ba32ac6551e221efc11f87c106ee207ca5b94548f833c4411f86550f7e16bc38d87c12a5d12be30b84ae953f1b8c4114a1ba6d653d400949e7833e0f824e5c2d907c122ee31188ac914f01c495086bd0a4216c2425c7dd26d51f9e20994348be30c4471842ef8af23a1a12ac82504aa0bba20cc1e50025095621a843700264dac12a8569288246b2177c87f26d6209499f425588324c242f882ef1d3210649bf8255083a219c2e78beb0baa019442586c9114e3a643f38bbe914f219c2e78beb0baa019456f8add15c600f48bd861d08d62baa425c5f108320bbc5df8255083a219c2e78beb0baa20943ea874d29c61ccc1c4824b10962b8c5578e529097095420c85f105de3a649bf8bbf083a219c2e78beb0baa01943f3c82d1f2e3ed43f38391071a2bba3f3c1131e5e2f447438931126e432436586d118a232f40118b47157a2a1457d8da7049a319c45d861b005d17c620c82550b9e1b5c3a48825086a3e5c26a441985de095420e85d5104a10642f88931190e2bf45df8337104a479c043825a8be310641778bbf04aa107443385cf17d61754412833716722d2457289730be22ddc4d886d30fce321c57e47e7822601945ab8a4915120cdc34d804707222f4449b8cb1123604dc09a8e19030a03643b4c88911d2076a2f8c5cf05de2efc19b886717d625cc364841904aa1e8c9e7936b1a2d10665b685cf0baa0bbc2358bbf10ce2fac0328b3916922b949b28499066e45ec20c93951316345c33194ac88332d24628910d1c663244308936508322c4a177c255087610e4009882526d62f9212ac25505dd16165898b5709d32d246eb8ae484b70e2c1c88ad682374cdc26a80970126096c94c811b08ea408226ad011266d133630e8a1a88df12643c88e3318b23eea177cbbf066e0bbc41285cf0baa2efc0328b5708de2c4c3f385cf169201945ab8b3908d62dec4128c29010e1cf49ca8b6d035a302a237cae5169211ac5bd834d1bae0e5c57e8c8720ed0ba656f80e11685095612a82e885df4bdc174d36b207d0aae5008a0f1ee622aa151c6170af2483c3b58e56841f32ec9d441f98b9e212a088c5790cf204442e341ab807e4e120a7d0490eb2053a05cc6650c2e27ac4f489f318fa342c4d58855059e25c42bc85c71e3a1a8c0e289730bde06ac05c8db707724d020ecc6231ef106b6007944a825b4a844b340a98fba1d6c40240818af22e3a007c84d003e546c3a68081001e556c8ee953f1efd003e426801f2a36209c3a68c29287e0cbc0548a0f124e3e5c34f94bd001e559480082231cbd003e426801f2a3654dca8a800f0faa3f2c60f874d104e30a40d88bbf2ace30b2054c081109a003c3ea8fcb0f8a007ca8d8b9d10d62efc82895372acd0206426800f0faa3f2c3e293750102556c0548a0f248d02a6426801f2a36343c05495371d525452054c9271302213400f951b104e1d34614943f071a0cbcab2900101c218742b98e5f0df6167a040c84d003e546c413874d26ea30a4a1f832f001e1f547e587c523ba54fcab28e2b200215c49028a0d248d003e426800f003e546c0408bbf015204b4426801f1a8e546a096c84d1f96556c426801f2a363e5ca8a884d003e546c29c95671f0d02a6426801f2a3602045df953726125594828943f26ea0cbc2b980a92ab60e3407084cb12fa261c4ed892d1cbe1bc46cb40a9909a007c64c951a8103213400f951b001e3f2c21180812a2a02a464c955a8153213400f951b261250fc1f69537178e5592007c84d003e546c3a6878f1006003ca8a80a901022efa054c8270fd6152c96d4081909a007ca8d874d104e0a8c614943e801f213400f951b00ca4dd44139537261201f4ab2943f1d322efc30e83ed193214e4aad8389001d01f6780936b10f5007e0969515109a02a43ea8fcb0f8a01f4040801f2ac502060d393d9109a27ac4f4808118fa31149ba8b9d10d621b4a018671083a10a40c3956b1ef650fa00fc84d01521f547e5807d003e266c0ec882e825b213405487d51f9601f400f878f03ca04b40d6832b101a15ac4198389071e1174989943e835b213400f807d01521f547e5812d0d3e20ca096c1e50f8a069c9ec878f109a27ac4f48c5118fa31145ce886b10da500c331842902561b0c40686110652215495091952aca4dd4265867b031655aa095c1e50ff215ac70340a980fa069c049801f109a1e3c05495152522200c40294bd0d3e272c2b583292ac61e4439f8071151a2b1441a89f113d224146228ba5015e3f2c0fc92f9083a108ca0192fd02ca083c1f040af8d16279a054c07d003e))) (q (q (ReplayFast.packedGroup 6 0x310410f8867197a0cc41b180d507a23ff48248a7b1bd22b7a1e8d0b109521d4c5fd832b1bb500fe63e83ed10aa313c28a8f7b004224f419881ad0eba00fc52292570846438a01fcc7d189e06b43ae83ed10aa14547bd8c41043e00848e1803f147a22c44498913119e0f4410a8223250e2bda1e8c58f127a32f41f683311dc20d8c1c6879e807f31f462781ad07da2154308878f043e32f419883b50b061c1c378836301aa16e401f84ad227e0f44a35806d00de40fc94691090ab2120c15993ea8de331f462783ed10aa184410f858323861d7428a8f7b1882008449e8331004e087437888b11126244c471829d02aa18243318423205a4e3c05e890a9bd30e3470e490ba31a168e03f815e843f32f463e83ed0b4600444858de920da087c5b09213075e442a836cc7d12161bac2d1801107da213483686df287141b62d1801118fa1d34375890b104e0fb442683b5189e50e43c787cd20d937a648585a30022209c63e83ed109a0ed4627878f1bd21baca1c86df0f9a1d34836d53b0f0d37a663e83ed189e1e3c0088cbd168e1d2436b8717042a3b846ddc3892425242e2d18011104e0d344858dbb168e3e5c3a486d7023536ee48585a3002232f41a686eb0e9a47740838c0b95ba36ec1cb8af49217168c0088cbd0a720fb41988389075a0ebc608835f1b760854070906d15c5168e63e8de9121632f41f683311932302c1c483ad182208546dd85a320db1d2436b8d63180e00748fc4dbb87da0cc41af8c11069a298483691f2981714e448545a38b462d1a485ccbd18fa242c6dd8b4316aa37a48918c0b15bd448e3a991dc9bd321347158df49b772d2463e83ed0b19168e65e89e515c60ebc6aa804f15f6448c2d1491191be1c52485cc7d07da21345248b4915122d5c9b2923510b21e443cd879d004224f465e83ed0662410c8e086cd0de23be414e90d912151bde36f8bd68043008455886f71592027404f8cbd18fa0fb46dd8c11042a4a1c5508223157a1d4c8248a9d1222044c6f4946ea50f3db43ac83ad0656174ca604911842a01dc03a807300aa01440298ad1091609544128ab91d42185c550885904461e3c4888abc9b7736ec56892b71bb63db42e99286a56f54b4943c38d153936ee412810f1d422a741cb8aa08def32f41f683310dee0354a4646f7871e31f437b8ab5197a0154028807500ee014c0398dbb29f20cc460891210de2313a37bc05500a201d403b805300e636eca7c8021156232f463e83ed189e215430890b1090e0e3c60888330dee49e26ddcc7d1b76313a93cc9f1210b34ec8ce4dbb8f1e01dc03a807300aa01440298cbd071e304410a8911a12e359a010cc7d1bea163c65e86270c3a2ae455a8911159200444138dbb01c22a742ea80212a622af2010ccbd00422a841c58a609b77163c008807700ea01cc02a805100a60fb4198835f06c60e246058a9d0baa36eca7c822300422a82488ccbd07da0cc44888593291924464888aa106620fb430e8c7d189e1e3c4168ab5197a31444b9920b01b60d8c10a86f1157a550c842871ca4170cc44b98c7d189e01d40398051127a482c470890f02be2b3ca38520b866225cc0298cbd07da23d48c5838f1dc1462e378918a922331f430e848b189e01d40398051127a32f41f683310732108c1af938f19f6036c2c9815f12e6238c4888ace8a630e5c1f691b3049a09941a6853121d623a490592791c8a29d293cc079006e0e5c4f98cb103b604da905c69b03623104866c06514f940ce3a284d888cb11948664d1580de01ac32f450588ce17b488e85051a2a40ca2bac0650a763e5c2ba52059bd207522bac06516f902463ac85750121473e7d8808ca35b1d145a0519582ea0f8a8c2d2af0e39029624380a4a293478400950c19f2e14ea85ac53b160a0e645c3507787262c1283ace4f0b12422c306505d8e8e022a82dc351297540a646189eb18fa31441cc90c10e82088c8e1885129e640a490250598e9e022a82acc7d253d3d6e36c8f5b2a0540fe88486930c0d40ee47b8228a053204c199911f0b314086814899ca023224c45688e3111a118c1dd4fe79fce21545c44ac39c9e068c0cf8ac309f6034a800c63702e61a1c6c64fcb81de16da7dac01d0dce3c727bcc2e1033e01c27adc231047601c40b5933a9cef536c7238ae29a33346460d4d69957e025c9214d118692208a29dc53b16364c245be453b9ef214ec1a68d1120aa3d6a688cb051ef22bb41cb8b41008e34445c1846b171239dc5ba8d6904464ea44db89bf13822e94658889f125a09dc18a8113065e2f4409b835d083a417273bcb051ef22bb41cb834d1682011c29d8b6b0ea63ed444394eb1cee044c49b8b7d1962246c41386d7266e04dc09a8ea9201a074c06a8b5f0b5249e4a024fb58ea60d3429d8b7d104e1b5c6989337212e080412082db17f539de5828f7915da0e5c1a68113065e2df41c188270dae4fe2688cd110db20d343d18e769a232c147bc8aed072e2d040238b751ad2088c688890704e6092c5be88271f0f1d342384d11923614ec7c38fb51ffa34442e14fb5960a35a45ba858316fa2c141118f7915da0e5c5a08047104e1b7c3a6882308e20cb412594d09f0f12d49608b7c9eff129ca124f799a8e2df27b5c0fb155d14ee29d953716f914ee29d8cc716f914ee5be8b0516821754576804717d6) (ReplayFast.packedGroup 6 0x164c05a8bdb17bf0e340734bdb98fa0fb442a8c4f0a2a00bc010893d0662232446788dd1126470c16190e316ea0f1421385e702bd168e65e833107da0d8c63e8855031a313c28a80251dc2002c01089730b460e6c06b8a9116e2459c92745a3866231f462781ad0eba32f41f683631dc2002c1a685a328c22dc25dbc58d01cd168e63e83ed10aa06346278515004a008449e83312386470444988b111c6233c489879f053a18742d14acf8d3643f23f2c6d92a05168e63e929f07da2154627893d0662164c06d897302be06cc9c78cfb0b462b3a2bacc7d07da21543118c4f0a2a008449e83310aea1f924e6d18d271d1f962f589728a77383424192390fca004a054c02118fa0fb462788550c4614ec68e402f805e01940108cbd18fa0fb41988c4f10aa1e3c28a80a90eba1e640d68bb717b630cc608835f1b7a347402e89cd17be31246b28a7d0b1a29e26b2c3310a762d0c2c980db18df44cc4b94c498f32145400290ef0a76164c5a14bdf805e31f4627878f01521d740d68bb717b62a342984bdb869a0e247ff832b0eaa325440287dd002610dc6b2453198fa313c2c7879907da37b442a86110a2a1a6c0108cbd066230cc608835f1b7a43f406a8d1d20ca16d447a85d10a76001401a8a650a6208a229dc515004224f41f683310a7615d44b94bb798fa313c3c780a90eba06b41f688550c2200bc032800b197a31bc5db8389071a2ba40f6896729ae4daa5dbcc11042a425c5bc453b8da61e6429d4ac584be1f6c20c8eda951b4c0407a48a58d5e2292286c7dd26d60cf43ed80130e2e143438d49df952229445ef469d9006201439987310ad231c434e49d3a5421b0a241c87d10f610d49b540a9805e01940058021127a32f463e83ed0662120c0548b7f035a2d645468a4d16de274c915885918222bfc3108623044a22b42ba910d0e9e02be0578a52815300bc032800b127a0fb4198834d0f9e1bc45db8ac510fa52acaaa89df10321a24a4f83230712490c35586af015216c41d58584976f107421a938f26d60a3c93e887a93bf1f3ca559555278a535a241c00b197a0fb41a68483042a3b844ef89d2942b1b64a0349d3871e2dfa241c02f090610dc21a801326d632542b487db0652112436186c52542274c955871a93a74f44a0c84750ab5120e017884d0906097ca5588810fb6274c50a850d067a1c5a286c1e528da01943fb87f50a1a1b0c36285a928fd285619e871a8907425c0178867197a0fb4198868926d61f74a4f83230d561abc359845b07120d7c06a8a150e3616ec3648482942b019449e83ed0662490c3788b7693bf1b643e7878713de26763aa9290921f002c5288a91004224f49c78cfb052e055c5db490b8aa2490c38d446d8eaa0cac178871c805f00bc032800b197a31f41f68c4f10aa1e3c5458ff708da0e3c6088215212e2d5a236c065001631f41f688551fee00bc545884d1c560e3c1f68c7d1882290454088550c46163c62785150f1e008449e8cbd066230441af8215059a22c44568913119a15d44b986c90bd607dc5ed8717090e1cf459a883113e234ec29d879f053a011c2368ef88a7724f483287670a7515d62f3906b03ea51c2236c46d206500be03286eb18fa002c0178b5b16a6313c0d687cf07da215450a86110f1e24f419886f1121610749c7828f0f0e205c2ba490b80ca21f444088190aa2490c1c7899c8de31e243c2828f102e39bc1e0453b9df20f12017c0650dd6002c0108cbd18fa0fb41988c4f10aa470c62081ad0a2a3fdc3118a410f9e48ac4568af914822a043c78cbd25221cf41c791fd24aa3122005c02f001631f462781ad127a1e3c29d45eb859a4ccc8c545758bd621ea29dc82504aa345c3e7887d083a073c9c7828f0f1215445f7402f843e15d40178c7d07da213429d8fe70eb24d322f5c87d083a073c9c78693051e15443c44575805e15d201fc5b1227e530a005c02f197a00fc00580650a7617ac00885d315da0e346088215250d17ae0058065005e4302178c4a917f5002e63e8df5001628f453e83ed005e00fc178825516a620940108cbd109a0cc4715862d0c56174c56f838d2366321c57b90eb13622d5c5ac87490dae3bec68b84ada476277a005c3ed005e00fc178882504aa21342568e2b0c2e174c5408a4115c22cd45b18579066225cc65e838d182207dc10a86c907da46cc08986eb004224f43a48d63094e410412581d5126e246c29f8111236a505400544ad98fa37d2241cbeb12e50bc663e8c51109a2d7c7f385cf0baa2d4430e8ca0807f00bc3a994ea805f00fc10f95370b9e008449e8cbd07da0cc47b6952d049a30441af821501aa45cc57e8a6107a22d541788a851e3e108c017938e87a3173c3a99531102e20648b58c0885e341945b693c116ed00be65e85cf1eda54b4126835f016205fc10b80d5042a30cc63e802f111a188448788590f1e1e5c8c682f105ea0dfc4998a0f10e217ac4b986c9209a173c8b994da849b0d3412d9100807f087c65e83ed007e09345b083d11dc20e2c57c87592092499a1e8c21504464a1c57c424d807e2904540821f127a32f41f6875320922cd45708f1f0846044c1c6938f116e304412691b303ea24dc10a8cb112364a1c52d91b515f2223402388e1262a04da01fc21f007e08549438dda807f00fc3a98c7d07da21543088c4f0f1e)) (q (ReplayFast.packedGroup 6 0x1d3c5be429d86562e1c0c1caed0226099454c8027042a2d0402682870496075449b8939123627d48da883517621cfc91e4177805e000c0058b87197a31f41f6834d10aa4ffc6de415f98fa0fb442a82c3127a4e3c67d81f50bce01e205ac63712cd022e2e893a28007002c0018a9101160b0c0138021127a31f41f68c4f10aa0b3428a80b508464e3c0fa815f04ca088c92b87670586009c63e8c4f07da215428a82cd004236dc0178331069a02a44b981b120e62b3a0afcc7d189e0fb442a851505860b340138021115a002c54883310bd615d403c8972816b002c49e8cbd07da2134198834d076a05ec31681831b7a2d9c1e1838903da10741e94003997a31f41f6885500060e3c6de400398fa313c1f688550a2a0b0c1668027004224f41988893115a22c447188f5122602d46ed82650bd625cc00188bb00f2001c0fa83c1078a109c0af4079858631f462782cd07da215428a8021004e22c448988ad11ea224c471893d066208a46f6829d017a057c03f81b31399000e0018079000a2a041148c411bda1a3205ac2c3004e31f462783ed10aa145416680211126238c6db808b127a0cc41a6869b03da25dc2f5853112e63ffc36a841d271e33ec0fa80bd0bce43f40af807920e5022e63e83ed011605dc6ed8265016a11b46208a81117511b663e83ed109a2154715858f1bb60994627851505860b340138021127a32f41988adf16a60e6c7b791b31b5a224c456857f13d2238c47a8ded0df502d6045800b02ee376c63e83ed10aa313c3c782c3042a31442f09059016a1bac38e84870ed211b46ed826518fa313c1f688550a2a0b0c1668027004224f465e8331168a2b742c98f7b073646cc6d68d1d112627a447a88e30df731141148f71174102d62f0817718fa0fb40458855189e0b0c62881ad0eba02d49c186fb0b261da63138cf515c1164e65e83ed15ba0e6c8d9857e816b31f40458c4f035a1d742f081771bb609941f688550a2a0b0c1668027004224f465e83310b1e0e3c1af8dbd112622c42f588cf122625cc3cf80b50aff31f462783ed10aa145416182cd004e008449e8cbd06620e6c7b78893116243f492b88e3122636b410e829d13d2057c6228f7082ef31f4005808b189e0fb442a85150586009c017802106622ba47fb8b670bc23dec0bb85eb12e60b0c0138c7d189e0fb442a8515059a008444988e3001624f41a683b51e3e02f40af80b7282637a20bbc34d04ca06c2045c00b0b262ba4045800b07da0b0c65e8331072e2cf402391b31ede085c013893d1e3e2a4434d946f022624dc658891b026e46d40d487688117002c2c98ae9071a164c0058ae9197a0fb4198835f01c246cc7b78a91121e022c34d82c3004e008449e8c7d1e3e108c9c781f5057e15fc42c8177115a43f447a888d0bce08a4366897282ef31f41f683310042002c161808b121e164c65e8ae91ede46cc1af80e1169a24f478f8423271e07d415f857f10b2184406a8b0106560854280862116b62edc470815f034e05dc5bc82591aa12ede2c18a91004e23d4446822908be1bac952457f96020cac54882150f1e4a4402682871bca069c2bf879b0f2e2dc48408b7e8aff009c44988ad0bd6238c44689730afe057a2c9c69b197a31f41f6885512ee0e3c6de853186620084161802718fa0fb442a8c4f0a2a17ac4b9856f059a22c4489869b127a32f41af859321fa22ec2f3800514f214c414e4977858631f462782cd07da215428a8027004224f465e83312456108c1cc8cfb06be36f492b8c330b262eda487c69b0586009c0108cbd18fa0fb4198873d121e313c42a8515059a25dc9158423073236f44189257195a34324bbc00b12ee299456a88bb20b22b7a45dc2c318fa313c16683ed10aa145401380210aea22ea4bbc3ed06622f844bb490f8016243c580874f16f1243e005890f0585312682e905918da2dc2487c22316e21d1c5bc408b8ad2312434d8c6f00162a4429780950586009c0108c7d07da313c42a878f0a2a0b340458b5b0c46404c4878b7f24ae4cb4111880906562c02637c73d0a5e0b0c013800b004231f41f68c4f10aa1454166808b18de163c4bb8a6515be02a43119257115a088c2ba4977858631f462782cd07da215428a873d004e008465e833107363dbc41890fd084625da637c2c318fa313c16683ed10aa14540138021197a213419894cd07362f847b7883114f22d0c809897681171e3c82e808b1e6e06b2624c569058608540058c7d07da313c42a878f0c22200c3e88559035a3eac2b48c491f2a1c7419484a925420c4c0384c498f72221c950831297bf0094317859318de22b25edc1ed0b4651425dbc5e721f9168e2b48f9510163e640158eda858732f419883ed06c600947708021127a31f462788550a2a06342d186eb05862f6c449925711c6233c5ef839b12e61d9c1e083c5036602c45db815e97bf008463e83ed10aa313c28a8cbd06620d8c01285a30dd606345ed9257058600bc005893d17be2e1a619cc7d189e24f41988bdf92e6108c3b3938e97b732f41f68ee1071e31f40058331127a438c0178423170d0b0e65e833107da0d8c63e8855031a313c7708021127a164c05a8bdb0586438c1e281b30bce057c47088cd17bd2f6e05a8593031a14540128893119e2f7a2d1ccbd06620fb41b18c7d10aa06340128ee10b46) (q (ReplayFast.packedGroup 6 0x15fa3bbce6d04d91bee3e28a9a8a33014c03b805500ea014403982492a02146455286fb15921ddc56687b30f3e2af23d9c39904461d043d98cd321ad1e7e37d8ac90e8e358c31986fb1592146455283991842121c84247778a322a9437d8ac90ed30e64029807700aa01d402880731cb653e4111874121ae24144f891ae8df71bec390c46b15991bee28c81398e9a0924552805300ee015403a805100e6540437d8769157204e45588721104e145c54e8777041f014c02a807300ea01dc02894f92a02027404f8113155a04dc3a1820f11a91dde552876915720924029807700aa01d402880732a021bec09c8ab1104e145c54e872104ca027404f86d7266e092c08992048ed3014c03b805500ea014403982492a021bec010872187120e5c54e872119322ae2390c13925ba2ac209cc6271ce60712010c74d013a027c8ee9537153a2ac4070813911aa314401084cb1552414455a46fb80ee01d4039805500a21e3cab086d70e921c5a28cc5190a534c24564451980a60154039807500ee014429494f90e8209243908acd0df6540428c83e706e203543b445298df6035404e809f0dae1d1c2948389106627cc6588c09027203dc54e4769813a027c1c483a1106632d454e47218ed21bec06a805300ee015403a805100e6027404f872129f222144f98cb102722a7420883a106e11da61c4841106e11c8636b80d5013a027c41989f113e634ec6588139153a03dc3df871b0e2e121c39e919c8df71bec9168acc8df71bec54e839d04920ddc1f38f9d0f1e425c0d646fb87420dd228ccff3105d1376029807700aa01d4028807329f206b43a08ebc8493028404e84dd049214649848ac9072620c44f889051a761f3413a824b0cb612d404e80a30d73136c556468d95722b4433694a68a3318cc28c8ac88c671d14556457f8afe20c228cd3090493092428c90931579146628c8aa504ca1bac319882715921d041cc8593187a37f2319c4dd0dbe099423888c7067d164e1cc91ae8a331f345528519159a137436f807700ea01cc02a805100a6168ca7c82230c66164c1f3868d0bee092c238882715921d048fe468d9202008455483ff177118ce029805500e601d403b805109ba168ca7c8519159a206c6b5847117fa11f412583490bee2aa400189008b27014c02a807300ea01dc02884dd0b4653e43e68aa50a322b3436f8593049617dc480897100422aa41f18bfd02aa137c3c38f830c6605b44148ab515a215e433b85f48c673e0c0b687768bef088c050809d04e217ae3a18aac8b27014c02a807300ea01dc02884dd0b4653e43e682490a322b3455286df04ca11c432d82131032209c3c38bfd15923ffc3c787a71f0646ac23e87411d7a05ac166861117162aa2124c6df04ca27bc2c9824905c62f5a2d1c7a30ded164e13289ef09ba445c38986f68aff30f486b451989ba1b7c3e687a50f0a200c28c8c611f4d137626e874d07262b2226ec4dd0e9a2b2226ec4dd0e7a028404e8e8f13e2241469d827504961cf436f809d01461f3439d8d99155915d607d8ab089bb1d1c39e86df1032206c413872115922ab41c9805300aa01cc03a807700a253e4132809d014620d44f889f3120a34ec6588dfd21ae137410a848709322ac42ba83770b7200aca1887850f0e147416b80708aeb027c06a80fb02662a72298cc2509b511b6436886b037619fc2368b95248e2ad2236d24714f90f4ea4386870c110f1636c8c4a859b000c1cc89c2853b51545cb421b83ca1ae4a7f41f5874251420c1c2a907c505de1cf8cfc82e31c5438b84a9046208ec553807082bf0eb4195875918d6388c146820102e101e68608b7c80b7221c3dc94be800732f4005802f058608540018b8700b62c149158b7500f205ec443909716f902a661f8e4480f3002c1a6802f00062e1c02d81b10d3632f41f68331216a0d7c1618b05042e41fc9158a99004e008463e8c4f10aa14544499257133e02a431980db17bd016e02d817704ca00bc00182c3004e008449e8c7d07da0cc45b58c41189e21541668515112617ac471897302be01e400381f50bed016e017800300162e1c1a693ff005e000c19582c3042a32f41f6833106be03540c18b750eaa0f14576804d01c20a1c5a8805b043616d407a825716f9086e3aa832b254219343dc8c0925220c047ca90972345016e017800303062dd465e83ed06620d7c1e28aed01c20b0c10a8c7d00160f4c34d8177004e00844e28b7d03be425c5c1878f10b2016c10d81f703ea25cc3b985e726dd016e1618215005e000c0c18b750eaa0cac1f68c7d001632f4198835f078a01341438aed1682092c0708b51022607545be82590dae30240f583d302aa358c2d480d5034a168c00981a7212e1e3c42c81df170624dc48d91b5016205dc54c8027004224f414e941500b614fc2f3924c878b00bc001818316ea1d541f682c3042a32f4198835f16820354195817704ca009c010893d18a207b41d58f0b17b60a1420e8aab271e072c0fa82bf029a08a42e888f716a22fac74f88b0830700bc00182c3042a002c5c3833116820cac39f83c503062bb41d58f0b050a10741258ba683070cc4005802f0586000c10e8cbd07da0d7c1e980b1044a0f145c3832b024a060a1e9c3ed066200bc001800b058624f41e19471083a07d415f8cbd1e162bb48d9829d078b) (ReplayFast.packedGroup 6 0x15fc3e287d7183e21ac5fa89b30cc6137c2f180d1156915fe029805500e601d403b8051013a53e46f683e700422a843a7806904b20cac2fb820588b2202c0f282048a33028441889eb13d22e94135848b15a210cc2bf448b80a60154039807500ee014404e94f92a021b2c034824b01422aa419b904f12e615e4245426b8c66028441889e9174a01a412580a104d62aa48278ffb0ea22b42135c02115421d3c1958ccb0f9a1b7c0348259151e01c42fb81eb1016381c102409d813a2ac42fb802115421d54034832b19be027c28c8ad104d6325494883011bca1f5421b826304021432135c021154217dc28c8ad1013a2ac454687550656337c034824b0142016c54e826b0226234c5d281d5070a4e3455245198bee0274558802115421d541958cdf013e2b34034824b014214643c7888703d620cc7ce89e907ce2e9463a8459154a10749bd472993d627a463e8c4510a6368443645318f8a1ca476d451980422a841958069049602849488f95101a1f146f2812b15520cdc2118c2a813f1ed463094a2813b028441985f700422a843aa80690496028404e809f13d227cc5d28cb10656337c28c904f15523c2497e8aa528ca4c7454e45198bee008455087550656337c4f58c7d18a2122c6bb8acd0996163406a83e7286e519455280e1153908162b48012814719248cb406980ee01d4039805500a2014c6b38069155a1464050809d0146081400a873d0a61005640e8014840b01a440e851900422a8425a874f0e6d01a655684dd1572146405080211542027403b807500e6015402880a300a601a4a7c873f040a20cc4f889f31a7632c48ce8ac109b609ac24384b5153a17443a793690e6e1b847e5406989ba2ae428c80a100422a8441989e913e63114658826b153a2b0436b934500d21f14568886d0e431074785407d80fa3c043ed8a1a8a33146431946b98006318a319c07300ea014c03b805100aa359a28cc6b915522ab431989e90a3118ce4148ad10c66283c6968ab90846291c050886f00422a8404e80a3174a16f482381170b8214644f589f11a76136c39e873f157a49a46bb8aa524162b3235cc57f083a10cc568842f0862004c4168021154220ac3198a0f148e2ad42fb874f183e11ea353c87309a62b12346c1091b8918ce65685188bef137455c45758802206c13384d310bd137626e85748aff15fc65885f68aff15fc2fbc9f30a3117ae0b4807084d70284135457f9356027c051857f1572137435245919032174499380f9238915fe05080211542027404f8f0b1b522a722bac0a1201d1466050883289bb1994336848a838b1cfc41a4139841e04e2050c0a1071e2a92050c4dd1572008455081c510ce122c1ca8a9d155a14a456680a10a321cfc07b840f26c22af2294c41112a631d2050c617014220ba0e2c1c5072a2a720e2cad109ba2ae40e28aa900422a8455684230a524c4c497873f0a322af411e92968a532b4426e8ab9038a2aa42118aad00da24bc28cc02115421cf439f8abd1582221c42441c580422a84556807700ea01cc02a805100a63c2475f94f9038a2ac226ec38900422a841c78395154a2a740f6832b1e1607d420e83e7262610441fd856b159a09b456882710d86198c0e7952927c610f2138c6110a56380c96f426d8ad6535c21b936b00261b0c29592f284930cac4f589e918fa3114436841d19fe556422a81e507ce4cb442981ad048b1d5466f420f937a08bc07a420595622ab40e2c73f105e126493c413981f626f411c9326814327cc4d581c4804301cc03a805300ee014402a8d6704da2a94010805300ee015403a805100e60924a80826502722b2405094f90f662b343b482050489028609c8ac90c661d1c1368aa502722b2405080211036099410787b5159a0b342bf8aa9042a0d248728d62841f04e456480a10f3e425a09ccd47153a09b455280a104921d342358acd041e11ac566826d0042206c40f8265266e04e480682bd0e260c02136c52904da0e8413284dd04e22b3226ec63304da092401080a1065a014c03b805500ea014403995010afe20c410a89eb197631f428c909729f2558426e86cb0dfa37b44b983e70b2215d41bc4519906227ac63e8cbb00ee01d4039805500a2014c3c7885307ce0de407d80f71562221ca7c86cb24f648c2138c41129a6217a136d309159218cc54e80a1106227cc658826b813a027c6d440a187262b241c48538804300840508ac90a320854029805500e601d403b805129f21d041c9857e81430924029805500e601d403b8051004253e428c8215014217ac029807700aa01d402880732a02435c346890081431d34029805500e601d403b8051004253e428c8215049254040508901197617ac13640a180a60154039807500ee014401094f9014209ac2fb9309154902861c480210a32085413280a1013a09c412586a70dc61b841228a1901da1c82353c82700a60154039807500ee014401094f90a3208541249501013a028c39b84b50d4e1ae2390c39115391a9e4af868d997609b6953872080431efc564846b26122b345528dbb00421efc5648dbb0a320854353868d26121d2441386d704ca028404e93f904d91a3648389ab0d191a9e2358acd104e1b5c050809d013e028c43382550faa538c2458ab91d6a0e2430b824b0eee1a9a3dfc393155a1d1428c879f842a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d458946038b16209c0088819102e242448792e7125e40fc30387851296180c689492f902e162c4879367104e00444128909177e44fc43b88f791ee06c2487c8170f5227dc3c390272821242641380111036206440b8a1d151e295c9b3816d0c1a2e2c0cf8a6e8b17209c5b1846b104e2dec41380111212162ca954909904e0044484858b8eb23db42c583ad065641246c5804d1a8924264138b6d035a4e544848bbf121e1844428892f1401243e0108005035a209403c866d104e4e5440d890f10de21ac20e892f1402214c1f383dd27763ca45898b7714920aaa497c9bb0dfe08547948afd04462c4a487c1ad104e4e54008881b1032283c50689bb223631f437f848710a6085485885b107ce3ca42e990fb17152426412882716da01e440d8d2d0362283c50689bb18fa0e8c9688b7691ef26847b683ad06561f4c6c54603803a4922118c81b10323d6c11d82311fa6180c03880f301a50f4e4138819102e3c743c388d3265a0f4c85f91a091eb073c36048f38ea6221c8d448d38c6e004245dc3fb1f7922ce602906715f521ce2b98eb2801f003c4504849a54e2dcc5a7827d267a1c023dfcc730a3a3ed2319c579192517de0e493ee8b8b101c8ec8eba8b4f0cdc595457fa91e2df228cc78d0aa24b8226cd45509b1136e10380ed0db6090a1b3c06507420fec1a08c7b08660d9c7c581e10036006426cc0ed06e50d9e1fd92ba858b204c3368e2519a90b0e00286f51daa3b6201cc021192e00e213ac01d250104c66858ba5208e296c590407b87820f1c0c080b68073488c977403783da515440d83a10072120c0a68d9306ce00da01dc6771f7100e640d92391c8100de40d923908ba43d422b40358f1e137c3c4400b94b60dec523400580162a442e28a8914ea00ec0988a6d011e29a43a28005106a002c5488a89007617140988a6d011e1462002c00b15222a2401d85c5026229b40478a69072600844f48ba513e224144f58c7d1976002c5488a75151200ec2e2813114da023c53487450f1e22cc54a807b007200d40028037142e09cc13a82c50632247c479822b070620446fd888b10a2063c4294131826218cc0058daf152104c6005838f152102d60f38452807729d4161857f1502002c5488a850e7e171401a8037007620bc4f889e913e634ec6858cb109b613642e485cb0aba121c2bc866314fa18dc85880b50d86035453281d3026115fe542800b1522266c2bf89e8858729d4544803500761b5c3a38715090e17dc54082c3183e169c2ae84d70afe25722d3ca890e8e200a161ca750bee169c2e28a890dae1d1c38a84a7212e34c404a8a3f058621cc4248a6d0f7e46a2424c2150b8a21cc4248a69047601c43dfc1dd02c50b0e54487470b8a425c10a8d3111662a540058a9126264bf44018a6d14e21f5416181b113d620cc6d687be8bef2a243a385a70b8a1b5c38a84a7212e08546988a7511662a540058a9114a607942fb807110e603d40798163264e4c4c97e8a6514da29c46d682c313d521ce10a8231046e29a44248a6c82c703cc0b181a49093002c45d8a908bef079454487470b8a1b5c005832905c2541c11d845d214e259c1d945a78b8a2a2436b87470e2a169c2d785a91092425c10a85f714e921262e2800b15220e245578a6d07320e6c53487bf8f7e29922fbc00b15222a24419887313d229a45d288490bed22ee1cc88729167320c2e2487380162a4401c80350e8a242472445c580162a442e28a6510e6384a442c32b0e9e54722e2c5c510e721cc53c45c58b8a29a40058a9114ea20cc417873f150a1efe54486d70e9e002c548838f14da08f4a8c45c580162a443df85c514f121ce4f48d0b146d1efe005839315211e7e69f8c788b8b461c51b457f9a1600dc01d85cb148619b43df400b951200dc01d846b152a1e7c54c806529c629f42bc857f0b8a262c1d18f5f14da002c538479f8f3e2a24a9b8a810e9a00e401d866d209229949848f5314d91e7e3cf8a651a8e2a223dfd0cd15311e7e3cf87bf071a29b23cfca7915121e7c2b88035006e038409a88d31a16456a3dfd30915111ece0708ba88f3f4c245364777847a0e7c1958755213e0a34142876926c24e64026813f117d1da61cf8755047a0cac146909f081e302436d934f01da0132319c9e9174a22ca2fbc8b314d9178e01086171e7e21542f685ef059e14240c092568aff19dc332807904aa2a0228cc39314d1137619c91ba876f17bc1db886e891710d440c933e86fb008468590a9022e311498d886f0dea0df48ba43859c9e05ac069428b9e322c3a135c2b1055205bc0b284f100e1034606887a510be1f343d286df0f0a2fa463040d188d62de204ed0d1022e35d203bc46b16b501d65df8b9d141e2834499800b272d01cea728549101501a6083815e80ab0a2c146825725c5014e715947b169e4cf455140518c5e3f6a010c63300a22b240108f9715410146029805500e601d403b8051013a53e4034873f15590286414807c80d301a40108aa104960284418826b065627ac4f48ba50916034420e837f070a0cbc55283fb09ba044c55c81f5153903460108aa1014220c4135832b13d627a45d2848b01a22b34200895308b10346034802115420284029805500e601d403b8051013a53e4418826b2a021464560825704b227ac4f48ba5091631144e28c7d1cfe) (ReplayFast.packedGroup 6 0x205c63e89710bda137c9fa878484c712c447141bf8af22c32021c46b037e209400b804300f2209c5ab8b4926ca2c4c0258ae504c6355457e426384ca2d5c03c8b4926ca012c57281ed075e1754131897d1a16296c084932284c709941d78b7b16922d5c26580d5068906fe00b80431e46209403c8827103611fc131804f037e229ca56898b18a22d5c5bd8afd15ca132c38f80d5177e0feca1648a7904a005c03c882729cd20ee4cc8a01141e17bc2f68fb912b9098e7b688271076175402683a3065631ac14682012732098c721933088ff010c7ae43d1864e06aa1d3c46b167d07e617181aa80870e9c021875303f20e2441280170b9e01e4413881b16ae539c59c85791a4e54b47b68ae515fa044c0238a5b18b21c7c4c981d3177e236c49c80a325fa04d45e880d5083a25241e843a78086173c40c8817233e23ca021c82714660e9c57e847f15ca0e44089801716ae209403c881b008650b459c80d5008e1d668c18a5a8087173c40c919f002e2094989840d0146229c02181e5089e3f7c34c43a78eb20e9c0fc4a33aa5a28cc32686492542209400b85cf00f2209c40c8b6d16ae539c6938b1315ca15e4089838d1eda0ca457e82231672011c52d871f18b243b44c58bbf03a603544b98e070b6e4e549969354946754b440c85cf0b6a43ec41380d514463db4589882500f2209c1268ae5022628cc4c98a5a94670cbc4128079103624b449c835f0702411c1f3841d07be2efa511c017143b209c5ab404390324a84021807093bf035c1c244dd96ae2b940898d60800b001426e437d800a0df2010c02113bd286e0109256942f0014010902892db00844b64a0b800a008480849fd800a0084aa34679800a008433c4491800a008424849f980424dc24fbc005004240e2155c00500420aaa4fac005004250524e6c00500422eb24dec0051cc102ce00280210165268e002802122492686010800513f9267e01089a292f7001451141fd800a00840fe44cd800a00842664977800a0084938496b800a008488f44bb800a008425d495d80424b924a5c021000a384241ec021107924be01080052499089e0108226921f00140108f9092130084002897a91ef00848b448d3800a37e23d0c0210f4118d6010863491a3008491f48b9800a3d2a2b1c0050ac522c60108005183922be010800525f110860108005084122b600291668b67001401085b2915700849774895800a00847644893800a00848044891800a41aa447c00524c5223600280211bbd222e01091b8911300148594877800a41ca43ac005210520fe010800521d51f9601090fc8fa7001401090f28e6b00146cf4603800a418a2c5c005112112c6002888e87a7001444443b1804200144684385800a2232193c00517610c36002802117290c16002802111710b8e01080051ddd0b76002802111290b560028021115d02160028021010909860108892846b0084458405d80420172118c0211159084e010888a835700846db4171800a25aa048c021000a22aa03ac0050042364200bc8270022206c40c881700ea234ca0493850b9e02449ac945b02e2005c17282e305b20f749c283b1061a21d40ba8589085e4eb20b8c827002201d49c288d301224d642e79409035628ea048c075104e00442e7938511a6205c04887a3288a44bc25493c102e254f44f783d28123209c00885cf012235543ac81f9074e282a048cbbd104e00449c288d31032173c40b8a0b227e467ca13932d1fad01d603a82310f7201d440b94ef042608c403a88172a0608d411f8091104e004440d88190962129c2d485af04c2034c8248fcf01fe0482130c827002201d42538231102e540c11d8235047e20940ba8bb2842708c403a88172a060b6c4138011042612c46ad4231812201d44138011104a206440b92e70462084c2589359095201c439a816d02ce16d441f8305087a3e2a118c0750122209c00892e7103208c49ac84a9002e01c441f816d04c2322481f4261904a506c7c5423180ea0244118882700224b9c4128819102e42c42d8883b107e174c38c8bff21f63edc30691ef0026147c0e781c31ef2115a118c82700224b9c40c823104c218349ac851f281d0986413801125ce206440b8017107620fc84f826110ee42c4a8880c3207e3f443034261903612a438992848463209c00888172a0608dc10984b126b2129c0b591a88427206440b92c90e29024603a88270022206c40c88170f461f9404892e70e0e28cc81f84f300e2084c07e8237070a05ac7e9933a8427209c008807510321e8c40b809125ce28cc81f84f30e0e1f941188071104a09045d9930f02da524c1b6409180ea1e8c3f28825103608ec11f82d5046a0b845d79195176501d64138011104a206c40c88170b16180c3e884c500ea01bc3d4856d012240fca2f878b29022efca1d82d705a6084c02781b124120ddc94789f90119084e3ac880c8123162c301932d0f8a11ac4128079104e206c40c8781012205cc1f283e3083a073c1f386090c224b7c5bd40918b16180c3c0913f09f61f4403a806f0ada1ea43e988270022209440c8bbf05ba16dc47b88270022206c40b808d0466084c13083a701210b76412881b107620fc406832705b60b741b881b080eb162c301932d0f8a11ac4138011104a01e440d92e7284e13cc89f878114de01c443b80f926da)) (q (ReplayFast.packedGroup 6 0xba45aa8743166501de03b812995362c3203bc031153a2d0c5998a9115ee411456f804705d22d543a1807904460e5c0948077120609cc1258f8716ad01de03c8a9d168604a43ae8031208a2b7c5488af7072e0ba45aa82231666011c3a1882d00ee2d7434d8a3d1402283c8e18f7b253a084c48f89d122b2241c4b28ffd1c02437c37a87ca825300c48228adf15222bdc1cb82e916aa088c59980470e8620b403b8b5d147a2d646f593a9136e27044dd8129188a227c15582511ee609dc435867111712a7641680770d363ff42c78f2316ba38ac03c82e916aa2a6c5868bcd137a3c145174a9ba6122d5a54cc8d303552a564de8e32952300c47504a8993de3b5a384c6db0dba2074443870901e605a42dc802b07bd0ba65ab82e90b4b1d246cb8c310dae00c4643925f1512135412e82bd201a16945fb42e9905a2d5c5ad8031190e01e43a4930324260e241d782e915be2c3436b8ffd14f64cdc1258f5303aa12d44999017141e38ba174cb0d065e2b7c3a486d715ee00c46b98b3305d229ec99b804704963752544c0310dae1d2499b4a859e360d22540c341244d29f604b80930d25052e0f18fe9029529e636b922f0e2d29d62f78971131529c609a8a6f826e0b8c0c28db494db31844324a6995be19945704a65839e3b8a52bc2e3211128ee1a18a9e946f4a842dc43a5874a4d1a519c08d0b69289607d8f6b264a03d2511c09701264a6250ec09710460af490c49cba7962d524d9c11322ba3aa24bdc821041d257607d83a5047a195241cc819107203d2108c4a90421252601888f38b9e54c2420c6d90f0920e612b936885b701ac5cc82db1811209e4668230904b2da45bd8e3d0faa12d44ee477581fa505a3abc0fd0f824844038464181f206922fdd455181913fe5848c4f16390a2636d86dd01d908463db871c830f08bc0bb4145a512508209ec2cb0277063c3f240ff966e044c65940a79b36007a00bc017003a147c800817300ca10c40c380a7028a363499d86110c8218fc1fe827f05b20b4c09d81e101fe04f422a41c396fe0e3c58a413d83a60e2409e884117f504f609e801f1402281465689ab10662d9c23386a2827b2e149ce8cc916d104ee2188173028a363431f827f26760b4c05380950b06183c64483fd002e007404990311036207c0e88453019a04f409d85b6828b029c2188187002e00740b9858303860844884907509de16e42d8882525fa09fc03582d3182e05142294211838610c40b992e70c7e09fc1698e0682871e4c41e4105a5e23af2053c431002e05cc2c184fb22124a3497382a904fd007e0d68850802f05cc00b933b069210c48ea4017802e0d242c181cf039a17ec4139108802f0d240b980950b062eac0e783e51366084400f80171045007e2c18349012a2eac0e785fb221213fc036817307ca26cc101821104120a3c46c80651046029c3e28187098220ac00f865a814f073c0c380650b0605cc9ac85b10b72035488484df07ce198c28f80a7028a050c4158105003e0a22082c2b7020a22cc8308839163504165c38b7f22261dd4435401f8e9e1cf42c1817326b216e406a83e70a3e0adc20081050eae2804453882f13d223cc5b9801f10a523ce6f686cb16320cbc81048a7970a37b45b847578e7a32b43ab914490732e1c5ba8b05044637723abc73d124e32b41b288391891147e0b980950b0610c43ab8349114e47541f2881725ce4cec88481cd104e13fc4d9851f0406540a413c17307be4754279836d158601c23abc7570f462ebc38382a925cd1d5e25386db003a1d5c2188173012640c41a08827104a4cea413d44f2a86209a412c01d0126160c97382b52212485427792fc8eaf05cc0498583002e017c3ab92e7267644240e788250b72229c27784fb00e20ad40cf9214914f017ca1289b2904b160c253942526b11d5e00b81730b061d5c2538349284a508c8ea47578b06005c02f8173104a475440f8341289e1d5c413c0cf0e360b944e548258b06073c3a98095289e3bfc36d8baa8c53393c0ba860c8c2b151443745758f321e5c0d5446796ce3d1c332806516b50ade7ff924516010a9e11b91bc81670adc0d5409d886615d2018c46b104e00c45bd404b8b1e174c56d8ae1144a0272021c2a700e100c60598a230af2209400b80431ffa01e4413881b16c6185c2f28bbf009600c42ef404b904a01e4021882716c6288c524804b0b1e02cc00b8ffd1672027630b809d1316343c63e89a9141e2154257897a813b0cbc30b84dd0af244c40168a430cde02745068a1318fa26ac7bd84af0c2a42da04ec117065e335437a82c306f60c1449388cd070a07dc8e4836107ea039a025c0b3144615e41978825002e11ac0218ffd00f2209c7158a4916c62d2459c84dd009602744de86291dee38cc74f854508ce335478b86f50586249c687802d14860c146b3837b070a0fcc0fb835c858726a416144dd8af237344b989170856262c4d38a0d1d520b0a059c017143a02cc851447fa7761e1a1a2c385060902ce021882716c60e8c2bc8825002e11ac0218ffd00f2209c5bd861701660d144d38a0d0d4633542bf81d31e550d163e2882708d62dec30b83a3104a005c0218ffd1036205c63e8971068a17b45bb876b1cfe2f745b68b491ade23ca059ca4909ba21ac092814f141a02cc5a443458c2e209400b80431ffa) (q (ReplayFast.packedGroup 6 0x57c0328129016e478c725897c8ec30ebc572465392e617664c594ac8a7b43245f643af8e9a351c0af858f0bb23b1218fc7431dbd0b4618f8012840f2c240708ada82bf163c05b815f1b862a720afc15f142626ac5078981141a15cc16880b70c4e16643a9862700f231f442886670ae625c42f6850910aa0b3c2f781810f1e1bac01484870356178c77a871511ba265c10386db122e02b41dc815d256627da0afc0b70ae61784168858f00621d8429e808702be0ebc329453d816e0b443b085730c4e14f43c788df0a0514f603c86670dea21ac43785730c4e3cfc90789fb0a7a25342f781b3061a328c7dc859b02ff02c40bf815c8ec301e433385730c4e25f44c0894d140221441808854868f27bc1f04301859e17bc0c0878f0bda142426f886f10d61bd40d987c50ec214f4420950085a3251409482d1016e01e433385730c4e0c045078a0d130231f44b88851003e21542f685ef0a121d740c082cf13420d1a180c0b700f2199c2b9862710de21ac7dc841d0f8a2efc180897d1302253450085ed0bde214400f885509be05543c783e710ad0c0605b86270601268677b8b3886032ce477b8b6c85a302dc03c89450252199c2b9862726120c0450089fb188a25342f684df05a206b47b98fb9177621bc37a88950a7a1dac182891719e62682168c74d00621b7c54887cd1ad611c43c287a705a235b412e8c0317650c063a6803110a2007c3c78a910f9a11c44018301204e09741048788928b163c6e1473799460c321a3ca451435087e622894d1a9105f636f92030e621cdc1a382090f8a1f846f293e11f79057e01890ae816f2d8c6a380b7161e4c245b140b7809a163c5708b35136601e40af812920a22efc1f6821f11aa24c41a6858f025241444a28bbf01c20e344f29229208e108c7fd8923049624ec6358f1f15f235640be80b703b6328c474415f95c203842c780310ae6132c0af897d130e1d4c643892d065e319c4ed82150d921c6460390e516c526ce2c78065025215cc4d9815f809a2b8459a803102be315a4d9c5d91cf525de3338ccd1f71241e1c08de70269227e0188c870e9235cc08d484588d6014a2fec98b1a1e31445078e330b36124c4bb449b82de0f7a06ec49b0c3638ca03bd0f91159014e06e805300224c2406e805320a22efc42289070baa2a442fe81b080a7211448385d501ba50bc03b8b73167e2a4458187430062014c25a8b7b26121d3458c83f91ad60cbc44f490780ee2dcc59f8a91160603745a78aeb283a557c58c489f96e62e0413e8c8d109121165bd8845075e454a422caeb167e03745a7807716e600c47b68cbf1606507458c40dd96f601dc5b98a91160603743a18b3e8a6b16cc0d542778a6a295a06ec74d006230a458c807716e6088c197833f15d60e443a68a5500622cfc0238113196e43b4125824f01ba11c45c0827d04ee270440a87010e72234c483427795d6044c197834d0722236c44f892d127204dc13b835d149644b228fce5d208d0cfe018904480ef2dec59f80310e921b5c5488b0300ee35cc61491dd169e2c6499b825b15d60cbc4dc407795222c0c36b87490bfa0cfc03b803116d230a47bb904916324cdc12d8aeb049626ca19fcb7b0dae0cfc01888450ea6145c57585fd273a2e247508c290a722c6499b83890226092c7a981d5096a24cc80b92e9141e1f1428f947510e1211601894451ae50cfe59f8031169e004482887490dae0cfc6438c2923ba2c0c4228b19266e2bac1c48e991373092c089921c867f3ddc0084307860e0cfa2fec9b916f6537c64294e30bfa11147cc49b98e9a2dea374c093087640c21a1c3431d4916263db89b886971624374886706951ba603c86630dd116262c483a30a722aa22c4c6630b123ff4374d4df155116260188ea100ca01e42c1828b02f22ab40188663155e06c45df86e9214222f49c390450a6e1d0c9d48bd31406007c308858917fd22f685080310dae1d2445e46e980ca4e6c03c41798cc6345c03c81790cc6345c1a5cdc31ff905e60bc88671ffa160c37486df00624c24750874d1ad60d2c50e84c08dd32efc4338ffd0062198c3748c291c7105e64338ffd0062198c0bc9050956b126462d90ba921b24341864ab181b6038c1e84aa995522d8a557caa915f12ab65b28aa98cda199403c8065025105e600b8583261e443c99687a905524fc40bc8789232a409ca6c47eb8fd63ff2039c32b0e9e01cc39842f7886e0bda54dc3a11d9d241e24b81aa92070e641118c5f235d1ece40e85b482632d0c0948b5b1666126457b83930e821ecc4f48c4513d631440f683a1147a3c8c7198f171a5618441be80d50cc650ac7d581090ad215ac09893132ab244f47c747b3825220bc5ad45f7aa4a5552174c255006231ec8ff85f705d504a654d8b0d08d62d7403b803102522b7c1748b590abe1f3c5df887d005e1074a3e42e995362c345488af702522b7c1cb82e916aa088c2358b5d00ee240c9d489c1125a30445df8f5f16ad04a603b810f04aa2d5c3a68e1880ef04a45548b4300ee2d4c5488af705d22d545ab874d120e47744948b3315be2f4c1cb87b2955301dc5a9953716ad2a9e2388b56954b1f345ab4aa1901215a42b58f3500252a7e037832905523ed49db490795222bdc1748b55044654dc3a68b331686477456f8397298e397a481ca9115ee) (ReplayFast.packedGroup 6 0x14343ee857904be198c245845b07120b7c3c7825516f22dec2c2844106d614ec7c19525240e103c2378b2716264c9c00185d88b0b2dec22d838908b200ac443920707fe103c5938b13000627ac41a873d10161abc59c85b50e8a16147858afc8a1b4dac76d955489a70c8c3f9955488df270c4b88c7d16ae2dec5a493651a52464c42c80d502aa0f9c0d2436b96ee2dec177806516da47a4220836b15ca07b416f8071232e174459c8b4926ca11ba1b5c25516f20bbc34d836b00ca2d5c2bc8e0488832db412a8b790e7e2ce2177c25516f210cc21a843705de2c9c00981ed03d611243ed8569066e2b94979880b072a221c7c1873d272a09545bc806501022d5a177c433164e0cdc21a8437002615a43ed806516ae4dac20e825516f21b0c362844109a64a8432685d12322221c7c18ae5272a0e541774441886a10dc009844100564bca269c435086e004c3ed856926d61b0c2288b7b08662c9c12a8b7900ca134c57e8c7506565194589838f0b09134e0328435086e004c2b4936b0d861f6c22885e9086609545bc84d30a5614322f4c81b090514361c98b27066e10745bd865f0d6a06845898373074211148f3880b12721cf488844d384aa2de41c98b49086a10dc009856926d61b1436187db08662c9c0328b571012200c9da84410e7a1adc41a8b7b13d61ad46288b13099603546f7848286d7198c12f8b6304aa0194aaa94ab067a1f6c5bb801303ca0dac03e86490256206c91a86c30d8a34542f484d318f60d9c1fd88bb02024ad478944d395fa2d8c03e881b09a609545bc8b13071e0cbc8528b6d0a1a08544f78fbd07ce4bf41ae8589197a1cf44e145e99e16176a1b5cb630cc6097caaa87db002607945bd825516f2019459385e90ea6543c22d838906d615ac9898b130d6a161417b8afc86d7019491a8b2704be55543ed801303ca52ac5bb825516f21b0c015947f26c60e7c1b58afd0a1a1d823a9c065246a2c9caaa87db0026079433194ab16ee0cf412a8b79062a0cac3fb87f30ff22bf4361875308ae51fc2c48761aaa62db23a9d5550cc62bf40329365246a2d24a558b77067a2dec12a8b7907121ad458983a115ca554c5b6850d0e2a08542438599130624146748b388d6b000c4f58e49167117a65b195550fb6004c0f286630bd2116419487f913a517a65b195550fb6004c0f281a700ca2d5c33185e912ce1b0c572856b262619d435a8b128bd30f9c33194ab16ee1f145bd806516ae1844950802b081a0b84589850d066206b49ca85e88c9310ccaaa87db0026079409586c325421924377c3291c0d1ad60328b570af22d8c12a8b7907361ad45bd800311aa24c44c589eb16720e6c41a88b70226372c20f86e389a229c235ac25516f201945ab90350c962ce48cd832f1fc64e54040469d865e46da04dcb7b16c6026c79f45d581ee0a2460444cd89c2186c2f6447b87563e82232c9f3135627a462294f688a3520c78743b798a2203c5a485990b36119424a8ab10da62dda1d7c32b28c90d6e3aa832b283e4a4212dc62b06b50936a378ae2800b00144bc410382063292031c6e30dc203b48bc40619a32291a01ec0630062021c2c7806300c24c2400881290c3a15cc0188d211c46095403c8c29074632fc126878f035a00f44cc8a01141e16341f3825b18020ebc1218f29177e19dc1db425b80de0ca4aac825b083a3ae440443af82020f9c12a807924a6451c5df81eb03420edc22e866310021b0a18ec01f060327ec622924684b71aec2b594ec807b04a430e85730b1e018412a80791302343c655859b0b3239dc01e86ef0f3a036406f8917067225aa126c61d0ae6306c50089811a1e1664a748e76820f088c86540b789321d0c7dd406380c200c43a9830100c2041c031825b049a2bba031c063025218742b9830100c2041c18e8a0113f626ec4c0893308a202dc1d78da515c50ebe4088c450ae6095403c86cb0b2a19dc44a40b78c3a15cc05b8b1116122b5c57786cf075e432a228c61d0ae6260405b89bb122e3e4c197833916122b5c5778743181e0ebe11084cc863b0c04030810700c604a430e8573003e306c3c78bcb0dbe00c43a687cd0d39018e180858f00c2095403c8107109a00c400890510e9a14e45df8e9907120c741d78a011b0a1f1403186c921210ebe0d68e99189e432456b84230ae23a1a031c0310e9a331c18e85390e621ccc34e91e9075e007423e825d012635b40318bf10d6a182a1d7d3af09824ca4668847b089611446e986c2863b1b7c3e684711ad629dc5658ea717f90c061d781290c3a15cc2c7806104aa01e4018831d023654c42ea8677295a262c6878c7d12e2283c2c6830110a11d4e2ea9022875f163c008831d02371b5c3a4803102350ea636b889e863b00c464342d38446319a0afc0e50962233a05bc029004a167a030c15f063a163c01880611cf61d4c4ca4061875e057c18e95092a560d2c03281290ae602dc313803116da2ce477b846f12fa2ddc685894d1a2e1f3ca5685ed10fa0ea426f81cf17de01843c787850f123f7c364881f0dce0b4c8e583cb19c101865b686271672018477b431d8ec20ebc1a5815f00ca04a405b803116262ce42b98627109a2db41978ef7093225f44c0917b129a28043648ef10bda1f3c2af84df0f0a0c747ab47618ec2057c3a990e68ec30ebc58987610696)))) (q (q (ReplayFast.packedGroup 6 0x2c340948b5b020e2d74017856907ee0a2635c8b20805f04a45ad802f16be041c5ae8303083a02fc586880910161e3c39e8ebd106218444f48c45174a21bc33186c31b8a07b453d4107805e2d7c181841d020e202440584510f6a33745aa83130cc6164c1448af6820f041c2b58c60820f320c5a180bf161a04a45ad8b330a1a41a4432873d0c2220d44f58cbb18a22d5c3a3874f16aa041c57b43f7885e3e3a017c303086610dc21a936b1642004c0178569192a202c2288dbf10c100be0948b5b017e2c345ae802f13d615a4747880a86070fdc18180bf161a04a45ad832b0ad220043ff8af700262ccc83484310e8a2d741668b208b2704a45ad80bf0b262c321fbc3f706064dac331832b083a1ada2c9cc9f0b251ade5af886f188e26ca1fbc32b15ee0ca4224844502522d6c05f8b0d147a1b1436186b70c224a845ae8b43118627ac63e8851253e1e3c50b83f7100504f6365813c928715a42b580132626097c21a832323e902fe05f8b5f14662d5a09ec12916b6029441889eb19762d546fd8c7d147a2d640d6801f1bda04f495340bf943a02940948b5b187602fa098c12913422d6a05fc0bf0f8a21b45ce841d16420fec554894302522d6c50e80bf0f8a2e74590886b0cc60294098846f1d7a07940958e3495530cac1cf8454928704a45568b5a849305a41ef4131817e1f145ce8b2107f604a45ad8a1d10da1074052883104922bdc237813103ca2b7c1d0845684930e7c124413182522d6c50e80a5106227c469d890513d202fc3e2886d085221ac78b8131166511be60f8b568263011c8aa8abd059222e205fcf17143a02940948b5b069a28f4554883113d627a44f98c7d196204c455c81f515be11bc1da80bf0aba2ccc026853b15ee011c05489430f1e2a8489e81d314f604da4a1c83113e224144f58c7d1d7a214c288818f11a20b2c56040bf82522d6c50e80a5155220c44f489eb18fa2ae40fa846f06820ed456f89f1120a202c404878f1d7a214c05f83f796aa05863a38b56817f063c65d834d147a2b0c10a82cb11a20fdc8ab8943101e204436786cd11ba0c9c0b0810b295202fa561c18f02522d6c51e870516ae14443a788d116662bdc560c2c719d12ae61f3931310a615ac744413182522d6c50e80a5155220c44f489f1120a0c54194832b06462bdc5998ab9157a2b7c1d089d302622d545ab87472886200c12e87b7143e206c8e34abd82522d6c0928ce9022611bc10a8cb306820feca544ab98656013c191832902522d6c50e80a5155220c44f485690ad6004c989807103ca3d6423781650862329a557c79b04252aa60948b5b15520cac556c9a115ed2aa639e812916b6202c2929313166607d43a2804d0a762bda09ecda302792a760f58f8294af03546594a4b97ce076a519c82924be48e424187e9002528766bc8b5c88df2e94094846f16b510360948b5b014a20cc656884d147a2d4c71585d8874b03ec09c8821264e10341d249e581ea323c42049d383da17440518e85262631d4027495d84da4c4a052c0a513820e240948b5b072a0e4c56f8af703da2ccc785832b18ea1da49898b550ad609b439f8b5f15ee0cac05289c1071204a45ad882f04921bc640582898e9e2d5a124c7c5049102960948b5b014a0e4c57b40a5825227041c48b5b109a1bc45a18e2b12ba2d5411e839515be0a244e989eb18a231f442a885107ce1e3c9b080a50e35274e11e812916b620bc39e951892bb04a45ad895d139f1cfc599495d82521bc45a18b5b105e27ac63e8c511976213471589c1071221541f38f050b32168406a944d20f51bc609489c107122d6c599839515be257475f80fb16aa266c39f89eb13d232ec63e893d188a0cac4e7878f035a1bc442a83e727ee0e946c0881f104251549eb92810b7213c47d646f18f1e3afc590833716a6213c6968b5f0f9e1bc48138808939f03ec42888530c220f9c9fb8a9b1042085487885b893832c34094838f16b526e61959450936704a45ad8af7105e26863a28b32932b27fc19c837e9323062c46844b1896223aa4c1cb5500ca2dd24bcc119070206ec8c440e58b3a52740724947906627a464e82e31d6206aa445c32f106627a45d28c45218e27ac65e8c7d12e62b4c94f83811d6245844459188885b10b416a8946818b20cc0624945940227ec4998c4511bf21bc74d48c7983e287a44fc8c7056911061cf844090af1f34403484181ea28ca3b0c0ef02951c1e00b8707069205d41f291ef055e004a3a9ccad08ca0b0a1dec3bd00e11ad6195845518ea4a440e08c1e8cbf1b2c04040b993d625c463e86171e7e264405c407390521f5436b80728c93515453f46039052287a2f4c0310e9a11c41838d6b0dbe040c5fe45d9935228045078ed50d42214442a86030a1e22aa2e2cb851c262baa21dc80f0d9231f44b88dd8806b205448c89171282253c50083c10bda21641478034887310ec21c80130fb61e942ec8be50aa217143c445d98f4a205c3c385c58796217a019c40706823aec2e29431032e080c019458595ee0194582453b8ad215ac998931318ea07040f58aab139d14363c787a50f6a2d645aa873f0d963b0441a448b95d22cac5a68b5b162e0e346eb446f95be2c841ca946e888308f4a65428985124d3a1b5ccbd13d646ba16fc2ef09a61164676806516ae0bbc26984590056) (ReplayFast.packedGroup 6 0x294426802f02522d6c1d08ebf06e62d0c71580d51a51194633791510bd6243a210c12916b600bc5a980a50c9611444f58c7d147a204c791857b0afa234c1e984211d7e2c848a885eb03551086017845113e632c44f48ba513e234ec0528b5315be29ec5e88047236e437c881830c84572e9419c824f0da623041c18973053219420fbcaf708a227a45d289eb014a0d3410a86b70456093c0fb838312e61084328ca7b1e463afc590422b82522d6c05286c50dd628f4328822b11a623c2362c79905963e7235bc12916b60cb419b8b2107f646f41bb8adf14f6295a328c21502522d6c0178b53014a192c22889e91a162e944f58a3d13622d5c928864f8cde3af47ce862d0596243a325c62b0f2e3af2210c02f08a227a46228b531a5a2d7c4f5833713622bdc5d289f11a76029451e897316ae3c8c2be864b07ce2a6c56f8a7b17a2011c1c190df049e0f4c210464b825202945ad8f9d0f1e552a2f5c79907de3e722eac5b31739165e39e812916b62ccc02687450e7e2bdc5aa839f0656399a2c9c73d02522d6c59987450e7e2bdc5aa876926c208f42ea403384ce320c019420f88223e9a100c201041e198c7688b56841f04a45ad802f19062d74052883313d2342c104856f16b207c45a98a3d0b8e083c586883313d2342c2e38cad1daa27cc4d58ba513d632f463e866f0bbe045c19789db13622b4c1e9890f11d24412107c20902522d6c410856f16b229ec10780fb07423afc57b93251642554c5aa420182522d6c0178c8316ba029441989e91a1631144f58c7d195a082440c856f103a2d645a98a3d16be44a47c492c71daa171c2e187c501222d5c2d984b5161a15d439d885314f608041f38a9a8a6302940178b53025227b45ad420984122d5a286cf3106da07240ca80188413143477d850d0fbe20a4373801d041226bc286c02f02522d6c5af850d083a14c45ae80a5106629744f4453182522d6c0178b5316be143420e89ed0252164c5ad450d96be04a45ad853116ba14342c9c39507260e3c56f8af7161a10441178a9a8a1b2d7c094850d16422d6c41989e9005e40145a945318eba11bc590850d8f9a3882237c337084602940948b5b005e2d4c55b88330ce627a4236cc45174a113e86388ae841314640e7820928020ab2181c1c90dd104f655f909682631d142878513015102fe02380e8805f00bc05f87f1086a2d741818611027a04c4361413d805e04f44258b5e827b00bc05f843516ba0c0c30880a502522d6c09e8530886b1fc43f987bb19ba318432881eb08b21b0c1a3c311039e15640094303814a02fc3c7812911422d6a09ec02f0263079423740bf96662d5c05f8b0d02522d6c1c7802f0f9a2d64098813d16ba04a45ad8b550e7e02fc586830310ca29b41f384010ad62c8498c844f15ed0c0e0948b5b0e7e28f4308864b1e1e2d0c15d8499106a27ac65d8c512a42378c45842899f1a29b209ec12916b62d5439f802f0d362d5c3e6813c826300bc0948b5b017e2c34098873d0e8a2bdc5ab832b110a307c4068b5d025602941444131826235dc5ae424586560912098c13116b200bc3e2812916b602fc5868a3d014a2d5c3ea874714a62d7c0f290611062198c4f589e918fa000c6228ba520322c8409586c30c223af442a879707ea084c2368161865e431a098caa5005f10d40988b590f4600ba098c131005f2d5c0178161086a0d6c57b830316ba02fc586812916b61d1c5298803100a15ac1948b3300e21d141668b2102ca0d1c84b4131805e058421a835b15ee04c40948b5b06062d740178161086a221c0f584590ffa1ffc191878f0eba0d6c57b80a5017e2c341668ebd164218443618b570f723d0c286881b057a4cda286c3dd11b2258c0098f451c6110d61818b5d0d362d5421a8b330a1a04f609e8b588a1b02fc586830316ba00bc5aa843508a227ac0018b2113e224140b080a50a1a33dc2c982af055215a42b58aa1002601c4195880102ca0f7c183881b154d164e67b8f3116aa04a44018809062a0cac57b875b044609bc36f824b0f0a09ac1ef881b069211f439d450d817e2c34017830316ba10d4599845113d631f40b091c319761a6c51e878f1f06214c42881eb08b20cac57b8223013242ec09d44358252273c5ad416186062d7405f8b0d02c215ac97e8b21000627ac21a8451814a04a441a8b5a886b02fc586830316ba05842b592fd1642000c4f58b33005e04a45ad874515ee3c2c6d68ade82c30f9c1818b5d014a04a45ad80bf161a05843c7843516aa221c1ff9201164110d621a8af706561bc221ac30316ba02940948b5b017e2c343a082230e56270a0b0c3e706062d74052812916b602fc586869b147a200c404873d06562bdc418889b059a27ac5908c7d197a4bf4429850102c22d5411191c324aa37746f08f850b2e1f92181c3031aee2d52181c02f0606143422884350d661ffc22c44518a1a00bc0948b5b017e2c3422888650f1e1e9466e8b5903d61b2c22b845907120cac44c8af68a1b04a45ad80bf161a0f9c2008c61164215ac3dd880310121cf41958af70732113e111909a86070c0c630864f0ad61eec361844f10110c0e181843519ba1ffc7a844358ad641a453688011ae10c0e228886506263372135c2af055209ac00984ed234a17aa083c1292a822d6a017c12916b602fc586838f017e)) (q (ReplayFast.packedGroup 6 0xac3df40c781ea031c1a3800d083a00c418b83f70866014c03c83d51a22164c36486df07ce4bf421f929509da211c2e786911872159c30b94b287ab0fdc0188fb10dca13dc1ea87d10f19164e219834708620fdc07a8031069234441f186df05521dec3c1877f0b26034c19f81208b2703cc03885670a96164c95086908b2700c429685ad27d21a422b3c5672799031e01883411f620feca169253018e533a298c5cf0d7d0d1e0188583221e160c1fb93a109f218fc973860f25fa0aa41a383e3103e3eba270c0f50ba63ce225dca011a1e296a228c969148d10e64c48070884300f44224365804a009c1b2440d8b6254e42dc436381ce0d8a205cbbf16550efe03c8b868637139427083d083af1b9c0eb42c58f821c2c3004201901e1bcc69541fb840203d20fbc31b093904a636d94b6820f21f45f48bc2814b1f3c3d2885f087221f497d840b102e2fa47eb402f866a0e12006cb57084200347688b5e801b07ec5ae800d161a04a45ad80a5106627a45d28c4502c200bc5a9812903f62d745ad80a5106627ac63e800d161a041c7bd8a3d16b2096c80c821313d231147b9842d0ce20c32083c00d161a07ec5ae8129005e2d6c0528b57084220cc4f58003164227cc4d589e9188a31f45a98a3d0eba11445af8f7b09760b1442983e707e608d410989d5020e3e0c10481f717fa0abc2cb830d0fa622bc2978cc3024a1074206801303a6059408f81d083ef04a45ad802f16a607ec5ae80a516ae108441989e9188a1d740068b0d13d6000c590845116be12ec51e8c7d1ef60b1442983f3046a2754104859303ed0826339934910d507de083877d16ae10840068b0d03f62d74094802f16b6029441989eb00062c8422887a7147a12ec5a98c7d1ef62d7c162885307e6084c2988e2b03ee18443ae89f3135627a4622830d0fa622bc2978125083a490c89c827e820f28f425d802f16a604a40fd8b5d16b602945ab8421106627ac63e800d161a000c59084511ef62d7c162885307e6084c1f385311c5608243e686df0eba27cc4d589e9174a31147aa87850f0e09ac083832f218e0c34457852f198610741df840d03a60f7c0e8847d10360424920873a858b00bc0fd85311c5608240068b0d16ba04a45ad80a516ae20cc4f5800316421f3436f8a8f18fa1e3c3c2865123862d543a39027058919460068b0d03f62d74094802f16b602945ab8421106627ac0018b2108a22d7c36f87cd0f1e1e144f48c45174a14c471582090f0e041c1358f55109e2d4c25d8c7d1ef61d744f989ab197a28f41188213143623ec2cb830d115e14bc661841d077e074c73881d104460874084825303a9165e0068b0d03f62d74094802f16b602945ab8421106627ac0018b2108a22d7c4f48c450b273ff437a453189762d5c210800d161a07ec5ae8129005e2d6c052883313d6000c590845116a631f47bd8b5f13e626ac4f48ba5188a28f4232885110aa0be4167821302c20c3225dcb570842003458681fb16ba04a40178b5b014a20cc4f58003164211444f989ab18fa2d4c31588510a1e3ff4350445188664d4a210c12903f62d740528b57001a2c345ad845108422d7a237c0032035114601788670d2110b64f589e918fa3114048886a884320cc4f580031ebe2c82133c32b0e9e3e620fdc26716ae00bc348875102522d6c0068b0d005e2d5c1338691071e20cc4f48ba513d60cbc4148a3d1b8a0dfc08c8117049607ec128824f084210dc349852f28020c34364918f07a510860178b5704ce321434841fb96ae00bc1338691001a2c340948b5b16a60e3c41989e9174a371453d811702320cbc1bf8d0b13d624f465e8829147a2bdc1d5842110fa3bec9f78b5903c23bac1f3840103f62c848fd84ba88432d5c017869102522d6c0068b0d071e20cc4f48ba5065e0dfc1258437068e1a4c2aa8f2684cf2d5c7688b5f084204a45ad802f085a20cc4f48c45156e2c84437841d1906099a216c00d138110865ab8663005e3b447fe440d9e620d241ef83dd02de0abc1df42678cb2100475d82671f4e254c89e950c813b1004219809d10fe21f49f790a70fe63d32162c717100e0cac120422b8f0a409c40341f7841203d2019c3fb06820ddc1b9839f048500365ab800d16b21f34019882924be2acc98b83be806700345ac87cd0dbe00cc5ae812916b6029441989e9188a32b41a6802f16a628f45af846f16420d041fd8ffd0a6210342ec94f1083a3afc3088a81173e29fc1358d8f1fae1e1445f806d227603f485e90c4806700341078b58801b00342c98596801b04a45ad802f0eba0d345a98a3d03ee2d5441789eb13d232ec63e8ba51a1600345ae80a5003e37b495386c50c9638ac31683e7042a2a6c4688a7b066e26c41c181f3045500360948b5b03ee2d5401786cb0eba00cc59083372462003479141f783ee441c5ae41f782522d6c0178b53147a029422889eb13d231f45d28d0b0c9607dc1cf8f09047a2c8419b89b104561cb479186550f82357c5ab422ba2a217ac0d5833711a619420fbcb3315ee00bc22889e91a1631144f5875d014a2d4c0fb822b084210b416283370d6e2d7c5908237047e10cc54082b514222d5a216c129005e11444f48d0b16b62d4c33780a50c962e944f58c7d147a26c43288b210dd22b7c9518a7b0bbe2f4425c91b70cda10b2374c3fb0682) (q (ReplayFast.packedGroup 6 0x31a0b7cea915a905961a58e9082373aa456b40cd8cc61faa063c42126122cc48288f23116a2bd40608b4b1616046c5a386cb0e864af4061c1ad10890306422803d018222d40618845007a03048288b490dbe00c43e6874d0e5e1cc40668732818711ac029803d018222d48288e2b00622d240638079206e030c3a4817d0f9a1d2436f80311d6a32e4066c30723561e32061c0c108d6014c01e8b490186031e3ef82ea818703042358053007a2d1c45a817920a23c8c57a80c316160e2c19791f3001a38ac3ae807919ca0fcc1fa8b4514722cc426e86cf0d9a031c214842b111e22544d240c790de26d45078a0d023224cc6878c7d253a243a061c46b00a600f406088b520a20d041fd8f29285a4eec7d483dd117604040c9801b1e5e03b2060c317019a031c06180f506da160c798815507ce14340fd856f0182014c0bc8d1700f205bc0b28c7282df1e3ca9394f082cb01e40bc87c509be06742fa40cd818e030c07a836d0b063cc40ca8019037a0d1c28693b081870304018910f018603340b7932c819b030c06380311f621b941ed80cd0f1611dc0b2924b21a9059606180311f620f6c37280cd0f1611dc278910f03320d040b2840d081219720ced27710d5059606180311f620f6c37280cd0f1611dc1a085cf0b6e54b460b40cd9f06030406181652659030e01880c1018e068c7d8834101861de41f0802b019a128c13f40cd8b7216c40cf9538818700c406380c103463ec488780cd033a030c2db85b90812173c0ee40c38946030c03841dd8062066400681791f6203043e285a90cba13c454284b50aae13143ef807912d221aa0cec031018e03040d180cd1f620d0419f8c1683330f5c5d740cd8062031c06081a30dca443c0ce819f034203e40cc83e10e0e0334157878103ba16b41ec83cd002600c49978d72879b15642a686be83bb00c406380c103463ec45428a830aae173c26280130fbe0f920cec031018e03040d1819d08ee1e0492585b8833b03043e78031018e03040d186e5079a174c06685cf221e1e2c1eb8fb1079e5244348819d034a0774996419d8b52067454281d10aae01021e6c031221e031c06081a30dca1e2c1eb806b0b6a4a840ce83cd07b31f3c34881d126590f3600680c102121f3c3e28d6100f1068e1a48e691a21030e40f834908ee517a060c3cd01820f6c1e783490682207c01880c71c420f5c00682af055203d418b82eb00a6030c0bc86910346174c06683d90b5a305c0cc81d1002613dc3c28a850f1e12fc21f861716c50f6601880c1103e031c71080f5079a0aa41eb8349079e0d0406181a30ba60334175869107b60abc1ec85b909761e1427884f700e250a402044bb818e388407a83d90b72184401880c1103e0f3415483d706920f3c1a080c30346174c06682eb0d220c5c029817907b60034157878f0efa14ac5428071033a074400984bf087f15e495f94ac87b3031c71080f5079a0aa401883d70182207c1a483cf0682030c0d185d305d61a4418b805302f201e41ed800d055e128c2d4847708ea01c475081a504ba077486780130ab615742bc94ad1a1e26a40448b6283470c5c01883d909462e340d180710b6a067442187fd08b10f662d88a870a5614743c241a38062128c5c68071240e1ff442140c38062173c9508d73208a16c42da8c17171a1ff490340c18062031c71083cd07ae0abc07a8fb123ae340c36f878301860f7c0d1843f0b6216d489385210182130c17583d909764d7434844bb8ab60744020443f88d6173c02981790062031c71083cd07ae00348eb8fb10346138406186c901ea12ec06994cf05d601e421f804b8b9e044c0258ad6887f173c0298179087e003225dc5cf00a605e401880c71c420f341eb800d23ae3ec40d184e101861b240848121039a220c5cf843f8a62185c28c8b0e8347031c06183df07ce00c471080f51f620f341eb800d0552184478892a100a6068c21f80d302123f4c441807909762152298c07900a605e400680c7173e146451681bf131a20ea28cc32f089b15e48f285c6887f0f3415781a3008200c40638e2107ae0aa406183df25423ec406085ab05d60f641f2c69103a10f66018844d108d068e01880c71c420f341eb82a901860f7c0d180712542475c3c186df1f620bac348856681870f3401880c71c42475c36f87831f620f5c15782a902d205bc038801301864a8429183d8818700c40638e2123ae1b7c07a8fb101860f34154816900e20abc0b780130f060f5c3d985b90b9e14841ecc4c30ab63cec34843d7855e0aa400b930f25ce004c2a891ef0c520f6c95843cd818e388401883cd07ae3ec406183e487af0f5c1e680c71c4203d440f834106921e3423b85b10ba6305c87d89e687af0f34063803124960f5c03883d505ca0f741f08341208a43ea1ead2fd19ed0f361e683d507af14ac28e878887ab031c1e6924b25fa3e0c67b43cd818e388407a80310b723dfc9f540c78062031c1eb83d51f6205d407a8d0302d2030c1ec83cd07ee50b43e88ea11f064fac54f87891a4a16e21eac031018e0f5c7d883d9221e1b9c2c18f2f00da3c746348031221e10cc2c18079018e3cbc1eb83f7032e066c0fd856f0dce3ec41ec81551806146426f85470a623ff42fa8971141a53c2063c031018e443c15883d5260a0fda1eac0c724a60ffc7c143478562) (ReplayFast.packedGroup 6 0x205c51994ab2aaa4f1401f82df0f0900fe3e7955529564f14a6b8689007e033c80f8483103228cc032924305be00441c483230d16198c0328867293e20149ef89430d561cf43ad85b107562fac087883513d2342ca56410f8022122c5c240cf8f9e019436c87a3021e1e14067899d023652acaaa85510d16527c921894314c5046e3e780cf0db21e8c3c2811b05dd033e0a8810f0f9e1e8c0eb86d90f0a09ac0328433133a31eca5580cf121505460a8817902de1b643e787a30f0a043c032800d03321cf43a38755204e067455f871b0a365064a559191276a107443d8fed00e2206c7f8883513d22e946858579295a29a445b828a833b1b643e787a30f0a409ca4f41998f461b6438b8d69222d054636c87cf0f461e14087902705fe1b643e787a30f0a409c0bc810f0eaa013ca55949f145646449da8809157e0acc224871b02460544a0c85ad029105e636c87cf0f461e1408780650aa229f49218dc882df1b643e787a30f0a004408d8b78829f0044032800d0af2119c5c28ff70bd9046e41489dd0e8e040a087c7a31429021e06a81a480f30d2424d40698f0e09ac3c2403f8bee01f201ec7dd002500c62cc859b01be25aa00bc01114a22cac5bf815b02ae0c6a008c03f00ca00f403c80112612053c0188e23185a005c5df8ae515fa2d8c029c39121a500fe0068579007a0044984803f00f200c4616846b00a60d2c0a78e23002e2efc572871f15f900fe006857908d6014c00b8bbf007a00440a78031185a388c19b93090696021ca568ae515fa262c4c983910226443449c83810f9e39ba01ec011108a00f49848b48802301a4008803f20a501a600883a9007e11ac029803d00221d348ee8add02f201a457a804716160e5c00b8bbf000624040188b4723e6302c3a182731252092c5e9847110922d2a034c0110e9a47740268031190e01a201fc0311d42004400b8bbf2a6e00fc740800c807f0044a9b846b00a60d2c01f85e92a7e005c5df85e1021e06fc29e8ad6821f17842358053007e00442f481ad0a720e24a9f9537002e2efc0018c4f131628044dd8927023630444e5822302dd00fe00883a900621d2428b92130712005c74c8c870dae4cdc125803f021e066400880310e92484c1c48017190e1b5c99b824b177e20b482785a5077d066600b8bbf1262000c422410f851606fc56b8f690bbd00fe01880110e92321c36b93370496484c1c483a9002e2efc032846b00f2014c211904f0696216a008c017177e00c4087806500223a8401f8949036100fe0878065002200c47508017177e066401f863703610666087801100623a840328017177e173c0d8403f821e00442c18017007d043e2108b4908d620b40ce83bf021e06640068017177e014c5898ae500064efa0cec199001a005c5df846b00a61794589419996c62c4c12a8079108a10840068017177e00c4001898b0af219dc5a49045295905e60bc8b31007a0e9a0bcc017177e00c40bc8b3504aa21148228c2d0b9e01e44238adb1d322c242118389000639320bcc031208a2a445798adb02260e440bc800d1486262c59c846b00a6005c5df803100064c345844179802e2efc032851f00f1031e001898a818715e4060c0650019022668785d880c70da48e74041903e018a00bca91002e2bf4061808908d6014c1a5803d0082005c06083b500620e2c5bb8a491692411459c8ae5008e044c063806500f2033446b8d0f026a3fbc89880d7097224cc0b2c38b065e0754914869d0283093c1a240cd941e0aac70040c7822600346d886171d52262c4c9897111b624e42f785ed026a22dc34e81b302fe138c39b40c38112005c5b140898062211401e8089116a0eb48af4089811201041a680c10186173c06391f722e5031e0188017108a01040618d730e7a03040068afd0af2031c9ca81ad257a2db2063c03111e6030e422803d002e2d22044c845007a005c01890451691010602080171626211401e8017006230b45a44041802e2c4c0188ea108d6014c00b80c106820ba479483fb074632fc0438c2900f20854a169395035a4eec39e8b6d0dfe26dc64d841d08ae0f840de80408097080c8b24041828207ba011c90d0535005e5489309002e1e3c01180c70e9200c428184a70dae29e499b8a2304b9008e00b80c10185005e00b802326122a4406385831179008e006846b00a6005c0638d311ebe1d2436b817926122a4401885170a724bf40668389266e092c183900d094e288c12e81f100462b5c5878dff1e7d008e03c882d065e008c02086171e7e4cac5dd89fb128a24c44d38a0d1eea253420e842b05f20f841828155112217ba020cae1022645740b2401782f2012c00680c7002e307c2c190a10e9a2a44020880b29ca152482b4041818e14e400b85830e9a2a441918329088a112c5ec804125ce4534123404b81824c2423580530096214450089bb1ebe01e40bc8a910112046e235805316ca2c3c57c8b6127521d0c59a408983320304984846b00a6012c4288a05135627ec6228a011a1e26ec2f0874d1522199c5dd8f730dea1f144e5816f01120be4815855d05ba0ca440189d70f861f2c28082770e864ea408d41998e9a4124063417d97760cbc151404b8e9a031c01885170bc205e4235805315164c2430b8b0f065e03047e686cb018e3d7c6638079019a012c2264179aa6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec19c81bf065a0aac139829b0f1e33bc12a86730182160c1df83a90cba18b42ba832708be1a0c1ef800d0bfa15441fb468382da05d436e82371fc20a94356465d865e204c155829b0cb919ce19781dd072e1e3c6778255037e204c15586170ce631ec0aac3a902aa29d47544673872e0cbc0ee878f19de09541558617037e204c14d83bf0cce197674185d88c031d1c0ce408983de0aac19781dd072e1e3c3008cef04aa189c1fd81bf10260cb432e81ef05560cbc0ee878f19de09543138089037d197632e83770752190c723815514e919760f782ab04aa189c0ee881305360354080859b18f626041df86598cce1762300c32f03ba1e3c3008c1504a9180630881ef037e2134300808981820efc19782ab05360ea40448e468caf137c1e740078f1e1bac1a380071e9a102a328c5db00e1190e7d49421009518fe049804b1f79152e200916f263221943eb84a0800f0ea413986eb068e152c3218651000e0672059c85f10ba176c6304007877e1e543c986cb0f1e108c31f80070ec615c47cf4007800e077421186cb053602cc43887c50f8e1f248b782df056e088c32b83eb186e436232bc21303560c3443b8917102a24fc49c90b9078d02ce5078a0d215a24f4510832707820fac0d5400783ba108c365829b000e0a6410e902d0ae602cc8b782df056e093c54b8ffa81671f1460f8871034e283c5068927127a436405983c68ca30ed41cb46438dd6190c1a34647872e3efa322c3cf27ce00322a5c6eb068e152c321cc8303dd152e3758273068e03042b986cb0f1e18fc0ee819d055603043098ed1190a1f5453e81cf0026152c1018803063e1d3c16f463f8f1e305231ec7e913ba155468445318a622baa31dc30704ba1e1c3c6801d0f62154427e4637905e18745c9415f822e0f4a039c15f0c6e0774584899b10662c445898073056d057e31b8b0f018227a46858a43022e3aa42bc828b13d625c46288a2d014a2c5431d872d1632320c04e8b0b160e3a643098e0f0c3241940af463b961e28b414580b88c73232c78582b68c6f28cc58940b98af227ac05c8797265518a61d5845d033e0532307caab118d010636b80408c1b1cfc77944918ae2268a08dc80f0235015e02b849083fb20440fe45778cee15da000c3330001157e3a7855e8a6719b4299460b90223b92304c57326ad01a60eb806889c3207c270460780d6544a2f0c5e10d31180e2f0865c8033178400c401b8bc2006a300c5e10cad17fe2f08e8a89fb178427e400d8c1a00322fec609001917e6a43800c82eb05d4006416b82d600322fbc5f9001913d627a800c8beb18fc00645e98c8600322f2c647001917762ff800c82cf059c006416d82da00320b9c173001913be277800c8bb7191400645d78d0e00322e9c6830019173e31e800c8b8b18ec00645ab8c7200322d3c637001913e627c800c89d713ac00644fb89f60032279c4f300191696727800c8b07160c006411b9022046a2cbc02514151246288849084e3148c1384593866224ba2bbc5790bf90d961b2883e800300044cf456f8dae4cda2b3c90918a905861c781608ac30e348c3455f873e1ad22acc0971dd9155e426943881e35154078454d903e1c2229ec54b114914e62bb95328a63308c12a451fa962095228ecd7f04a9146e4bf82548a331d5449244cd8ae6133228bc39d1aad14360128ab081531d1405445038cce265a27bc02912d5138636b9178844f009c11344dd905e095204ed26d0139130e1d089d289771b5c6af449b868222ea00ac8190029122e1cf8e9283d317440f444838dbe4992240c6df234d11de3ea8602878b1ebc1e244719a820a6a0efc0a503bd11ae36b848088cf3064101444b9a6a0a6a21fd461033110ee48e81ee8843339c205440da7fe0efa204d27304a90f967f283be87b7340414d43d988ea4dca1ebcfff05bd0f3e303800c879b182c00643b98c1e00321d9c323100d090e1ca8ae481e301c407894171792090a1d6d45508de0772008c0110b89031600880c4838700440e142b780220ada1d4c01108cd0e9e00888a68747004475643978022169a010c0110041022e008808a87170044889434b80222aea0efc01103bd02ae00880aa868f0044a8d433f802248ca18bc0110ac10bfe0088faa85d700446c442e98022175a16fc01116010aae0088b6685370044528427380222dfa135c011076509560088b848407004459e41fb802217720f8c0110bb507be0088b4c83bb004458b41bf80222ba20d1c011105506760088b78833300445b8419380221d6a0bcc287075601320b7cb190c2e2c3a081c1030e61041e2bc8e56814b0044052806502a22de2052c7cf014a1e94699885f08263184083851d23d9033e39f84991d6501960c9816f019e054421981792956198c5898065001a15e46808b7b16da0e3c197883313d627a46568c7d12e647049958ba51a163b5425786cd0f3619bc4874193807e05445b141798f9e157c40b8a8f086638840678c7b006601a40c98f8282df00fc0a88b6302a22c9c032800d0af20544032800d16f619940a887cf019e0194006861702de05e44d3873d25e21a84195933482f30194006882f13d62dec0b7c9710bde31f421d8c41077225ca0a8c03f0f9e20a47688ab3262e1a4a08dc6cd0d9e243a087c0111f662caa01fc03f14660bba01fc7cf0906) (ReplayFast.packedGroup 6 0x5b40064399869a0e641eb4615919607741c681be8c030fdc1ef459f82ea17f22a9c50f02c50c2e936840a82af16ac2e78070821715a42a9831327f902be3a38a52813f0c8c1858808800f001c3c7809f015e055c1a3810b07f618042cf863d0c29167e2d585cf2aae167a31ec3fb03da0e842a483f708ad042e00380af02ae0d1c3c7810b0b56173c97e8071065218042cfcf95101a0fdc6b8410b82ae001c0578347013e1e3c085841d0b3e18562d7860114a606722d7c5d703ca0d2a2cfc1ed0a92167c00985d707861b0c2b592fc8b3f07b419191e10ad651dc0ce45498ad2174c36143c382e6175c1ef88210bf907ce135845682171e3c00380af068e055c6bb82550b8a077419780c1077e0f0c139809f03de0a6c2cf85af07ea21b46158575141e24cc8568381021215240df8c67021607cc193454983da06743008a5302e6175c2a445c583ba0adc1c68755065606fc7ca83f71e1516be1978d7704aa1e5c3cc80c1077e1e3c2cf835f02aa15c4197916c82ab1b440aa459f81820efc4918c45174a21c41c08663021206743a38a5302e607942a4c43103a10d1e0ab80af000e1e3c1a385c51d19131e3a3824682af02bc0ab825524da001a0aed13d0025055e139809f015e0ed40f78573035a18740ab83bf098e0a6c2ba88dd0c02001c3c7819d14a6069c2a489710cee17bc2f6815d0eca28822a4c007098e09cc14d809f03de06b40ab83bf0aea18043c783c3033a294c0d3898b141a080c2b9867710e200b42a2c42905c5131e0ce817b000e06b4057878f0e8e294c0f284c70dde01c2263c007035a1e3c057874714a610c40f28093212e385402584a528da0d244c243c3800e06b4139829b0f1e1f140ce874714a6201440181a7065215ac2d9807102f615d216dc7550656079466f8e0682af02bc00380a1033902be003878f05b60d1c05783bf05b609541a383970816027c00382730f1e0f0c0ce874714a6055c36886d30ebe1d9c36b874708462e740f7829b0f1e283c5068981127a0f1c1e08181109e1c542ba8487064e02c42cf4157834e0a6c40a89171282283c0ab8423078e0f040c085d50ae911f60b383cc8787027c2b881ee85e311f488c42db800e1e3c3f3885e852b28cc0ce4157922e283c3b18b9c82ab1b4c286414b927e283c1e183c102b2055c3b18297035621c433d82e2813f1e3c0aa809f1c2a067204fc155000e09cc3c784a9013e09543cc8797029617440df829525fa4c4c20581dd00060e34498946f05b50a5610182f10ba206fc2d485ad09520a6c388829506560ca416f80710722011c0bd81eb034a084c47482db02f61c44089869b033a294c0d3816703b6316214ac1131f2a20144068c890d5e1aec22c845d067e0fdc1888389077e102c009946f038e24dc4d683cc82970554003878f052a052a187c1eb0d81052e0a5819c850f0ebc3aa832b133a0134212830f050d052e25484a70dae1d1c84b8a5303ca131c32692a10b5e14648d48329217e013c22e814b04d5131e52981e501261b0436390a70ff20cac99483d99a46196a14ac00702aa1e3c14a84a90b06169c2da8f7905e3425c0ce42958f1e0a5416dc3bf015f06743a380ae852b12a404f82552626077497e8279881600ee0018a0d00750556003878f246e0d1a044c75506560bc438a4007833a001c0cc86d701120efc414878f02aa1d1c84b84770faa277413c8549147d09e616d880704f254d20aac007033202241df878f08d61b5c4148747212e11dc3ea82371dfa097431e8c71147e201a044c007011209cc14a81ef033a05540ee83d90f1e066436b87470e2a121c1d485711c6619444be43d985561e3c308862704aa10444314155800e09cc04482950c2a102c0f782ab075215c40aa865112fa269432e8e3307b2151435090dd10d61bd413b84c70ebe3ba232ec78f0c22189c74682548ca331144ed875f10d518566ed8007033a06643c7874b0dae45bc98c87d7147d05e619581791a850f6615583a90c290c863a586d70fb20964190865b100e0f6438a43ad8eaa0bca14ec755101a1094402831106160f841ee816d103e35f428c4295800e06643c78c83052a06742058255055634c43a3850f075a0a740ee800324fd0eb63a3850f1a621b5c205825510ce0aac1d483ad036246a4a838ff1238e0e2486981be852b320c12a800703320224155878f052a0672124c3490e8e1b5c28c82f304910a563a3850f069234c497e86d704e60a6c3018f0910720cac28c82f303ba3c540b480f3019a0f7c0698933083a10c40848295048d180e69887470a1e4bf484b8603086210bc60f8d23048e4ca440146038e8e143c1a490971ece143c1a486d715120f7c0b491a885e71b74781402385e6008a287c6db094e1c5222fc6d70e96483220bc755047a341c162871c854b179432841558a1e1454289903d22c502261cb832f03ba001c0cc8089237a08fc1d083fb065a0dcc78484db0f1e0a9c26c928b094a180438a408990260cb4003819905561e3c0df8397065e07741fd808908be1844152841702aa190a20bc78f000e06641cb832f03ba022422f8417054a0cb4a1886030f1e001c0cc8397065e0774044845f054a18441fd81bf10260aac03785270a16055439242a58bea17a4038823f0d5a0a9486281290119117e044800703320e5c19781dd07f6)) (q (ReplayFast.packedGroup 6 0x2c1c9b18123105e4e2c4f589e9127a311478f83c121c621b465481b505ea07e2091c38f08ce00ac15b873d0e7e4a44589843f183e1b5c70a851902ce175ca0c83cc817b28044fd8cad188a20bc436873d2a1500ae30a82b707121e3c05e843f065608a40158467071e1cfc58c8123161e2f14a28412380560adc1c78073163618541148b19145a02f421f84670e7e1e3c0928265133627ac4f48415197631f4622885110a64a746f986110c5a10ec2c18035090e048c7c181c3254e0b2c69688d0824703e42dc40358dfa1c1436782cb044d00ae15b8615045202f43c781dd065e095401582ab055a00ac1558257056e18541148255017a077421f878f006a048c21d4035856e1854114802b081a00d4155825503ba0e2405e832b0f1e051c3d38f8303ce03e435682e52a5221bc1f383ed141a102c99585e901d50b963318667225217a41e7913f0b75051e15b8615045200ac206825704aa02f419581dd087e1e3c0e1838b028d07f6214842b0fa5051e1558203065e0a6c1c483a9033a03343a78917137625842bd857d0e0608541aa821d051a54a41e98045085210ac870830c8247189c6f98a01137626042cc85a1101e0d64381403580560adc30a822904aa0cac3c78389006a02943d38f83081a079c23d86ad0d6d00d612b82b70c2a08a412a8389017a0cac21f81c3006a1b548a58455028e01bc1f38f250e7a1d3ca294035817a0e2c0e1802b0556095c15b8615045209540ee829b087e1e3c20e83a9006a185c060840d019a54a44dd83550e0500d601582ab056e1854114825503ba0cbc3c78851020e27ec0608c4519aa1032015c257056e1854114825503ba0cbc1c480bd065607b4785945105ca00ac19f843b0246022c01a8f8308360e2c1fb917b0c3a152201ac61507120adc05e81dd065e095c19582291e165144172833f0876048c045802b07ce10740f6825504060a6c8f483ff032a00fc634840b081a000c498895f06ae1b0c2ae87fb1e4a01140ce84d70dbe12d432d87310496206481285fd0b82187401a8599130207f21abc6af10160a163a7819c82470caca28802b05ca3c2c0f691970d821b1c03881cf0ad21fec3148aab050a048c971433f83da1744051812d00e2073c34b425787120adc30a80bd0656121c055825703da51442e882e5014600ac80e807084af02f415b8615045209540ee832f0f1e0aac12b82ad8182029430b838b020d0a5e25c85ca84af103415b8615055608a412a82030f1e095c1f38853140227ec5028d0f188a26ac1d48cd5083a0dec36a85cb03a63b1a12bc389056e1854195845d08aa074c0f0841d05560ea40ce8cd50e9e307c509880b13563e02114c32b0c79068600982ad090103ae0b69253034a169407584fb001902f63d182b7017a0e3c0398b1b11960d5c3c7838916260cac3da88871632079c114843b04ae0684229863906c60f9c5838423051654a20d0c1e70eaa01cc58d841d07ee0a5c307838710322fe425a84c108a239040a681a10c890a5e0e581c7039e053406a81a124b60a5a12bc389056e0d5c05e88cb071e095c58982290876070c19f863905d10cfe3da832b07ee3a64583833f28a20ba219fc41d16321e3c1f38853140227ec49d83c10ae21a42114c88703ce1ed458c87b70eaa0cac0398b1b0f1e08a441c80f9161e1aac5068c7d2656214c2f483e70b72115c32093ed02ce0e1a12bc7a3067e10ec05e838f11960d5c15b83890f72221c0f38257161e18e42e892a111ea1a5a12bc07316361ed458c888701f21d543c78b13177620e42f485b90e2632242538d4304ae05ac006433f867e02f41c7807316360e24465841d08462c1c1b1c88703ce0ffc22b433f856e02f41c788cb071201cc58d878f06561ed458c886d1a3628343138c7d161e214c1f39450817b0d5c37582b707120774197838d037e0cfc206832b0f6a221c3db87a304aa079c35680bd03850a5e24485fc84531d5441c805a817b05ec0df829b0f1e099435f83f70816000c1f68c4f14d6281c5069529140206d41498299052e21b4654892705c60c343b688c911e2245c1148889017a0d8a35fc1e706561e3c2298f0b0d6f0f9c1d495288d6b059c2fe433f8f6a0d5c19f82b707120cac3db914a85cb0c9417294648d2f174403580f9264e22a40a644898d2e16921abc78f056e0e2419587550f6a221c3db87a302f6070c24483570d6a0774155838d17b606fa35ac2b706560e24465838f17b62c3a1abc40d03860adc195835711960e3c58c81e7081a025c04a83890d56283463e885110a637cc30883e708761904229843d265605b2355ccd51a5a107458392fd08a50d5e1c481dd04aa0cbc1c681bf03ce1aac1ab86ad883a108c22992fd08150d5e34d83a910de54a450683e706ae0fb463e8bc1081621440f7816d0c221902355c6670d3b0a8c5dd44898a5e1e3c1c480c100e61f6c1c7914b10160a6c12a841d0866080c2ae856908160aac30b8f3f140e29ac501829905260a5c00b815b02b20c340108489042500f619592911f2a00f21d9c0130eaa307c19083b31a6215b234cc4f90f091a463b689168d17055c2d2868989f21a1e2e983ce8d070ff41ff91c4882b27a462286670c2e1d4a144cc61082a100466e87ef0ad6506c99c92cd051119ce0f08c1e8cbb0cac92e863d8f763374630847a87af) (ReplayFast.packedGroup 6 0x1b2c5a3461582e6175c2fe45f38cee2ada2f3c5732aa5178e366850c86a732ec628897306a6303a2eec57106f9171e2eb80128b8b1a0408c91888b8305b492945bb856201e22cfd147020247422a7c5a50b3d00be199802e89fb153c27e45a9865e3ba22c0c21d1f0911a606a89028013002423488928aa31504281c085200d13d63d2886309424bea25ccb610e7e2cd2250c4f3001a00ae0158173265903e60b684490b7216c407c81fa88f7160c8a083ce833f0cbc04041958b06067c0ca84490b7111e65ba8b2f16822e0c19b873f0af21b2c9184467948e2bb222fcea915b1114e62187048893003484585fc888715e4aa9443f8af252b221dcea916d510ae27a8686883707ec1d185b508f24922206cfb1299e0dda1f1c73f27150a5e33f8296814707b42e880a287a3088c2f941bb83764b121e5c64708150f1e0058832876713e41e742eb800e09cc101819903de02aca9180b6833715a400e83491fb2300c158819b07fe15448ec86c285c300747ec8c0300da13f216bc1eb08925382161c5ab02ae4c4c19487a904361172141c04d05050adea2a930701190a66410930701e90a26279878a83930d0c1b980f5158e51520e1c00d079e072475140bd927a419431085810bce08c41c28299078d022e30e89e0807701a45cf402b82da0e347ec8174801702f4144800b0f9a0672005c2890f8a00ec05e808b0752002c060840d056e00ac30a81c3000e06743a78c1f10d628344e2876f09be0784195880d17f61b5429181cf038e0f32144c0bd00560b0c15b403b856e0a2401d875505ad00ee015808b0016030405e8203101e0ea4155840d03ba0a6c30a82b70f8a21ac5078a0d1a1e31f42e39131033a045c3e681c300761b4c80c825b1ef60f4216bc02b25220ada144c0bd00560adc21f82eb0585022e00580c1017a0774197802b0c2a0adc1c481ed13723c2c1f3828904aa022c30881570b9e169c17082d7087615c41d98e3322f626043648a0110b2001c3c58bb928320bac46281988767121c46280aa811702f415b802b01160b0e8b7819c811702f41c482b70c2a26e40f6800b01823c2c144825503ba09b497e840b00062834a0d841d005610343e2831110e2004c33181c70d82259c36183cd01161fd426f941905861b24175871503310b0e3e280bd03ba0cbc48b89c7033a1f340e180070edd09b62d593630a920fda005c2b7065602f430a83890016095416181ed13723c2c630826d05110b0e05e819d017a0ea415b86150056002c12a803b0af20774197916f0a961f143ea840b1f7e103201dc25501a20cac1c58755033a385432e8f95110a4fca005c2b7017a07740158615024a0a14206803b08160ecc1e582ab0c2e19dc2bc829b0586343c337800b141a284c63e89710a064cac4d58f7b095e178c3cd90b687971b2405e802b0c2a0adc1c489b91e1617141e583f725ea0e2a1d9c0bd0076102c15b8615005607741978285081a15e419581250712245c0ce874f05863c2c5ed83f68587283c33b82ab0c2e3dcc161403b817a0adc30a802b03ba0a1401d840c850b0cac17b828500790e3627d86e50f090dee94e8b911bf50d661448f0a86af110ca0d843d10ca128499c43559b262a8219fc2f525ea0b9217ac81f0dca05d41f141a1851613cc940800d079e07240d042e58552517c1fb85dd04fd0ab627c83f6844f13e43038c730d1506d67aa86df03ae1e1427c84fb09e60fdc00992fd00f102f6113838f036a2c1c76680bd07ce0adc015861507120cac15683f718a6307c00983b304b2487c4f18d42855b00ac15b8ecd0fae45ba145c6df0fc21a6212bc663079d089e05e83e7056e18541c489b8836b1854092838f056e01cc58d81b51632089c21d80bd07ce0e24195945108ce2c3c31384230ae214cc4179381137a13247194227856e0e3c0398b1b08460ed476680bd07ce00ac30a8389044e10fc05e83e70712185415b832b28a20e3c0398b1b08ce1cfc12b4227865651443a78d310dae143c70a851905e6079c07c845328360ecc0e581630b5205320dac2b7071e185401580bd07ce0e240da41d38f0a2a3c2798070817b02f43e282b7071e00ac8b78b12817b02f41c7802b0c2a0adc1c4828b0e7a089c38685d103da143c179923701ea03bc58c81d30b69089e145873d017a0adc1c7802b0c2a0ab458c822718fa2154308816f0b061c3428782f301de16e42548b1308be1b5c038871703ce05ac2fe800d0c8229f484592fd157e1bda113c38f00e62c6c5068226855b320c05e428b851620bc4f48c45071e01cc58d886d083a18e2145c38f105e27a462280731636089e7008b0e83a701cc58d92a1064a18449508d8725be2c1c20e83fd08a5051e622931b1e2e0c3205ec43b056e0e3c0398b1b005618541c4832b017a514458781b5028e2c620dac32b28a22c3c0398b1b28f2117430881d31f4a02cc4bb8b06817b0e3c0398b1b017a06d458c8c6108022c1c21182270e7a095e145938a844f0adc1c78073163600ac30a865d252214843e2846710da283c656899b087e385458941b588760e3c05e8b0f056e01cc58d832b0056051e3138855140227ec5028cad188a26ac417873d0516048e4358e2d0d4102f621d838f145a0adc0398b1b0056185431c81ed083a0a2458c80bd10a6163442a86110a2a18c42a483f71d32))) (q (q (ReplayFast.packedGroup 6 0x7bc0ee82ab007e0b7c14d800b04e60e2c0bf840b0166108c19786130ae6199c8bd8919122e394c1d88c5d049e0fac1f490d109ed05fe0a1819904e60e2c00382ab01660ed40f781dd007e0b7c19786130ae6199c6ca917b1232124c62e891b129e166c2f685ef09c616a433784bd02fe23944ad41439906050c3da8f4d007e0f240a183590f6a3d3474c80b3001600fc142919b1d56552c2bc861107ce318420985010a4e2c9c152873d106a27ac65e897315fa528483f835f16920edc0aa8b3a854b1c54a2e871c850b0a941428142854b050c3da835684c715cc6288cbd0e5a41942ce859920fe186a0a1cc83028508a61528b748287050c05941c18ce21f1c8304143801600fc2bc8143013a029474c81711052497c7688c850faa107421b86930aaa083439e883513d627a44b98ba51a5e50ca0b8d2f1272a2e3a0a1c2630af2002c01f866502862dd452c8b1b160a0f945a88505235e0cbc30987a513d627a4a1e85671a5208a46288d0b08c2126491190f9076a05c20a1c26303820ed42008fa70285098e005803f16c2290457c8b0f168a1d048d782230c8a0cbc4f589e920fa2d9465e95211a161b348e480a50f4a1c9c1f38b6b0452219433b83b50c22098a0a1c00b1066050c34b8b4a8287002c41989eb197a0f6c01f884d0a522c2c5a38af50c520cbc8f981431b8114a6333883313d2311443587c70dea27ac4b886130ae64c448c985ed08ca1cb405884e5068914165ba8b8316362c143228b50886b1d0432243c980e63f521abc3c916c50a163da8f4d007e0a141ab4359807e30bc69987ab18c10d5e5be9485164d0a163da83c8845315e401f822916ea29645b58b1b216a2d4458283e5165e3b7433282230c2646bc31e8d2913d627a424c80db12e241f46858504845300fc0e081b11645070601f81b1160e2c7c1cc8686807f00fc6bb803f0f6a1d5492e832b0db500fe1148d790452070400582850af200fc116809d14663a642a5819c845b002c11683be807f00fc1ac4285801608a40e080c11306407c9368b1b19062fac1ab42298a52070405984350af2002c1148285013a3a642a582679da2321413394928a974e5484e8b8e850b08a400581c1016610d4116c57916ea2e0c58d832f0d9625cc4f5822c8453070405984350af20efc1d4838b013a043c1148284886b02941acc1df16f90d5e5c186cb077e2cbc9f289e9045b07145a041c1838249b40e08d79016619dc2bc822d0382219c1ac832b1d32152c3a786531dd20d5c25a824b0cb6091c3e2843503ca3e7c98c841d0ad6318422c46539d32002c32993fb1649194e32986cb0de62b8a329c6f315cd0d5e74c800b0af21ba44b98357288d152e9ca865286af24c482741c18a96219c0e0800b01661bc41da8c83116a1a1c0598579045a0d5a343c6770c2620cc2328c3b13d627a437a86871946051a378c8670382002c2a580b3054a3a6411685790cee181c36592ea8c0f2adc594435796c22d94365886703822c3c197800b0a9625cc4f584b9106907061958411073e31d455492171f4a070466e8356845b152c107800b203e181c6418b490eba2d8c9cd8ab710662c9c34b822c8a97219c06881990716320c0f78571033a152c8f580ab03ba0cbc48c8c5d192206fc1acc1ed06b20eba2a5c19d03de15c414d82ab0752152c3e2916f0452353c0df81dd17da23da2a5c3a9033a07bc2b880d104e6001c1e584070de208a42a546f388462272378c1dd0016008a2cbc19903de02ac9ed4023837e044c19781ef01c215c44b988151d0e165c4c5892d0376108c29f908f06be0b0401146e98cee113236dc7b517f6148c8cd42a596c2552459242078ae60cbc8f882070df102ce05987bd19ba0a946ae46d587ee116231dc74f12fa261c5d2892d209e319c125863a8d431d3c48a8e5317a6092c381863b842a05e2303c7cd0f4a45ba2ffc8290182004c9f7912b0aaa17fc70545e590523b4492f80c10fbe1b7c98b863b2802004a2edc3a103ce03dc0a9416b894e05aa2c9c6d30b25170617c86a10d4609dc02c87348b7f0e6c8bf42e58db20b9427c860689eb2b741cd8b0a828316fc2bd857d02810ece7488ae0867f0ecc2fe817300250c96a5c940a845b08b420084f5296a17042d2422d880217942ed8ba300e20aa4192822d067d1b167e780d28d7f15f41e946b790ea1bf21c7c38f0cee108c19789eb13d2314449e89710e5a26c46228ba51a16187c26688710e4e1aac48787c707d227d2357c35313d51aae08b8a5a86fb2c2c33b837c89632adc69b866303b72fe41e7410d808e145c09a81db021a12c22cbd4af0ee1123e2b98c510b36166486889710d56123c2cb46ab8ae631444b890d10b360e1418d88e10775098e628868721a2098a334c66917ce1a8a100c50d06c21bb410046999cea1bfa203cceb080e0d0463b8cdd2862065c32146978c261a46333857313d2119444a43218b460c8455f46258c4a4452343c57318a21a1a323c6cb0f2a191a343c9710b3605fc8c9465d988a3dcc2ee464784421bfa013c32f25d500960148025004e4a4c51643db87b628b208ac11505c5191611185730d9620d485289eb06660cd465d8c510e721c0430f84f68c7b20d4a1e89eb0c2232f48b888648c3f15cc30f94888c73174c3f643c98e8e1b5c1e48e148c37186c28646299696) (ReplayFast.packedGroup 6 0x257c1bf84d7049612d48744207807e02ac10181ef0ae2066412a87431d3a081c36786cd041a14343cd92ff00a10836111879d07e63132103c03f040606643a181ef0ae2095418f8e59109e165a072c00b007e015c1c5800703de15c41df81dd0332095401180ab01ca0b7c197917b0c3a07b419583ab1e160ebc13686ad25fa1a8420540e584060e2c00381ef0ae206643a192bc80af28cc02b8b51168e008c01f8b0b169e002c41989eb00062c7c45a89e91a1631144f88905024a2cc401f873f169e2c2c63e91c3197a32ec51c8af523e602646f082ed000206ac469802d258e0b8a02bc0e50016015c1038b751d6242ac2e2883313d627a46288c7d197a31145d2931b27722b4c0b094f8840f015c072800b07b620cc4f589e918a231f45d28d0b23864a7c10d8beb00a20cbc8558979023507fe0b0817f906627a46858c45258e251a02bc03f01ca002c011812516e650bc1978b3f267a1cfc0e2943d13d627c465d8c51197a47044b98d3b0b3a1b3407180db00ae143411291c9059e1c12072cb1100460f1c4f589e9007e342c5d28c45145a049458c8b1b18fa314465d946927724b1c028817f04ca002c584873f093203943ce803510a505fe577800b007e1d0458c8c5100a22c6c6228d0b258e31f49dc8ba5145a049465d8b09093203943ce82210e09039662882310236233451080e4822b20cc1ed808793ee27aa03ac1ad116620d44f58cbb13b2354c8174023807e008c0608073014a028403a825503de06fc003840b0c3a03841f68cd910b101d601180a500e601d427a806680eb03042b980a1014a01cc03a800b1d32021c5718ae70d96081a043c5731bae2c9459486cb022901d601f8b7304fa2bac596839b01c20cc437c4067807e07fa011c03f001601d412a819903ba07bc0df83bf00461f3404382df06561d3c8b7880b1f0602ac2b481eb01a2019c20540d187fe1b52043d41d0405008e19781ef0ae206fc0cc800704e60e2c01189731d0e21a46e74075807e002c03a86df0f9a05fc0688b4716a22b745a78113065e20cc4f589e900062e946858b1f116e296c45a8a8f036a10741358af502ae1e9c7c18f8b12064bf40f5808681a300fc0bf800b01a229145b9820f16e903460bf80750016083457681df01a22c12106c17f001608341ed821b906627ac4f48c7d174a342c94f91c31d62171408d90aa841b00fca17803f15d6038401f860d167d05fe03a800b145a2c4458d8b0b15ae51a408988330b8a46244f4837d0cc62e94a378b070dbe1f345478157036a2a741a54075807e002c0bf807503ff2d1c5a58629169e1e4444c8af5240222d458f40758016083403a8b7517062fac57686cb03fd01d60d6800b1f3a0f6c41983f307ea27ac63e801f0c5e06ac03a820f95c615c4089888a80eb01d493a8ae680eb20cc4f58cbd18a2038484788770b3a182c03a420d807e2dcc13e8aeb285e07fe197811482ff00fc0058b19145a2c448648b1516162b5ca3481ad02263ac49de8f9d10664bb48b089eb066e0cec19c8cbb138a23446d182c11a3e1dca0b8c1730b5e47540ab415b807e2e245ba8b0507a22e0a03ac115277a0ccc19a84f6807f01d46bb80751af200fa0accb2f01bb2b64059c11314b500fe6418075203e00fa04ec21b08b100fe04e8199071602cc0f781dd0ae600fc16f80750616088c9f289b720de080a04ec0b300ea00fc06e8159073205fc0ad8b0515ea027451985731be205c20bfc03f01ba05641cc8075168e2dd42b9809d14663a640b8415b807e03740ac839900ea0cbc0ad8b4b170615cc519817082b700fc1cc8075086a2d445198b4882b301cc58d40dd807e037457d8aff15de2bd436591f115e5045607086f881bb002c03a80dd16222dbc7c98b47022a49b4592414387ee004c0f28456822b291401f88b3166e49ac36986d1084620d44f589e918a232f41318c45174a187c83f8495198a413c82382310356094408a838481bb01d4936800b1d32050c5a58b151652088c2b98741235e27ac6288cbd2a42410c06e907f0bc60d820a1ce9900165532087c2230d9632ec65e86470e023b841b0849707d6209ca4b40d186d60b4a03acc8300ea441c0a14075841a034410681ef028600fc1c580750182305404e857319ba0ea4961810e80eb08341c5827303320efc10681ef055600fc16f829b028602cc0bf86130ae6199c1cb840b0796245c48a87c90f8e2664266861900ea17b42f784e502b60564010888d049e07fa106c143082200fc059820f02fe0a144338c151d5633745f592c3041a2bec57c8aff15e22b543658c12841b00fc0a180b3041e05fc14284111d56219c5f58c1519ba4b0c7f6820d054a0cdc0b8925f1da2321420e8437199e17fcaa986c91d0e2b8a152cb2508be38fc8d7420d841a2d82142c143220e050c0bf820f016600fc1428afb15f22c1457f8af515e2199c36590fe850b0a145ba8b511706179c5974285872608a43a091af13d2311410686670f3e3ee430392d3146214a2106cb4516ca179c591417f841e101a0a1cc83041a05fc0a1803f0f6a552c0ce420d828600fc10681b1081508360bf87b51e9905fe0a181ef007e05fc0608573041a17940ce420d828606640ee832f007e0b7c003827307164af439e819d0752497c3ea88290d1e12d4106417f828603440a183bf0332)) (q (ReplayFast.packedGroup 6 0x1d3c948880d167e1f1460f873f025620c46c18b2c82df019c0b78b7504de22cc01f8b73148a20c475e89eb13d218843118c7d10a60fcc59b81ab0617342c622857901d206ec523426f916620c44f4803f16e606b43ae8049166d05be01f80670046163c0b78b8914b22c141f28223235e27ac4f88cbb18fa24140ec91c3013208d4118892112aa09bc6e08ebd08a63cfc7909159102218442438b6b008e240c57680d5209509be01f8b89160a46bc4f58cbb27522e0c36f87cd0f1e1e1426f8c7d0132470c52c81d9046a24844f889050446163c8ac8b41235e27ac65d8c7d0132470c0ec826111c608c44b88cbd059a088c5398047005e0004481835d1122213c1dd416f80ce008c0b7830b1166163c4188ebd13d627a430b8cbb24b2252c13780b19d7a188c41889eb197649643108c7d238606ac10989e9174a31144f8890512e232f41118dc105da203c456954119e20c34058867b149e4182185c03f02de146c365803f081220c44f4803f00922cfa0b7c067004622cc41889eb13d232ec65e8c45174a00940b7879102c209b4137c04915e509b63ce883113d631f40ec879b046a248418c823104261e444f48ba5188a27c4482822304de47f4aa0824f109e0c34448867b112905be01f883113d632ec65e802507f200fc41889eb197a33c48fe818b059e27a458189f1120a043c59f87930091043e01f8cbd1976163c3d0823504621b2c4909159167e29cc023802f107a043c4ed406780ce2c6c0b7826c854b175c35a426d8e9e0994588832b061600fc0118583162228b458c883113d627a465d8c7d188a2e94136885110a618440c782a5161e18ac7b982c105760b2c87b92a70dfe2c1c58a88110f9a332c86381b500e222bc0b683d7083a1df413f42a5807e2c6441889eb18fa214c1f3885113d22e946228cbb162228b4011858f0d3601d4364881121921b2c2ca90c70f9a332c4578a7700e210747a8416f80ce1d3c1328b1b16220cac152816f06171cfc584416f807e28b458c88311d7a27ac0b786210c4632ec63e885305820aec16590f7254e2c1c58a87cd1996202c03882fb8ad20b4e0f580d0858320c44f48ba5188a27ac65d821311a223e419b8423209e431c4ca8252854b00fc033874f16320a163c781ad0f9a4a42033c03f0046019c2c18b1115de46bc4f48c4513e224144f58c7d19761d0458d8a2d163209b475e88530c220f9c0c7828503622c3c583862b1ee62344165864705da2c5445787cd083a06d47c1816d07ae1df41f04285807e2c6458891af13d631f442983e70e823af430889e9174a311465d8a2d0046163c34d80750d92204486486cb0b2a431c3e688af083a108c58381b5151e3cc41e18f830d16004c0f5913c84db00fc5d28c4516222c643c781ad0f221f340da8b071d32098e2118595089d019e01f8b1115de46bc4f58c7d197627a43a08b1b145a2c641318ebd10a6188431180671611098e01f8b1115de46bc58d8b190f2227a40248b0880a3011c02840e9988a0124067c5b3248d01d60c786ff22ae0b2c3f24067988a012452386470846234202cc323002501464f98cb113d23114109823111d22334aa280e88093342c6228579148e491c963802d05f6140a011c03f009209540f780230556189c0ee81990406014406080a50ae60e2c0ce831f04ce0b7a028c02300920efc0f780ab03ba00fc12a82ab0c4e01442b88a9480a300fc12a82ab0c4e0ea45e64049807e01245858b47169e2cc44cd89eb00062c7c02c804916162d1c0118b451662019c3ae80a516a200fc5a78b0b133627ac63e91c31ef628e494e821313a2247c0018b1f13e626ac4f48c4513e2241439f88b515ea47cc8ac82ed008e08243e94049801600fc0118049148a2dcc9c18b6116222cdc41989eb13d227cc6288c7d20aa31145d289ab003e2154428875d014a0fcc50d8b75092a4b6423282f90b4203840b087348093008c0678049018202942b9826300ea099c028854a84c700fc59f933d04fa1cfc35781c4843720cc107c9e9040f00fc5b48b89188a3dcc52a939d0bb9033e01f8073163228b45878b1b1612189c41980cb0e7e126406789eb13d227cc232879d0f36226c4098c51188a2e944d585a105f2062c10990c70619080617b803c80a3015c01f883313d631f494f91c318a2204c199833509ee21e42cc40498046012441989eb18a231f465e82070402470c976880f0d9e0142106c7cd036908061038023106627ac65e94a1007e2da45c4883313d24e7432e40518d9a0144100420780460cbc024cb0f106600fc58c80730a662c6a011c04900460672072c3f3044a4732043c3f50c62038c62a4049804601245a44059916a0e6202ac57b0afa01740d58957064e12742c04049804601245b6402b82da3e0c01540498d36008c02a909d00ae292459c8499105e01244f5880f0d9e1b3465d8c5118fa183483891c30a19015e01f8b7a809320bc70f89eb13e2088c10e8225197631441a98d3b102627f443b8059114625d44588565031e2f84024405580462c4a022c087105d008e01f805704aa07740f7802301820294050861d0ae6001c20580ab07da389c42c402380ae0efc0ee802301ca080c055800b065e081c16f803f0e9e077419787cd04aa07b419583ab1e160ebc3978bdb0d5a202c1fb80550aba102c02280031262) (q (ReplayFast.packedGroup 6 0x3ac75740cd807e02a452c8b75171205bc03380230b1e1a6c2d38b410e7e20c44f58cbb18fa000c4a591c3165e2e0c06681df0f1e2c144298ebd013204ea066c7cd05160e347aa81d70b8e153a054c16f00ce02a4091803f024e2d845b98a45270e3e2441981f713d627a44f98cad1f3a31f46228ba51a16547c4d580cd1daa0fcc4288cd502c2140c315822503f9049e01f80230b4e2dcc142869b1f260cac3a78a450b1e20cc7ce920113d627a41f383f3164a31f45d2946510a22b8c765813b022610742808383078611641258a5303d619ac0bc4123815205bc0338123024e20cc1ed89eb13d227cc63e8c45174a342c4d591c303ee214c1fa812f253a06ac7b981610fa639e417142258a82476a097c127106627ac63e81f710a621448e189e9174a31144f88d3b19760f6c011858f0276058428884b9166a252c03a922516ca203c25a8e95025d07de195874f0f1e06b4665828b0ada215a091c06702de02a4093803f00ce0cbc195874f16d2008c9ce8833156e27ac4f489f3165a32f46228ba51a16547c4d5816110d61f14091818b167e44c4075873f03ed03ae10687a71f064bf42f481e701d507de01f8cbb14aa09f45c086ff12e6070410e857d0689062e01f8aeb0a3a34147f74123807e21ac3e28b2d14aa1e3c0c5820d100e048c1128b810aba14542d986a5031206aa093c12700460a142d3858f03ee1cfc419832f146a0cac3a7869b13d627a463e89c5174a470c428885309fe0f9c09d83af0a0e2b6c5e8841d06a611641e18b3b03d63e0c52941f78e9e1a6c2c788311d7a27ac4f48cbb18fa31145d292592386214c03a813b101e1444229821502f2092c0b0812f906227ac65d925913d2342c5d28c45258e327418694fd0d6d049e01f8b3f04de1cfc3c7883113d627a465d8cbd188a2e9468581612a8200fc59f873f065e1d3c52a8265021e092c4ff817904a6085447c88fd14e60d841e980850cfe43e2087c03f0a3a1c841bf40a9807e008c0b780670b1e043c5b98afb015206c45928131025e1d1401f8b6116e629149c38f8910663e744f589e913e60fcc1fa8c7d197a311468589ab10a21bd431581f703560984469857d119e319407385631986150409385ca825f00fc5b9813116c2163c4188ebd13d618ac3168c7d10a60fcc5228261119e08d449081ab106227cc4d589e9188a27c448289eb197a2d849c386f5063207dc469857d042e31940739159025e330c674856283ef342c62292c7193a53e2098c78f041a06b2054c03f15f62dcc52285830b1e1a6c2d38b371166392416689eb164a31f40988ebd10a60f9c1f983f5027627e428880a915c607b44b38549227a171a098c78f026206b2087c10f036205bc03380230b1e20cc4f58cbb18fa32f411682c903ee1cfc0128077253a026457c40778e7e20cc4f58c7d10a621440c791c313d2342c5d28cbd197604ec0d582310cda44c401783390dfe01dc1b04339843a234c32741f7906627ac63e885310a2063c8e189f3135627a46858c4519760ce43a08a2915f207dc94e81ab12b20d3c381880f0d9a4a0a1a7c21d0dda0cfe1a788d312e50ce641989eb197a32ec012883313d631f44298851031e470c4f989ab13d2342c5d28c45197607dc22990950dfa08741a78af9101e1b3494e92c7121d07de0c78511027608c4336895508c207da164c83313d631f48e189f3135627a462289f1120a32f4656878f035a1e443cd87cd036a2c8c72a94b915e230d476a8f890dea1d0411a892113aa456410487cb0fa6330c0978cf0845b00fc087883313d2342c62289eb197a06c40b7806707f24e7443586f50316146c40786cb258e3274281418b807e1f145968a550f1e06d45c08793065e20f2087c16f021e019a098c1b51eaa1f8c2eb833e821f008c2d3858f116620c44f58c7d021e000c0c58851106227ac63e91c3000632ec65e80250d3604c47ce807507ce04ec3648501092e02648178af10f9a2a3c03881eb0a9203ac89e826b0285062e01185830f1e06b436f87cd0f0a06d489f8af10b723a642344131906227ac63e91c30006252c65d8af316762c7411180990f9a37840da87e51cc9043e01f883113d632ec65e802513d231144f8890516060fe459f8a73031604c4575853119d2386c08789ff212a1cac1c28497058e08c2098c03f0b4e07b44b385490cc6175c8fe8fb900260f9c89e8b2c821f33a41648131021d062e8fe818b19e105be01f816f045a1d3c5ba8b7306560ce45b0866706b220ca19cc03f16e60a1433b88331f3a27a41f38d0b075e3a44571422d82de0ce40ef822c86730ce441943538d960cac5fa87730f8a0a3c292921f25fa081219cc33900ce05bc1ab83530e7e0cac3a789e9188a491c523886906b22cd21a9c32b0e9e27ac65e8cbb0046163c01289e9188a27ac9238a4710d20d4c1acc9f3135627a462289eb18fa3cfc30b878f02450d5e4f58c7d238627a45d28c4506ae1cf439f81d906560a1442888530c420f9c51a84ff042606ac0b09541061a14bc33d83f710d611643e285b303d64a447c18b3a86af1a6c4f589e9197a32ec011858f004a0d4e4a5833b9a1631142bc8677248e327496386f50a050a163a78284867320cc01f91770672019a03cc07900250ce6197803f13d22cfc32f8048863f27a42bc867715262252137c03f0656) (ReplayFast.packedGroup 6 0x15ec2be88b923020082102c05d0002077401180ad06561d3c8b781bf0a4a05bc45b92fd05b2107490f82048247077411a8331189e28044fd85bd122d01960008065077d01de36f85830b4e185434487e300260fdca9283ba80cb1d74000805d03ba066411a8023013a1b7c3e680650cee01dc1cc840b151e4a8404882df0406048c310849723be2142091c579257a0cbc11a8223239a0fd4072829b042606ac48f88ad022e048c4db88ff124642548ac8361090e011c06a904b037d048e2bc8677188a342c92386f51e2e15442e640918f9a0cac3a7916f10160bec7c140778f9a1b7c3ae8199046a0a6c3c7828505be088c03b840b151e075c3c292a101ea44fc19785b901aa0cec671406580ba00040ee8199046a008c048840b00060fb44988123239a085411182df0e9e01940bc41238f9a1b7c0cc82350f1e0a143c382df051e2984211892312764e3a04ec001033902462d3811c810b4a8419483fd013901de111800319b6108c4808a0d0c4621bc4368ca9024619f483c830c80bb0004155823500ba030430b81dd014a001c1c583c680bb01dc00083a9077e0aac0ee8199046a0a6c011858f033a0f2420583cb01ce09cc1c58085141e28344dd89271a1e31f41be91c3253a3dec02e82610356255c467834f0e060cbc4b989b106c2525c24e84c91fdd02160008023046a0aac1df83a903ba06741e4840b0796039c1c5827303320a6c2c786f510d61f1c0488a01140626ec49389c9065e3c5c48b82a3074e0c1416e80850af615f4464896f12260e1410e908f0e060d7427383f307ea1dcca4b91d31bfd02461df83a910d6008c11a82ab0792102c0ee83cb01ce09cc14d8f17012101de00083a9077e0aac0ee8199046a0a6c011819d0792102c1e580e704e60e2c03b8a0113f626ec62292a70dea21ac10e87c7065e3c5c4ed830d0af61afa03bc19903ba08d401183cb01ce09cc6f5838b05360df494e8f7b03560e6c5078a0d137601dc953439b846a066494e81dd00460f2c07382731bd60a6c7bd81b3873606aa073c75d078627ec622886f29e2107407a80e70c2e15e40d943cb833208d414d878f000e1e4409886df0f9a185c2bc878509be17b44cc8971129e343c5068a050dea21ac7bd812313a23f0c3e543c9877e0e661cc81dc878f15e4a2443c390a23cfc308811c87770abc24084fb1a210e9e2d98f9b05c50e6e7b9809110d621b43388544873311bc11a41b3929a22540d985ee80cb092c827403f807e01920a7c03f029d004601f8010813700fc04d437d807e0e9a1b5c03f10490d7e01f869e86b300fc9e44357807e147a1a9c03f0c110cfe01f942e867300fca2c427d807e09f218cc03f22590a0601f828085db00fc96542cd807e4e72164c03f09b90ab601f93aa855300fca3a428b807e522a13fc03f298909be01f86a884db00fc8f44255807e2952129c03f170108d601f8254845b00fc58c4225807e2baa104c03f169d07f601f8b6883ef00fc5c441d5807e2cfa0cfc03f0cc105be01f87c282b700fc5b9412f807e2c0a093c03f1659048e3ce8aae804b00fc5b98f3f16c10006000802516d904762c1802b01ce0ab400640e780aa00ac97e827f07be0aa41a4807109f617a4006402f8cce0d62000c03f004a00bc00080c116f62d8c30b80a5014d01de10e833e80cf1e6c3158ebc80ab17d43d384a08003019c0128b7d0046163c012802f162629245b1939b106627ac4f489f3195a32ec63e8cbd188a26ac76a929d23861bd411881ab12aa033440788130af6234c10e800106ba015439f8563093a0be4427870280ab204c41989eb197a32b476a8c7d23864a740d588d3043a0d742bc880f046a27544f48c450dea27cc4d58cbb00aa01dc9538209109e223a066cd0b188a4b1c44b402f805e009403980a5272a030484e819e81772024550856b055e0f52058c79d10a60b2c37f40998846371a017c099005e0cac033802500462c4c41989eb000602c459385830b4e1854015932d0bfa00347e285d309e64522058c02516fa026484e875d106227a40248b38815b0ebc05192fc8133019c01280230b1e29245898b77106627ac34d909d129500be0128b7d00ce033405d8025005e008a02cd32d100620142b48058805f4bc473589eb149227a462289f1120a31f48e180031976163c57e8b270446026417680b10b06169c30a932d167229cc6f08077042608c43c7891f119a00bc0eb838d0632240c0568ce901cd02c613680b081d73d8403840cd80ce009434d80230b1e02ec0d6939525e239ac6e089eb1452252c57f40bb804a2c4a033c03f004a2dea013c1130dd1009603380a5007e019c060802516e6009c5b08617014d009e03380a5007e00945b9806700e606b401f8b73014248045924025804e009405d8066804b008c0338027004a1cfc05280a1035a366c27f40258d36009403940bb9b36030405281ad1e7e3d7c08e40258b1e20c44f58cbb197a000c012894b014a02845944027807e019c03980c1014a09f42bc802681531f548b74067807e019c011816f01522e245ba8a59019a2dac5a0873f133627ac4f889e9197631f40018905174a470c7bd8b2f01d61d3c0ef8b831f8e1b2c32592a7091a0cbc4b981ab042a08740bc8327049602ec0ea40eb807e2e245ba91c30e7e2964582815b0446026411a892122b2))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc2a7405d8b4e160c2b485d306260f3c44384eb021500be01385a7000200bc41980cd00b9034659780031635017602e8b12819b0cac12292fd053a221c0f5854901a101764f58003164d00be3aa82450b4e160c36c802f054a1462017c7a300b1009e01780cd0002009c15583bf0cce08d40ee805d01e609cc003817c80bb0aac33381dd046a0cac197805d04e6001c34e40cd805e08d415580cd03de189c1df81dd0002009c07c80f3000e0ea46f985711d8628044fd8a051302343c62289ab145e369c96386f51e0e170207cc235055607bc31381dd00021bac0da80071be62804502898113560cbc7318ec312a2458a066c001005e0efc01380cd036203cc0db840a819b160c0008d3103ba08d436b832b0a3201742f483a908de03e420540b5824627aa017c02f16d6033405a416182c255042d9919905c5051e2ba81ab0c422142066ca41161e2cd4419832f13d627a46228ba51a160584aa080490af2327435589b10e5a0d1205ac02f16d629040fe8b0f0002009c05a8b45106627ac4f48c7d188a2e94685929f019a03cc5b2938920324b1c0b08946819b07f441989eb168a31f494f89e9174a311452081b516ca40649c481fe816b00bc0138001016a06c407981b7164502d62c180011a6207f458786d70656146402e85e9106627ac00180f9164500be017825503ee033405a82090c2620cc2948690816b00bc0fb80cd0cce000401387470dae34c441989e9188a2e946858c7910d610743e280b50362049c97e8e3d096a1cc432d881b060e0f7205ac41d1a621d1c36b832b0a320aa497e818b075602d2066c02f045a07dc12a8001004e0334104883313d627a46228d0b028e03cc12982cd067e09bc98d86f5258e0c14197872d022e26c41c24147906627a46858ba5188a27ac10481f704aa06d41298161065e0cfc13789b1028e057e396815e819b00bc0fb8027000220cc4f48c45019a06c407981b7024d03362c180011a621b5c195851900ba17a469680f9024d00be0008027005e03cc0d9883313d631f40668b5106722c6c5c18beb1b3a2154428879706a20b3c0aa8972819b20cc066853316150336419820507b60332102c533169506ce0178001004e20cc4f58c7d01e606cc0db8f3f0f1e180a0e9c61713e626ac65889e9188a32b4333841510d61bd423282f91bee140c21685d8836f160c3018205110d06ce0008027005e03cc0d88833280a3f5451881b281e7168c4f79092805f009c079883313d627a46288c7d174a342c0178b5106722c6c0ef885510a241541f9905b17061e5c52c8beb195e1cb44d8890e805f0004419832b0e8e00bc0da81b70a6622d20dbc83313d631f40e98b0722a206da0e9c9eb197a30d40d941b58f9a1e8c0da8321212503ce1958001004e1d1c36b8d310a3220e441989eb13d231f45d281d31636077c0018b2f25fa081479f878f0a1e0bcc1a480f3049205a420e868d01a508162f480f883a720cc0bd80010e8e00bc2f4805d01f206de41989e9188a27ac63e83db03662c1c58a8f71173a17ac12d8534836727ac00180cd165101763a386d70f9a0172013c19d16fa2d8c02b8027169214cc41941298412000c58f412398a218746d389f680f300ac1b687870f0a074c1c682af09f20ffc03c40ef80560ee427d84f906921802013c027033901a63d186d910d601a4437409d83460272066c9eb13d231f46228f7b0245009e5be8057004e06c45b1800110662c9c4f48c4501de326c589883313d631f47bd89f3135627a46858c4513e22414524939b16722ddc57e86f520be406421687450356084c0668a27036e234c48f86a50b96085c267915881df1e8c0778583023a015417285e900e1048e80c825b036503be33387a30db231e44358069a9e210743e28a8f00d209040948fe106920ffc1ef409d8eaa1e8c077850f0691009e589802700ad01763d1822a804f0cac00087550046068c02e84a9094e0d240778b7d0246009c4438583013903be3aa87a31a060bcc07a405d906627a4000802306561d545be8027193603bc2c1841d03f601742a685b10bea048a077c3ab0eaa20cc4f481a300460cac0138c9b0b06107402f83630a1e048c07785f50b7102760b6809c82470cac3aa8bfa813b17a422440658bd217d4038405d906627ac65e8c7d00021c5438c878f042a214430883a301aa33c2013c833005e2d8a011c6b9164d00060008023052a0172011c09d00ca00041df805d000207740cc802304460cbc102840b012202b41c58123004e06fa111c2df0e86080a10eca8f0871032695081ed01464bf403881e901921902102c00103ba017407280228277025c3e88aa08247000402e80230b4e160c0ee832b0e9e03942058615183e294c292880b02de15a416c83f7243e004a072c32f0e9e0cac11a8003084624c41bf838117a2092c08481bf02f2174405194651ef24c82032c001077e0194011858f0002077414d805d0d36066411a827312962834498800701ca0e2c09186770af2291c92386f50f8a06743e383990816081416f82232752473471b89b707ea0ccc19a894d0636224a091c05d0046163c00081dd05361a6c0cc823504e6252c50689311202001c072838b0b06169c0ce81230816185460f820505be088c9d491cd136e2f4c5f98a031cfe04ec283876f0ee61f243e392bd1e2e) (ReplayFast.packedGroup 6 0xefa03fc83313d627a45d280c501a220cc4f48ba5018a311474c8001004e01a401792470f8a45bc3c78f9d07ce0d6c20e8bd108cd00560f28d310e8e1b5c2e8801510720ebc94d8518802b17440498747009e01fc69180150ade016c2c8850f217e1d8203fc5d10e8e1b5c60480a3039a07a2008c027000201a469887470dae00bc05a80bb00224bf430188870c9a07ac89e807f00261ffc18986630aaa48ec263881b060e0f7420e80db13d220cc1df930b037d036e6228ba511bd004605d800100d2009c01780b504d60042066c3bf05be06fc319840a802301a4017802700020334419801103ba09e41df40cd8e8e27ac4f48c7d174a0314529878f110e214c0f583e708ae353422e40c583ee0aa418c40bb800201a4013802f016a307c69887470dae20e4195851922de202c326878f0ad2004c1698259048e4fb425a85b901aa481c20e80bb01890326072840a818b031400840bb93d22e946858f651d3502d660f8747016a20642c8805b1ec102d660f87470dae1cc405a85550bc102d62e881ed21b604b405185690c1e4aba056c1dd01c6102a051c7470dae036c360409d8d7220cc51880b5163d01a6034819c810b02b40b8804f014501a65be8b13019a00bc0138057013a20cc4f580bb00ae000416d883313d631f40ec89f3196227a4622804f01465034085843105b607943d18069010a05746d940a383ca028c37780c8813b00bc02b809d106627ac05dca4902462d2204ec02f00ae03340138001013a00040b8883313d627a44f98c7d188a32c40ec940d0176042e59c8b77061640640a340bb8db21e8c996806901762a3c3c28663254213b4085409d848a027419592fd02fa19340f591e1023d05f6122888700e208ec143411f86561d541228013023e15a47cc831282e3174405681ed0146013c97e80c9227a1ee419483550025057621881e50ad604ae97e81f281774cb400983f706460b4c44380ba823f221c3aa85190db21092071c1ef046a375c0df40db8c9a302203fc26b08b901765978aed1bae2d42017c027000200bc02e807f03ba08d4000802f004e102c19883ed0256069c101811f0c22169c0f7900b0ae2036c071823508160fb4198829b027a001c1398859140227ec4c090ad122e24ec74f8592823f01fc11a81dd0816000c49883bf02ba01fc013802f02560efc0008747023e078c0d885d7046a0774205800312620bfc2b5904f049605943f885fd079e059c0e39419230a01c20b2c74703b6196a095c07f081600040178747004e04ac2e7888714a504ae03f823503ba000c49883bf02560576a3781be825701fc017823503ba000c4c58931077e00043a380270362047c0f78571209e092c12384b517f2095c2e1407f800200bc013805d00fd047e3a388190b4a160c6bd84890dae206426a405d80ba04ac08cc10d03ca175c218817302e2074408f8348821b1d1c60f811903d60432095c7470dae07b408c812b0b561bbc0ab412b82e6175c30a82ff079a2064095810282331d1c60f80e1021b221c40188050ad6555a070c5cf07fe15240ae40d7848a4bf41d7405d9a62160c2d381b100ba4bf430a83f7183e004c1ad832304d6115203fc07f02fa07da03fc02f004e01fc5838001027a2c5406b8ad70107020c41940d7845a28b400081b1161651a441985eb13d627a46288c7d188a342c9dc92c7210e251a03fc02f004e1a6c000813d00fe0954093825301ae082419f81d502320894070812f055218ec5e3828105160fac1f484950c69038607083311c8a1d144f589e913e6394465e89b11a1632c46de8c652186043208cc07f000204f409380d70412075419f833104a6095434d80f9025e39244f589e918a232f44d89043174a342c846907f0da600b40878635092a167406d9047209e0f4c08c82510619043e7078e33092a055207cc1d5024e0cc4000813d04a609543a386eb04ca0ebc15483e71d2e03e4498898b021e411c016824b023205e410a8ee1124624ec9f286d10da627d207cc331197a24f44d8872d1dc20f042c582bf2075035e00087470dae34c42d381d50362089406b8e45025e14640f5946f0a9224dc48d80f90cc6175c7f78c1f002612d4a7d40f98b4e34c436b851903d6152419585830e8e06542fe83cf08b2059c178838681af00040d88225010727a45d2946e80ff318c06b8001027a314463e80030252325c94f8b29278e150c80c8833035605fc4f4807f010631141d340d798c600040d885a70b0604f465e8003186a2c74594883313d22e946858e99136203e45788ad9288e0a5c65980d702c906c62d385830e8e259c02d85d714a503e64f48c451e2e342c5d28b1d027a2ca469887470dae0cac28c80f902f607ac56c9447116e0e0c14b824b074e3d242ba8728827b1d1c2d187a329aa04f2017c02f033901e663e89c510a21dbc3088656805f2df458980cd005e009c00080791492015c5bb8b490ae23ac441989eb13d231f46228d0b26364a7c80c92c7074e06aa03cc6d90f4600ac11383f700f20db499685a50c2a16ac172815683172cec6598ae682fb2c6c35c8b2e819b0674066805681f3016c1d69390805f00bc0ce405f8bae4cb2017c057004e0004017805f019b008c589405f8b4e160c30a805d00260c8c16983f7110e068c02f939104d6116c22a868325fa1aec35884a90a5a)) (q (ReplayFast.packedGroup 6 0x4dacaaa84d328da0cf43fb8714814702945bb8a4901822d8c00888328107309c022406d80020cac1cf81ed1e1625744dc406ba13a008c052939500462c9c0608835066e44844f5405f80ba2c9405888d08047015c5be8b270be600040418777017200040418b27106227ac4f48c7d188a068c05d80231692112c8a78571018e1b6402f87a300da01ac051850b0b4a4a0441184fb28a9017e00086d9110e02b400e850b283212ac29085270f0a017c17f40ad80021b642d280ad104601c41969455047e3d0427d86110385031e2b8800b16ee2e742f587c9128d008e00085a70046031c4438089003a142c11b86dd28aa12a47f08c0d26260ca4173829f019215a400985d71fb903268c886390d79022600085830b4e031c0628887011216e43e080c88113000425484a70e220222064c0010b4e160c38d85b90eae02342b584ef2361031e00085a70b0607ac20780fd034a16e41a1816a818b000444391a90a1e207c36e87c1108216e43858c0c804700042d385830db21a543448649098a008a05dc085106102e659c874515f902b603786d90f5a13cc94040a3a83209d4255409d8002221c9898071033e08fc1e295070e3a207ca8284488137062c57f406980ba01a2044d455011a505a043c337106227ac4f485bd12e5020e5b68b7d01062c9c5a485c5066e108c41992ed13d21b2c2364083810617cc59340838002160c04385a729922c9c0418ae4810f20cc042c9e9188a4e6c2bf4081800206b41cf832b0a760b0ca6e807c80ff01742c68991099501f63c794ff035901ce02e8b7516c201a630b865880bb0d34000405b87fa3df2013cf3f004d00f66458a38804f306c5a2402389f623b200ac6150d12004a005c681084e21ba000c00b000100261f88dd08007185c5a24001801201cc0008003052a08d406083a9033a1f544148f5f13ba102c25a80268007002400a80031466015a001c015001228cc0048073004600f40608579014a29245bb8b4915fa18741978087167239243a289eb24d6000c1db879900fd00f60118015001201cc0608001007a016c2748b2680b70bbc7854023801201cc05280c100462ddc02d8a4916722b9457e832f022639143a28047010227a44f986d30da22e946858cb1236e10fc09a89df0cf1016e0118015000200240398085164e2ce457e80032131008e00a80010d36002403980c1004600f474c8b2716722b94001857902262354498898b13d617248db853f02221b8c41a403d848a1d54219807d05b64bf440d803d0d4e0d6a011c32b0eaa2a3402d8200802b00240608001002a008c10481fd0c26199402b87d510521b5c3a3847713ba12d455184871ac6513c1339534804f031c7b1402380021bac00480c1014a01cc01380150af20f6c419802300222d12011c61d24c2045200ac0090182000400a80571052099c1b581d5025e246c9d34015801201cc05280c100463d7c00a402f91de2be2011c0010dd6002406080a500e6009c011805d005e01a43c7809b15c901a63aa8433014a022401e83ad103e0c0c19e405d95fa292459c8b6300223922017c4330eaa0cac1d582f706c600f2016c1130899005600a8832804f2d9452686170cca15e441989eb195a31f44b8932b1daa12bc2f68509143500564f58cbd000630d45918b290023199405c4009805e00442bc800903ee0efc58d8b510c3a00545768ca11682044c2b08e51130e172446d84d10b7d005600481f7163600bc0088579065e2d441df80870c3a296400a83b5000201a401380d701e62c145c18b410e8a392493589eb0da601fc3cc848e801300541da8011005e00b4004823503ba06fc9ee81ee801315e441983db0cee27ac4f48971188a342c64e833b258e291c37a8a5b1eca00240af830c805b005401780110af201a4013800101ae03cc01681dd03de001c02e827280ff187463e872d091e0fcc42c405d846a0cbc33b861d22fa022c3b58e7c805b15e402e8255045a08240978253065e19dc0ea87451c9249ac4f589f113d21b443698c51197a25c45d28d0b0c3e133439386ab005a12440aa83d3061a3dd412884291e9e0a4417e405d824a20cc1ed811513d627a45858b4b18fa31145d2901903b205840a34015802200bc03f80ad002a3a642bc883313d627a433b833b18fa01745d286511836031203fc00100d204f4017801100fe02740fb83bf16362c14597800313d639245a0409d824a3a642bc809d046a0a6c0ee820305be102c0f7827307da108c30e867707623a5c0438981124e42b474f8364813b15e404e8255045a049c0ea8209025e094c1c78e48813b045404e8b0a80ff00040138069027a3a6401780110af21d1c1d78f0b07ce107403f81f716362d445978b831682187400189311ff6092c0bc821506ba248c495893b27ca31749c78293021d01fe785841d000204f403f823503de001c030407f824a15e441989eb00ba045407c822c80bb04a4585401583ee017458d401180d2000469880270022079400a807f05b610c4095407f8002009c01780690022005403f80cd0002009c01780690022005403f826b106627ac4f48c45174a031405187c5248e0342051c1e50126025469887470146193405a878f1f3a0f9c22e84570ffe073c18940b58e8e143c84b84c107b1028e44380ea80ff000401380690022005403f81dd0192) (q (ReplayFast.packedGroup 6 0x20c44f58c7d14622c7c59482ad0a861e6405e40bf8e8e1b5c38a80d1015e175c0f280cd28da01c205ec05d106227ac628889b1322168205dc0010e8e11ac220823d0ed24a5c44340b588ee09740498559128635b2044c0010016008c69893130e8e034403880fd068603d425d86d7011220a405d84771d7a097477e86110ab203a42da4089800220c44f48d0b188a008c0058d3126261d1c068807101fa0d0c07a84bb0dae019c3c78ebd0c2216e489d84a726a2480a033c001004a34c4989874701a201c407e83430976143ca2a91c702b2019c05792a103d6154a033c0010e8e143ca2a80f501a234c403880fd03f602b42da819701a6048404a8093016a1f14923843a804b000469893130e8e034403880fd068603d404485e9039216d41d081fa8017009400580c100ce038c011405f9466099a012c0010046002c06788b30b1e030403381ad10623af44f589e913e6184431186170c4232ec63e8ba519623fe402f885307de0f9c0d5823104c22334475802509862a3419b8a4b017e419407280e9083a0e0405e872d022e0c9a074c7d51a125554358921a81cb22cc2da85b101aa121c7dd8b3715f6145c57140bf80ba2cec57380bf15fd00960128af908862d92067c001011e02a2007c0010c22160c2c786cb1f7601d4243869b062d002e0678067035a008c07288b3001e20c44f589e9197631f46228ff900be214c1f883ef0252002c30e862101322cc407481aa8017033c03380e5116620c44f58cbb025231f402f81ad10a60fbc1f883e71ff227a45d28c450046003c308804f023603ac005812d023e150c08a412d80020e840fa81ed06460ca42a484570026072c2eb814905fe03dc98f41298d0a3f1a08dc1ad106227ac63e885307de0fc465d8ff913d231141ac938324420bb43658da30235039600080230e9e0e7c0678067035a03944198f9d13d60f9c63e801f025204ae9c1873f2441039600080230e9e0e7c13280cf00ce06b441889eb197631f402f885307ce0fc41f780e5025326e463a8aa9009a0794a0d82d081cb01740d6883113d631f44298cbb1ff23af41768359270648847dd84970581033e09488b301ca019c0d688311d7a27ac4f486230c4232ec63e8c45174a3fe402f885307de06ac23c8099019e03aa094c0010046023c03381ad1f3a0f9c2af40e581ca22cc03381ad106a27ac65d8ff913d22e946228c7d0b1e3e7475e805f07ce063c1f786110246047c5ba8b830b0a3f1c95395530a22086454c411f80ce06b475e80eb023e0932091c0010b0603ec96193b30b7244fc0e140e59b3600041cf858300ce06b4011801f10a618441f380e51da603ec26193b3153637bc2dc9455227e112423a81c3079e09ec0b393ee823f0fbc41889e9188a27ac65d818f0d96046e03a91571ee204562ea81aa80bf06b47fc801f10a6063c5948b250d96455c02f40e5800201340338023073e1d3c195935b051a092c10a883313d627a465d8ba501ca2dd45a095171705039603380e5209e044658e873f164903968278b29254e2c9206ecb1d163e09a45924067800203943ae802302a203743c787a71f064c4c0338111116620d44f589e918fa306c02441118002519c06440dd80460544072875d00ce035c459883513d627a4628833b14cd0126598804916a1019e0008023021622cc0a880e50eba20c44f489f3174a342c65880670d36130c06e8b2f16822c145768579066e177c0898111008e19d465991b714dd03766858ba5188a03ac06e4067906227cc4d589e91a162e944f58c7d195a03943ae810f0452074c79f86170cca3b540338a59165e1e7474886a3066e19a44b6410f966a01245b540f396a2074c5a240038c3a000a072c0c10eba008c00e810f01ca1e3c7c180f302f622cc41a89eb18a2335c4f98cb113d2342c5d28c7d1976214c4288611022a2cbc5ba8b5116822c1457683ef20e2368c0238e47035e046a08ac1f1106a0454331830f13d2342c5d28c4501d60c92072c0010046007408788b3106a27ac62887cd01821b7c3ae87850f0e0e342798bf927760c1ca2a931301ca1cec40c837701aa040408f883513d22e9462289eb18a2045433185fd0c2203ac8df411f8d0a3e8a08acf331069043e0008023003a1b7c1cf874f0656077c6659313106627ac63e80d70f1e3e0c3d48851021e01349ad8fc115962ff427d80f0821f0004308883313d22e94622832b00464a5c0fa870f045e0ab42d284b081af1f348b7401d80021f342c1810b00861e9c7c187a9262603f42f492c308361a242dc92a503d64fac00e82b30612486a021c0010dbe035c3c3838d27765154a0b80fd00860232085c0010f9a03e6047916e81e74b0c00040eb866e098a072c00126260e841bc80ed01ee010a071c1ad1466032206dc0010b4a08bc78640d78b061b7c03785f50341034600086d72a0d03360ab85d708f9032641980c798fe009a05dc0a50f1e06b4054954a815b2bb46968ae0806f00042e880fb074207b401b81530272013a051c573122101ae000909f1e7e31043c783e70a1e1362011c057000201ac3bb80b9000201ac3bb802301822c9c57e80a315ca02b434d83371672391402389e913e62e946858cb123ce10fc0898111083e19d453840ad804602945bb8a4901822d8c0088830814700041d080a303da0bbca6b845b2ab2) (ReplayFast.packedGroup 6 0x4de414680f900ca189c0568103803e21443c780d6815b002c056947281f3000405d874f1072042c0d680f90f8a2eec08185f513c9040e0008b9700e20da42f485b481f303e400040d3804e02ec094832b00160e2406982e9027206b408b81030f8a307c09f841d18a60f9c2ab8a0113f632b4622882f173a044209fc86d1a36283c0958d3c8207040c013832b0e9e149208bc11716e9040e00080270176002c1c480d305d204e408a874f2626051c136816f0916067c11c937901da05e47f5813f0dc209647968457087a040c25a841d039e071c1e6845108f1051e00093130656201c2b6809728360ae445f81e71fea01c209cc00106561d3c06b8ccb1f064c4c07b81e70e1e400c0a684831c51034e0008027017604a40058389022a0cac3a7808f0216049c40387c501a6307a094c1f70552056c16683e303a9034e000897b035a04a40698b7517062d0423c8be30bea121c18b40d3800206b406984a3062e184418e85f481a7000407d94551fd24ecc06983e70bf20c044294129800206b40f080fb2626122c629841d038e069430885e91a3611e2093c00112f603ec090848b0ada079ca0d9002824300042918521062d02b650089fb1a1e311419283950159047e5ea800082370e4c097411797062d043428be2822b36e400040dd894a3852011c9eb13d2314468593770045002606e882f13d627a46288c7d19ae00244fb8b31168e012418590f7028d03ae4fb80e980d22d12071c12f073a0892062c3950449020699694e0804f015c000800b004e02040628fed024a130c05c80cd905e27ac6288cd7008a2d22062c0010102009c00583891fda41dc0f6804f0172030e05f945108b60f9c989841d04e215ac6d9938a817f00042618323065202d40ab812d24de0bfa05ac5d30b8d02060058243000202043bb80271e16427420e8b7d0cee4e2a042c00126264cc463a941b06221062040c001004e1ddc042808100160cac1c4909d009a20bc29d89eb197631f442983e718ea2aa40f2941b087a2aac188828305ae08549ca86ff16d90206000832b009a14ec04085d700f9021600087770656009c005838909863c2c4dc841d07ce4c4c2d5856b05fe198c2eb807d2a522df2032c39515b9009e00580c320ee02fc061808500163fb405c882f015e41dc0928389016a00042c180fb0caa08fc0328001004e072420780c4810b002c0429076818700043bb8b7d010b4274042882e817f02e44178b63017b32b420a8069073a28a205ac66d13d2311495c8752815f0e4c57c40a3872a2b82044c001073e0dba03dc0010e961102011c001098607b4104814901aa0d4a005c07b0046002c043c0010e8e11dc05d80512a96510c11b820b110e1edc3ba400b8016049c03d8337014a09f406192ea80f7002c0fb80890016008c043813d04a607dc09382a9066e075412a80bb004a04bc1048745106227ac4f4893d188a2e946548b9d218e1654827904705aa0c3412788e3111201ec3b689da810f002c093815b03aa07144f48ba5188a1cfc0fb80eb0d96021a044c2a925a900e610d815a805f00041d085d11449009e00085b90b6a1c4425385fa8017002c01180bb004e00bc01c806701121e3c41989eb18fa306c049cb310e8a2bd2044c0010046002c3a3802f2886014401c80bb004e022403386d70e2a02bc04a809327da097437d865a811346b458240678002026444381eb081e1d1c06881570176013c09685af0a92004c1918459083a0d2c331883313d23114685886f016900e6000802300161d1c017944300a21b5c41989eb18a200e400180c901e61e3c0514039800200bc011800b0e8e510c028883313d631f401c80e310a100e6000802f0046002c3a3944300a220cc4f48ba5188a27ac49e8c51027a1b5c3c78715090e09fc9c98cd70f321e5c0338dab0072108c8238b9d1f720fc465487c9037207e201cc05d00722c7a033c0010e8e510c028813d019a0ab2017c0010046002c3a380d10dae34c4989807101fa0d0c07a802f254207ac2dc84a728aa058c411913b015d00be0008023001634c4989874701a201c407e834300a202ec0128027106627ac4f48c7d188a342c033878f1e7e00ba013c0010046002c3a380892886014401340b580021d1ca2180510176013c068815717d60264443840f03d604b41a58663202902663a386d70e2a506405f4051800202ec3a386d7105202d2013c05d000220c44f48c4513d631f40448023001602ec09e80bd01d2009c75e88531e7e188c30e862107ce2d2c5988b5114722c7c57a809907de01440a38add0b660e840f693d310d903a6011800b027a02f44188cad0e8e022436b878f0e2a121c07480af034e04542bc8eb3063e2d4208ac5150c3a213c5a58b5114722c7c9698799066e052a074c831000621cc07940bd906227a46858c4513d631f40058023011202ec02780bd1d7a214c30883e701c604b40f885af015e221c0f586c10d8e198c3ff845901cb1074437949881c70004308800b00461d1ca2185a513d22e946228359055a413c5ce8fb904961f143318164817b20c44f48ba5188a27ac49e8c510112008c005813d0e8e1b5c3c78715090e506405f80bd019a226c1f88cd704fe4e4c5ce85750846411c19b876311ba01ea066c78f0e8e1b5c38a9419017e0d649d2884f08462e7419b9342817b)))) (q (q (ReplayFast.packedGroup 6 0x1874011885081cb0024005804100de036c01580ef015e198c0724095829602c45b6406b81d60cac0a181eb1f0604ea014c42f055e062a011c5730c3a00241da882f28ae3acc4f582cf0052144c01140638082018c04a806a82232b8c0598b7480d74e54004807f00d62db204ac00900fe05640378041030e051c0e184a3039604443728fb109e212140d180c102d6006c04a84c480c706b40528062828f05540194063835a00240a3818702ee00cc0d1806280ab160c004807f00aa0562036c5f50bd204a4036807083a301fc2c18822839f1b9c17a40018b3e00020e5c299000107263218000838f105c00041c5881a000201dc03b0001070e15b800081e303c4000406380c600020dcccc1000106de1628000836b279400041b38a7600020d8d4cf000100ce0198000835f157c000405d80ba17620d3c943000106862618000833f017441d4187830e00020caca3b0001062e540800082ff0d0c000417d953600020bdc1f5000105de0bb800082f3126c000417192f600020b7c7c1000105ae63d8000811b023400040ed81da00020b3d45500010596769800082c746a40004161a88600020afcfa90001023e047800082bb11ac0004159972e00020aac49f0001054e245800082a31384000414da6f200020a5c05d11a105266f78000828f18140004145862e000209fc725000104e6504800082573afc0004129a18a0002092d3130001046e8e38000822f017445541119fe20002081ca19000103f6784800081f7329c00040f799fa0002075cc750001034e2078000819b03f400040cb81f60002063c0f7000102be5cf800081530ddc00040a386e60002041c375000101fe1a0800080f7100c0004075880a0002037c3fb000101b611f800080cb08cc000405f847a0002020c39f000100f61d080008073068c00080350b4a3ada006c15700020d040158035001900567fc8b470c5201d2006c5a5001a00542798144806f00241da882f13d632ec63e8038806b000401582b124a61b9c94487a70511002e000800906ce000401a800900160e84945834107f60dcc15380ed094a1edc70a8056806b000400583a100124a2c1a083fb06e60a9c07684a522863afc09287b71c2a02e40668001001600241fd834122860e849458373054e03b425287b71c2a01bc1b884db0b4a068c411402398a231f403f400b804600dc08d8001001200dc1b380231d7e0fec092804f116600d40fa8041001602fa01bc00100123afc1d083fb137222d401b803d02b60754107899a807b000400483fb074226e401b8ebf116a04941a08035025612e484e803d0ae600fc0d6801f022e087c4fd403f800215cc00483fb0682077c06b821f0f1e27ec60d403d800200241fd81251d7e0e844dc8037006a427425c812b0e7a22d40988851140227ec50289811a1e26ac01e803f022e017c9c38b37106e320202fc73f0a6e197201fc00106560d043028ccb238d00d641789eb195a00fa011c00100123afc1d083fb006a0d9c02f81f702b6013c0ea81c513d201940fa8023017d0196103820880bf0004004803506ce3afc1d083fb024a013c459883513d627a46568c51188a00fc0f681f508ae107405f8a4714cd00fe63e8c51197600241da8039004e352c02280eb16a100e602e81ad003e155c7fc93832442063c9d286cb016237ec46840358002002475f83a107f604944dc88b5006e00d401c403780020cac1fd8c7b0866529201ac009116a099441989eb18fa00d40958103213900d641989eb18a200d40418026806b017441989eb18fa32ec2ab81ad003e032c9c186310c5e2e6c01a4027800200241fd802b173e494c704841d0b4a4e2c33180ee801711c402240098016009c7f68037004e00240058393010e2bf201bc0270016046c0058027006e002402080c1116602941af8636806f002401b8027001222cc00580c1015e185c41789eb18fa00fc00f40278002017c013807b0eed009e00480270016017c5198242804f0004005805f00120304062802700ca1874052832b035a007c0518a010e7a260412184cb01521f5406a826d0a4a122a02fc001004e0024052805f00da1ddc02b909d001203040d680a3818e20ba013c001004e12ec3bb40278012033c0058027048501ae0008bb5259e385a013c057001202940d6909d004e030441789eb18fa3cfc5b1404187262bd2013c3a500010026000802700160e240518fed008201ac26181ed00121d1c068909f017a1f5c60f80c30ad61edc2c48e1505fe12940e680ed2855030e00081ed2ab201c42f880f7285502f63a380bd0ad61edc40140bd80021d1c84f80d12ab2471c77e881b143d0026000800b01463fb403584c303da013c83b811b024a0e244598009018501ae00080a300163fb402790770236009c1c48041084202bc03582e90bb602f4417873d1166034484f888700e238546be84a501da054c3398802817b02bc9af907680d700040058389017a1d1c06880251a6201ac989807113f6079c6228457083a291a05ec00b116620bc4f580bd18fa007400f835f0c22214c1f3812281470004013800b07121d3c19580a3015a013429d880b101a307c042808f0a5607940f89196815b0004195874f09863c2c4dc93130ad614942398c1f039e0bfa051c001004e02ec0058389022a0cac3a7812901a651cc051804d03f6) (ReplayFast.packedGroup 6 0x3e00780010012002c07e8fec801f003c024883113d2342c01a803b16a1003e007800100920114005883113e632c4a068059170627a4685801100a90166000800f0092002c41889f3196250344f48d0b195a01a402ac00900fe022403787471a62034403880cd02fe02a407a860302761c4c51b4049801e000441889eb00aa01245a886d70e8e34e40338b6a80ab0124007800100ce003c000874701a20124004807f011201bc022800b106227cc658940d13d2342c62289f1120a27ac63e8c5100aa2d945708af9168a4e2478b811326363ac49dc85c9074e15d40d584b511ce214caa28a5f0266092c06a865b098e05fc789817880ab00043a386d7001620c44f48d0b174a3114299866d1f12335456e8f3d0bbe3fbc9548f488093003c0128000808b00040078039001100ee00580b315b900e603f80890dae168c3a387a30f9a0c1c88b820d0f0a196c65c8b8d09f900de2fa84ef079d00a602f8755038e084444380cd0251003e5be88310002002407e8029006e27cc658800f00721a6c4f48c4513d631f46288afd16ee4ee498d85c502260e9c4739545026e011c59c403996c614cc5be4037805200240008039006b002c41889f3196250344f58c7d18a200241da861d0ae616340228ebd226a4ef4018c513022d00a6000800910622d240148b7d13d2342c0058677087d00a62c181a303a206dc0b7806d0b71003e0058ae48003002c007822500120004062883513d2342c0608ea900ae02840fe400d801a01ec02a4001801e00a402481f70016056c01b8031000204bc07191af13d2342c007800b01660892000c035000100c634d800f04fa094c00580350412056c00080c5025e20d44f589f3197628846588de30c8e314400582250412095419f872d006218d40c480df026500a6004806f001e07dc005822502b600dc02a8029025e038c01d4029805201bc020806a80ab01fc0158183001900de00780350412056c10782c8806b00d4024800f001608940048f5f01d207dc09781d5006e391201ac00f02b6002c1128049006a03a4071812f235e27cc65889e91a16311408980c103ee094c78b80550d3607541ab8047052e04dc1d3818511ce551202ac00f03ee056c0058225235e27a46228f171a162e9412a81fd059a07042ef86f502823fba024c00f00ad00d6005800f044a02940fb8035018a00dc418403ba35e00de07289e8806b029400480550b060474037805901de17a42fb8586801f003c01a8f5f00110006004806f001601fc3a781af00820cac13680011f92050c0a987d70a4900ce547803b006603347c1402783360b82011c07f284202d42fe40158b0601fc0378041030e05640a381650bea06d40e185ad09de14b424283cf0a7a0482007c009076a003c41789eb197631f401381ad003e2ed47fc818f009200540118621168e2d2c0788af4802b002c0078027009206b45da882f13d631f400f818f19763fe44f8890500120ed401b869b002a18bc0a582c7059627645718afb19d22cda01bc00f004e00da024c00b006a06b45da882f13d631f400f818f19763fe4004806f076a1d3c02088b5022a008c317814b057604fc080817302ea052460f86e11e5a227c39984bf1556062a013c035001e20bc4f480090eba1b7c3e68a8f004e00340118048804f003c41789eb18a2016c013400f801201bc01a807f076a018c0d680e900e620bc5da89eb197631f47fc801f031e003c310814b0576025406a80a9014600cc9dd806f00fe072431f818b183e0064217844504da2a8204ac1ad00162ed400483b5105e27ac65d8ff918fa007c0c7862102960b2c4f48d0b012a4a9c088400f8c220024037807f0b06003c06a80a90b724eec89f818b079e10bc05a400f801620bc4f58cbb1ff2003a039c03500c603a40d68009076a20bc5da89eb195a32ec63e8ff9003e063c0398063001620bc4f58c7d003e18444f48c451976160c04d841d03f6051423d84870cc64df204dc009006a03a4005882f13d631f400f81ad19763fe45da806f00fe062c9dd80a901aa003e04a800f15c603fc57d409580162b9c089809a80e73cfc310809500e62d94078c647029503a6004806f0163023c0d74063801200d4005875d0dbe1f34547810b1fda20c44f589e918fa00ec3c78f831d7a03343088033023a0b8479f819b021d00ee547803b03ae0fdc01980cd043900d601a80a500c500d601a806380c6002c7f68b6d106a27ac65d8a4918fa4e540d6806300120ed40828bb50162455c0c7814a80b3160c03f806f034607440e293bb039d00d602c8035001620bc01189e915ba2d44072cd0b016500d600480350b4a00ac03780ef015e198c20e938b16f9016e4178023195a28e40748b5080b3002c03180091fda00a4037807f1cd627a468581a31f620554996801300b204143c781d701ea02340e2810300664eec02d87890a8e4ed202cc009005201fc0d18fb102aa004c99680e50c2e04ec0c9805903361cbc3d480f082ab01bc0bc84310b7504ee00583b30cee2daa072c00900fe3ec4037800b0b0600ac01a80ef03621b1204acb0500d22be2031c063012a0024005807f00de01040b58101014502560318009116a03949ca81ad00120ed44178bb513d632ec63e8a49003e18c4317809481cb002403188b5105e27a46228d0b01ca008e41789eb18fa)) (q (ReplayFast.packedGroup 6 0x18742b981990cee080c0559135154625f44c084b71a16253450085df21521aac2f78859037e04241f38181007a07b4009945128560b7c19480d5018e1d0c55a80710a022232005c0030002003400781ef000a004400580a51ebe0e2c1cb808a80170004001800f07520aac00681ef000a18742b98199077e01840058577265606ec2148e47134e28342e0401380221d3c020832b137203ac02681e50366307c405400d80020024001800f068e02ac05283bf03de001430e85730cee44d44c0819e800b0004001800901820efc0cc800f03de0044009869b002a06fc08982030156013400b82df0e860064006813104e60e2c17580b70b2e18bc4db89bf1a1625948da80051dcd006600080090006003c0f78391008e14e43a1857108160e5c211946f1d0e24c449a88ad1976314469d897520e23b9a00bc00f00221d3c020832b0366053440581570b5e307a00ac0030002004c0cc800f002200f405682df0406013c3a180bf02f601bc0698125072e15ac2d582ff0bae01f4040838b0b2d004e0008003001203041df800f03de0aac31380ab075238cc4c0805c801f0004008800f1a621d1c0688071003202ec012812505be05fc07a8051077e004c01792a103d606fc2dc81a50c66129c0b4840a80270004008800f0e8e0064698812502fe01441df80f501a201c405d82df004a004c0df81fb022618cc2da89b50816065c20e80fa8027000408d812b02ce4ab420584b508461142007c00f002228cc000800f002e0304052838b00223d7c1cb8001037e0ea4016400f80060004007801d00fe0efc00b81bf033200440378203002619dc2bc81130bbe262c4c98cbb11b6005416f82230722011c09a80d50152085495382730dbe1f340138032802b02c40084013800600040078011040600740378017037e066403b85830b4e04c400a838b0c2a008c16f8223183e006c1c88047003e205c0098029042a4eec0328699031601c418a83f70ad6149427585d30e46156a014c6150036004407b939f0ba615241e7844709d60ef2009c5830b4e185400d806f004601fc0ba842b07ee004c1ee913d054201c401b86b10369007e2c181d1032a00aa007c0010006002415583bf002e06fc00780010006002400b81bf02260ea4155801d076a0efc0cc80110262039c139838b002a0b7c1c88203008e1d0c1bd801f140227ec50289bb11ae343c622951f13563eec32381350b9638042d98f07031a06aa00fc001000600240cc885106fa18b40a582cb058e1a6200ac08f00290076000802905be007c20583bf002e06fc0cc80110446080c023839708460e440898bd10c66241c4988583006a169c00e80d5197609cc2dc84871f7500a600f80110e9e0cac0479291101a15ac042401f8002007c16f82ab08160efc00b8053037d007e00b8001000600443a782ab077e01041958115009a053414681fb01f1005e00080cb033200440d0812b007a007c41487d5014a033c1c582df02a200a400b873d0e660af46918082803f0004001812b08160684155803d019600441df803102a200ec30b86671f72283463e932b10aa007c3c783e70f9a11fc0be403b8002000c018812b08160efc21181a1055600d41d48d2d2a5228341f38c7d10a218440914035800200443c783470f9a010a018c00100060684008812b072e0aac0858007071600c430b81068063000400180110216001c1398171011e068415583bf007a04ac195874f0816108c06583a9024e34b4a948807141a0f9c3e28c1f02ca314c0a484ad00f100a653e825e802f000c00080c10556185c2bc8007072e245c71b89990442086467c8017029d0046000819c801f3aa4687806880170004001800903322f3c4c080688013000414d4003846a000600580010006002407e812f0e8a0752005c0030002056c39f81d4800700fc00580291fda00ec007803500120ed441989eb13e6314463e8cb1281a000c008861d0ae627dc2658c1b0b32163406f8030807f00ec01480930001000e0048035001e00e47af806f0076000439e816101a2002c00185a5027e05b40ba888701ba0272001c00b00523fb401d800f006a032400188330f1e27ac0798e1518a244da01dc0350076003a01ac02911660002015c6e102e900a6015800f0dae000439e805f181200240ae87b7025200a4005810100ea06e4068934b027d00ae01a8009116a00ac30e803f014e0e54022403f8c3a003c0008009012200fc25c402b80820124005804101b60024007804d26b60454037807f0dbe00ac06b80ef015e057c7c184b30efa3f3c5328485023d0126004806f001601fc07b80a302020722022c00100162b8c39f8ada806b03a4007401b83d6038200cc0cd02de221c0b1400f801e000400480fd0171003e84e80018012003c219818b02d601bc000800b00fe029400c810102fe02a409c8f130096220404b8323227a29f435982d3110e527a00cc00f014a0024219818b02d60304000800b006a06440de8d8f110e006400d81a7013e0ad40468138806b01bc03f8459227a0ca47a1804b015203347f0400f8002003c02280350016031441a89e91a16002c11281f701660824005822500220b347234045800200d401dc00901fa01bc005807f0e8e34c40688071019a180c0bf80a90e2603d42db85b90c9a07ea01ac00f00ad004600581190011) (q (ReplayFast.packedGroup 3 0x1d6462c898b131e102c06a80d918a231f44b8872d120a01fc03780a91c663a7c42c85ef0bda273410a84630352138c163949b004100260048011000a02ec3a380d10dae00f40f680bd0fae307c06187b70b1215ac70a86c3094a0734076942a801b000400781ef0ae20024008800501760b7c3a380d102ae013c04c888701a607ac096834b037e16bc331871f021a102a005c005002200e409e40098022001404380010012000c00781ef0556189c00880050e8e1b5c1df83a90ae234e402e8e3b1316269c4c086f5258e44748b1862525ae09da002c0010022002c0028a33077d001600180010016003400781ef000a) (ReplayFast.packedGroup 1 0x22001404380030002002c0038273001e07bc2b88011000a02ec16f8747077e003430e86770406058400481bf008e391c089871f0722))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h27 h32 h43 h44 h51 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2904 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1511 96),Z2315⟩,⟨⟨(R u7 Z296 7),(R (R Z3261 u125 125) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z997,Z3963,Z997,Z997⟩,(R u65 Z1684 65),(R u43 Z2401 43)⟩,⟨⟨Z469,Z3509,Z469,Z469⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4160,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u57 Z2083 57),Z2742⟩⟩,⟨⟨⟨Z35,(R u121 Z2944 121),Z35,Z35⟩,⟨Z858,Z3901,Z858,Z858⟩,(R u27 Z1546 27),Z2337⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3341,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3981,Z1032,Z1032⟩,Z1718,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3550,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u120 Z1196 120),Z4081,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1944 70),Z2625⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1413 96),(R (R Z2143 u44 44) u58 58),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3923,Z892,Z892⟩,(R u96 Z1615 96),Z2361⟩,⟨⟨(R u65 Z396 65),Z3401,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),(R Z4003 u51 51),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1794 u100 100) u107 107),(R Z2484 u128 128)⟩,⟨⟨Z566,Z3596,Z566,Z566⟩,⟨(R u121 Z1249 121),(R Z4112 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1977 7),Z2662⟩,⟨⟨(R u71 Z720 71),Z3783,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R u43 Z2188 43),Z2797⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z949 u91 91),Z3941,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1644 1),Z2381⟩,⟨⟨Z437,Z3445,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4024,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨(R Z604 u5 5),Z3654,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1293 u58 58),Z4140,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2022,Z2703⟩,⟨⟨(R u96 Z771 96),Z3839,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1478 u125 125),Z2276,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u120 Z2909 120) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,(R Z3967 u51 51),Z1001,Z1001⟩,Z1694,Z2416⟩,⟨⟨Z474,Z3515,Z474,Z474⟩,⟨(R u71 Z1150 71),(R Z4051 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),Z2573⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,(R u121 Z2107 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3036 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z3905,Z868,Z868⟩,(R u27 Z1552 27),Z2342⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1736,Z2462⟩,⟨⟨Z529,Z3568,Z529,Z529⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4085,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u70 Z1950 70),Z2633⟩,⟨⟨(R u7 Z688 7),Z3760,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,Z2154,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z162,(R Z3102 u122 122),Z162,Z162⟩,⟨Z897,(R Z3927 u51 51),Z897,Z897⟩,(R u96 Z1621 96),Z2366⟩,⟨⟨(R u65 Z405 65),Z3412,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1802,Z2488⟩,⟨⟨Z574,Z3611,Z574,Z574⟩,⟨(R u121 Z1261 121),(R Z4117 u51 51),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1991 71),Z2675⟩,⟨⟨(R u71 Z727 71),Z3806,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3231,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z955,Z3945,Z955,Z955⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨Z446,Z3470,Z446,Z446⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,(R Z1875 u5 5),Z2537⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,⟨Z1303,Z4145,Z1303,Z1303⟩,(R u120 Z2045 120),Z2710⟩,⟨⟨Z778,Z3858,Z778,Z778⟩,Z1486,Z2287,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2927 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3884,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1520 96),Z2329⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1008,Z3973,Z1008,Z1008⟩,Z1699,(R Z2429 u107 107)⟩,⟨⟨(R u43 Z481 43),Z3522,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1383 27),Z2122,Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3911,Z875,Z875⟩,(R u96 Z1563 96),Z2348⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,Z1744,Z2468⟩,⟨⟨(R Z549 u44 44),Z3574,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1223 57),(R Z4102 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),Z2641⟩,⟨⟨(R u7 Z697 7),Z3771,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R Z2164 u122 122),Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z903 27),Z3933,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1630 96),Z2371⟩,⟨⟨(R u65 Z412 65),Z3420,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1079,Z4013,Z1079,Z1079⟩,Z1809,(R u57 Z2505 57)⟩,⟨⟨Z578,Z3632,Z578,Z578⟩,⟨Z1275,Z4122,Z1275,Z1275⟩,(R u71 Z1999 71),Z2682⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,Z1460,Z2262,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3951,Z974,Z974⟩,(R u1 Z1659 1),Z2390⟩,⟨⟨Z453,Z3488,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2548⟩,⟨⟨Z619,Z3675,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4150,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 (R u43 Z2067 43) 57),(R Z2722 u61 61)⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,Z1491,(R Z2300 u61 61),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2937 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3896,Z849,Z849⟩,Z1526,Z2333⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3977,Z1022,Z1022⟩,Z1707,(R Z2434 u107 107)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3539,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4061,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3737,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R (R Z2138 u44 44) u58 58),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3917,Z882,Z882⟩,Z1575,Z2357⟩,⟨⟨(R u1 Z382 1),Z3385,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z3999,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u43 Z1751 43),Z2476⟩,⟨⟨(R Z553 u44 44),Z3579,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4107 u51 51) u100 100),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1971 7),Z2645⟩,⟨⟨(R u7 Z704 7),Z3776,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,(R Z2168 u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3183 u58 58) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z3937,Z931,Z931⟩,(R (R u96 Z1637 96) u128 128),Z2377⟩,⟨⟨Z425,Z3437,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1823 u44 44),(R u121 Z2519 121)⟩,⟨⟨Z596,Z3642,Z596,Z596⟩,⟨Z1283,Z4135,Z1283,Z1283⟩,(R u71 Z2004 71),(R u120 Z2691 120)⟩,⟨⟨(R Z760 u32 32),Z3830,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R (R Z2271 u100 100) u107 107),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3257,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3957,Z978,Z978⟩,(R u65 Z1675 65),(R u43 Z2395 43)⟩,⟨⟨Z460,Z3500,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,Z2557⟩,⟨⟨(R Z628 u69 69),Z3691,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4155 u51 51),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 (R u43 Z2076 43) 57),Z2730⟩,⟨⟨(R u1 Z804 1),Z3868,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1505 u32 32),Z2304,(R u120 Z2895 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u120 Z2906 120) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2317⟩,⟨⟨(R u7 Z297 7),(R Z3263 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3964,Z998,Z998⟩,(R u65 Z1685 65),Z2410⟩,⟨⟨Z471,Z3510,Z471,Z471⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4161,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u121 Z2096 121),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3902,Z860,Z860⟩,(R u27 Z1547 27),Z2339⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3351,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3982,Z1034,Z1034⟩,Z1724,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3563,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4082,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u70 Z1946 70),Z2628⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1414 96),Z2144,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3099 u122 122) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3924,Z894,Z894⟩,(R u96 Z1616 96),Z2362⟩,⟨⟨(R u65 Z399 65),Z3403,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),(R Z4004 u51 51),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1796 u100 100) u107 107),(R Z2485 u128 128)⟩,⟨⟨Z568,Z3598,Z568,Z568⟩,⟨(R u121 Z1251 121),Z4114,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1978 7),Z2663⟩,⟨⟨(R u71 Z721 71),Z3801,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z950 u91 91),Z3942,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z440,Z3446,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨Z607,Z3656,Z607,Z607⟩,⟨(R Z1294 u58 58),(R Z4141 u51 51),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2034 u56 56),Z2704⟩,⟨⟨Z772,Z3840,Z772,Z772⟩,(R Z1479 u125 125),Z2278,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u120 Z2910 120) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3881,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,(R Z3968 u51 51),Z1002,Z1002⟩,Z1695,Z2418⟩,⟨⟨(R u27 Z477 27),Z3517,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2577⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1377 27),(R u121 Z2109 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3050 u91 91) u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z870,Z3906,Z870,Z870⟩,(R u27 Z1553 27),Z2343⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,(R Z1741 u100 100),Z2463⟩,⟨⟨Z532,Z3569,Z532,Z532⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4087,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u70 Z1951 70),Z2638⟩,⟨⟨(R u7 Z691 7),Z3762,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1418 96),Z2156,Z2784⟩⟩,⟨⟨⟨Z163,(R (R Z3104 u122 122) u128 128),Z163,Z163⟩,⟨Z898,(R Z3928 u51 51),Z898,Z898⟩,(R u96 Z1624 96),Z2367⟩,⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3613,Z575,Z575⟩,⟨(R Z1263 u91 91),Z4118,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z2829 u51 51) u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z960,Z3946,Z960,Z960⟩,(R u1 Z1655 1),(R u43 Z2387 43)⟩,⟨⟨Z448,Z3472,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2541⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,⟨Z1306,Z4146,Z1306,Z1306⟩,(R u120 Z2051 120),Z2712⟩,⟨⟨(R u96 Z781 96),Z3859,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1487,Z2289,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3885,Z840,Z840⟩,(R u96 Z1522 96),Z2330⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,Z1701,(R Z2430 u107 107)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3524,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨Z1158,(R Z4057 u51 51),Z1158,Z1158⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1384 27),Z2124,Z2759⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z88,Z88⟩,⟨Z876,Z3912,Z876,Z876⟩,(R u96 Z1564 96),Z2351⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1745 u100 100),Z2470⟩,⟨⟨(R Z550 u44 44),Z3575,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R Z4104 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2642⟩,⟨⟨(R u7 Z700 7),Z3773,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1425 u91 91),Z2165,Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z921 u51 51),Z3934,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u96 Z1634 96),Z2372⟩,⟨⟨Z417,Z3432,Z417,Z417⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1812,(R u57 Z2506 57)⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,(R u71 Z2000 71),(R u120 Z2684 120)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1462,Z2265,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3254,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3952,Z975,Z975⟩,Z1661,Z2392⟩,⟨⟨Z454,Z3489,Z454,Z454⟩,⟨(R u7 Z1124 7),(R Z4036 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2551⟩,⟨⟨Z622,Z3684,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4151,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2070 57),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R Z2301 u61 61),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2938 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z850,Z3897,Z850,Z850⟩,Z1532,Z2334⟩,⟨⟨Z315,Z3335,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2435⟩,⟨⟨Z501,Z3540,Z501,Z501⟩,⟨(R u96 Z1191 96),Z4062,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3739,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R (R Z2140 u44 44) u58 58),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3918,Z884,Z884⟩,Z1576,Z2358⟩,⟨⟨(R u1 Z383 1),Z3386,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,(R u43 Z1757 43),Z2479⟩,⟨⟨Z556,Z3589,Z556,Z556⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4108 u100 100),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1973 7),Z2646⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R Z2169 u122 122),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3204,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3938,Z937,Z937⟩,(R (R u96 Z1638 96) u128 128),Z2378⟩,⟨⟨Z431,Z3439,Z431,Z431⟩,⟨(R u70 Z1095 70),(R Z4020 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1824 u44 44),(R u121 Z2522 121)⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,⟨Z1286,Z4137,Z1286,Z1286⟩,Z2005,(R Z2697 u100 100)⟩,⟨⟨(R Z763 u32 32),Z3833,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1471,(R (R Z2273 u100 100) u107 107),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3258 u125 125) u128 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z981,Z3958,Z981,Z981⟩,(R u65 Z1676 65),Z2396⟩,⟨⟨Z463,Z3501,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,Z2560⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,⟨(R u27 Z1328 27),(R Z4156 u51 51),(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u57 (R u43 Z2078 43) 57),Z2733⟩,⟨⟨(R u1 Z806 1),Z3873,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1508 96),Z2306,(R u120 Z2897 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u120 Z2907 120) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z826 65),Z3878,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2320⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3965,Z999,Z999⟩,Z1687,Z2411⟩,⟨⟨Z472,Z3512,Z472,Z472⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4165,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u121 Z2098 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3903,Z863,Z863⟩,Z1549,Z2340⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3352,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1725,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,⟨(R u96 Z1200 96),Z4083,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1947 70),Z2629⟩,⟨⟨Z682,Z3758,Z682,Z682⟩,Z1415,Z2145,(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3100 u122 122) u128 128),Z141,Z141⟩,⟨Z895,Z3925,Z895,Z895⟩,(R u96 Z1618 96),Z2363⟩,⟨⟨(R u65 Z402 65),Z3408,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1797 u100 100) u107 107),(R Z2486 u128 128)⟩,⟨⟨Z569,Z3602,Z569,Z569⟩,⟨(R u121 Z1252 121),Z4115,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1979,Z2667⟩,⟨⟨(R u71 Z723 71),Z3803,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),(R (R u43 Z2192 43) u44 44),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3210 u122 122) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3943,Z951,Z951⟩,(R u1 Z1649 1),(R u43 Z2383 43)⟩,⟨⟨Z442,Z3449,Z442,Z442⟩,⟨(R u70 Z1103 70),(R Z4026 u51 51),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4142,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2035 u56 56),Z2706⟩,⟨⟨(R u96 Z775 96),Z3841,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1480 u125 125),Z2280,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u120 Z2911 120) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3882,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1518 96),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1696,Z2422⟩,⟨⟨(R u43 Z478 43),Z3519,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2579⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1378 27),(R Z2112 u107 107),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3907,Z872,Z872⟩,(R Z1558 u32 32),Z2345⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨Z1043,(R Z3991 u100 100),Z1043,Z1043⟩,(R Z1742 u100 100),Z2465⟩,⟨⟨Z533,Z3570,Z533,Z533⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,Z1952,Z2639⟩,⟨⟨(R u7 Z694 7),Z3763,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1419 96),Z2158,Z2785⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3158,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z899,Z3929,Z899,Z899⟩,(R u96 Z1625 96),Z2368⟩,⟨⟨(R u65 Z409 65),Z3415,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1805,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3620,Z576,Z576⟩,⟨Z1269,Z4120,Z1269,Z1269⟩,(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R (R u43 Z2196 43) u59 59),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3947,Z972,Z972⟩,(R u1 Z1656 1),(R u43 Z2388 43)⟩,⟨⟨Z450,Z3477,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4031,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2545⟩,⟨⟨Z616,Z3666,Z616,Z616⟩,⟨Z1307,(R Z4147 u51 51),Z1307,Z1307⟩,(R Z2059 u100 100),Z2713⟩,⟨⟨(R u96 Z784 96),Z3860,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1488,(R Z2297 u61 61),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3886,Z845,Z845⟩,(R u96 Z1523 96),Z2331⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1017,Z3975,Z1017,Z1017⟩,Z1704,(R Z2431 u107 107)⟩,⟨⟨(R u27 Z486 27),Z3531,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,(R u6 Z1925 6),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1385 27),Z2126,Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,(R Z3915 u100 100),Z878,Z878⟩,(R u96 Z1569 96),Z2353⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z3997,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,Z2472⟩,⟨⟨(R Z551 u44 44),Z3577,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4105 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2643⟩,⟨⟨(R u7 Z701 7),Z3774,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R Z2166 u122 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3935,Z925,Z925⟩,(R (R u96 Z1635 96) u128 128),Z2374⟩,⟨⟨Z421,Z3433,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1820 u44 44),(R Z2511 u51 51)⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R u71 Z2002 71),(R u120 Z2686 120)⟩,⟨⟨Z746,Z3824,Z746,Z746⟩,Z1465,Z2268,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3255,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,(R Z3955 u100 100),Z976,Z976⟩,(R u65 Z1670 65),(R u43 Z2393 43)⟩,⟨⟨Z457,Z3491,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4037,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,Z2553⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4152,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2072 57),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3864,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R Z2302 u61 61),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2942 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3898,Z854,Z854⟩,Z1534,Z2335⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3337,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,Z2437⟩,⟨⟨(R Z522 u107 107),Z3545,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u120 Z1193 120),(R Z4078 u100 100),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3742,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R (R Z2141 u44 44) u58 58),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3087,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3921,Z886,Z886⟩,(R Z1586 u91 91),Z2359⟩,⟨⟨(R u1 Z386 1),Z3388,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1769 u51 51),(R Z2482 u128 128)⟩,⟨⟨Z563,Z3591,Z563,Z563⟩,⟨(R u57 Z1234 57),(R Z4110 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),Z2647⟩,⟨⟨(R u71 Z714 71),Z3780,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,(R u43 Z2183 43),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u91 91),Z3939,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R u96 Z1639 96) u128 128),Z2379⟩,⟨⟨Z433,Z3441,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1825 u44 44),(R u121 Z2523 121)⟩,⟨⟨(R Z601 u5 5),Z3652,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2011,Z2700⟩,⟨⟨(R u96 Z768 96),Z3835,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1476 u125 125),(R (R Z2274 u100 100) u107 107),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3259 u125 125) u128 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z3961,Z986,Z986⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨Z466,Z3505,Z466,Z466⟩,⟨Z1132,(R Z4042 u51 51),Z1132,Z1132⟩,(R Z1900 u69 69),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1334 27),(R Z4157 u51 51),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u57 (R u43 Z2080 43) 57),Z2736⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1509 96),Z2307,(R u120 Z2898 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2908 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3879,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,Z1693,Z2412⟩,⟨⟨Z473,Z3514,Z473,Z473⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1914 6),Z2570⟩,⟨⟨(R u6 Z647 6),Z3715,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4166,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u121 Z2100 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z3904,Z866,Z866⟩,Z1550,Z2341⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,Z1727,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z528,Z3566,Z528,Z528⟩,⟨(R u120 Z1202 120),(R Z4084 u51 51),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨Z686,Z3759,Z686,Z686⟩,Z1416,Z2148,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z161,(R (R Z3101 u122 122) u128 128),Z161,Z161⟩,⟨Z896,Z3926,Z896,Z896⟩,(R u96 Z1619 96),Z2365⟩,⟨⟨(R u65 Z403 65),Z3410,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4006,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,(R Z2487 u128 128)⟩,⟨⟨Z571,Z3610,Z571,Z571⟩,⟨(R u121 Z1260 121),Z4116,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1988 71),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z726 71),Z3805,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),Z2820⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z3944,Z954,Z954⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨Z443,Z3469,Z443,Z443⟩,⟨Z1105,Z4027,Z1105,Z1105⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,⟨Z1301,Z4144,Z1301,Z1301⟩,(R u120 Z2040 120),Z2707⟩,⟨⟨(R u96 Z777 96),Z3854,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1481,Z2283,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2926 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3883,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1519 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3323,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,Z1698,Z2424⟩,⟨⟨(R u27 Z480 27),Z3521,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4055,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),Z2580⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1379 27),Z2117,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3908,Z873,Z873⟩,(R u96 Z1562 96),Z2346⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,(R Z3992 u100 100),Z1045,Z1045⟩,(R Z1743 u100 100),Z2466⟩,⟨⟨Z538,Z3572,Z538,Z538⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4089,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1958,Z2640⟩,⟨⟨(R u7 Z695 7),Z3769,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1420 96),Z2161,Z2786⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3178,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z900 27),Z3930,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1627 96),Z2369⟩,⟨⟨(R u65 Z411 65),Z3417,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3629,Z577,Z577⟩,⟨Z1274,Z4121,Z1274,Z1274⟩,(R u71 Z1997 71),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2261,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3948,Z973,Z973⟩,(R u1 Z1658 1),(R u43 Z2389 43)⟩,⟨⟨Z451,Z3483,Z451,Z451⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2547⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,⟨Z1312,Z4148,Z1312,Z1312⟩,Z2064,(R Z2721 u61 61)⟩,⟨⟨Z787,Z3861,Z787,Z787⟩,Z1490,(R Z2299 u61 61),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2936 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3895,Z847,Z847⟩,Z1525,Z2332⟩,⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,Z1705,(R Z2433 u107 107)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3536,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨Z1164,Z4060,Z1164,Z1164⟩,Z1926,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3735,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2135,Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,(R Z3916 u100 100),Z880,Z880⟩,(R u96 Z1570 96),Z2356⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z3998,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1748 43),Z2474⟩,⟨⟨(R Z552 u44 44),Z3578,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4106 u100 100),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1968 7),Z2644⟩,⟨⟨(R u7 Z703 7),Z3775,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,(R Z2167 u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3182 u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z928,Z3936,Z928,Z928⟩,(R (R u96 Z1636 96) u128 128),Z2376⟩,⟨⟨Z424,Z3434,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1821 u44 44),(R u121 Z2516 121)⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,⟨Z1281,(R Z4134 u51 51),Z1281,Z1281⟩,(R u71 Z2003 71),Z2688⟩,⟨⟨Z752,Z3825,Z752,Z752⟩,Z1466,(R (R Z2270 u100 100) u107 107),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3256,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,(R Z3956 u100 100),Z977,Z977⟩,(R u65 Z1673 65),(R u43 Z2394 43)⟩,⟨⟨Z459,Z3495,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,Z2554⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),(R Z4153 u51 51),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2074 57),Z2729⟩,⟨⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u32 32),Z2303,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2943 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3900,Z856,Z856⟩,(R u27 Z1545 27),Z2336⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3980,Z1031,Z1031⟩,Z1716,Z2444⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3546,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u96 Z1194 96),Z4079,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1941 70),Z2621⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1412 96),(R Z2142 u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3088,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3922,Z889,Z889⟩,(R u96 Z1614 96),Z2360⟩,⟨⟨Z391,Z3390,Z391,Z391⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,Z2483⟩,⟨⟨Z564,Z3593,Z564,Z564⟩,⟨(R u57 Z1235 57),(R Z4111 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),Z2661⟩,⟨⟨(R u71 Z717 71),Z3782,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1445,(R u43 Z2185 43),Z2796⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z948 u91 91),Z3940,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1640,Z2380⟩,⟨⟨Z434,Z3443,Z434,Z434⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2016,Z2701⟩,⟨⟨Z769,Z3837,Z769,Z769⟩,(R Z1477 u125 125),(R Z2275 u100 100),Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3260 u125 125) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3962,Z992,Z992⟩,(R u65 Z1681 65),(R u43 Z2399 43)⟩,⟨⟨Z468,Z3508,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1901 u69 69),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4159,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u57 Z2081 57),Z2739⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,(R u96 Z1510 96),Z2311,(R u120 Z2901 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
