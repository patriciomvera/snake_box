import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 138553095848026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217821735768159698950) (lf 15772246187)) (node (node (lf 647175) (lf 3506547) (lf 647175) (lf 647175)) (lf 11879686315) (lf 16040714439) (lf 62129856946257)) (node (node (lf 47830836371475) (lf 139271) (lf 47830836371475) (lf 47830836371475)) (lf 101167217803412) (lf 136354006204568) (lf 1720444884831944766)) (node (node (lf 14832607389) (lf 117657945423896) (lf 14832607389) (lf 14832607389)) (lf 1432213954964602910) (lf 1892581) (lf 3473689))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 17047568510) (lf 11745419427) (lf 11745419427)) (lf 1486230763086635074) (lf 132507057873101)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (lf 4228243495) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 31338296188951) (lf 14630469639) (lf 31338296188951) (lf 31338296188951)) (lf 31339638497305) (lf 121510733455565) (lf 141304291885304)) (node (node (lf 10671579287) (lf 15704850472) (lf 10671579287) (lf 10671579287)) (lf 11806195463340117327904) (lf 1603340847750348836) (lf 3408169))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 128104984289447) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 10134659219) (lf 139269) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 186922681532436) (lf 141303956185273)) (node (node (lf 7969822190145161576596) (lf 10200743953) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 6376087583) (lf 3514795)) (node (node (lf 88521290481808) (lf 14227767368) (lf 88521290481808) (lf 88521290481808)) (lf 1630403) (lf 1612349146650951718) (lf 3473717))) (node (node (node (lf 630829) (lf 3195245) (lf 630829) (lf 630829)) (lf 11611234467) (lf 6376005711) (lf 132507192058063)) (node (node (lf 99516071190675) (lf 14630469637) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 981871590655615122) (lf 15435874321) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107757) (lf 122610245099679) (lf 3260687)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (lf 125908377182403) (lf 132506789388457) (lf 3490115)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (lf 963883583311200390) (lf 62129722662989)) (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 5436465229) (lf 1657386792662171696)) (node (node (lf 10256777031044682629126) (lf 10200743943) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819308695) (lf 12765696389844703002650) (lf 141304358887615)) (node (node (lf 2214846487) (lf 15704719384) (lf 2214846487) (lf 2214846487)) (lf 17114325167) (lf 1925351) (lf 3195163))) (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 1450129) (lf 3539325) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 6107619411) (lf 1007699)) (node (node (lf 10330428896601853558792) (lf 15435874311) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639529) (lf 139103053766813) (lf 3162371)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 1441185969377509408) (lf 15906676933) (lf 3522857))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289445) (lf 14832738507) (lf 62129856897071)) (node (node (lf 1220629) (lf 10200743941) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 1269787) (lf 12080021521) (lf 1269787) (lf 1269787)) (lf 12819341467) (lf 8523604047) (lf 3211529)) (node (node (lf 3422855203) (lf 15435874376) (lf 3422855203) (lf 3422855203)) (lf 55530236715075) (lf 131407277777095) (lf 3178813))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (lf 15772016811) (lf 7449731147) (lf 140203773485287)) (node (node (lf 117110136283283) (lf 15435874309) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 4093878299) (lf 16107044881) (lf 4093878299) (lf 4093878299)) (lf 11658900734476825231388) (lf 140202699579551) (lf 3178773)) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (lf 1026937276495052932) (lf 9150666052579048063144) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 15705358438) (lf 56628003266595) (lf 56628003266595)) (lf 40136939708425) (lf 68726792429645)) (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 10671562903) (lf 12080021511) (lf 10671562903) (lf 10671562903)) (lf 12752191638) (lf 122610379350171) (lf 140754603065534)) (node (node (lf 4228112411) (lf 139648178307096) (lf 4228112411) (lf 4228112411)) (lf 4228358201) (lf 1925283) (lf 3391779))) (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (lf 10920724719606218145828) (lf 129207314768067) (lf 139104396091597)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 6107586579) (lf 2039929)) (node (node (lf 119307280507029) (lf 16107044871) (lf 119307280507029) (lf 119307280507029)) (lf 12416622761) (lf 995415378645057692) (lf 3227907)) (node (node (lf 2214846489) (lf 119858847760436) (lf 2214846489) (lf 2214846489)) (lf 5570601027) (lf 130307497435301) (lf 3440941))) (node (node (node (lf 756683911430455428) (lf 3539301) (lf 756683911430455428) (lf 756683911430455428)) (lf 6789194545579406164104) (lf 15906513101) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 12080021509) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 120960574849172) (lf 8523849851)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 12752224410) (lf 52232909938719) (lf 3195149)) (node (node (lf 11476967587) (lf 16912449608) (lf 11476967587) (lf 11476967587)) (lf 46734412161093) (lf 15503777959) (lf 3350935))) (node (node (node (lf 1417373) (lf 3408241) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 14027448523) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 16107044869) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782356) (lf 118761685827734) (lf 139104060407996)) (node (node (lf 10537361557) (lf 16912449553) (lf 10537361557) (lf 10537361557)) (lf 16980091053) (lf 1144036915530023070) (lf 3162391)) (node (node (lf 95119098552483) (lf 136353804124246) (lf 95119098552483) (lf 95119098552483)) (lf 56629748359235) (lf 16040960235) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 139653412798566) (lf 11342766243) (lf 11342766243)) (lf 1477220814650114056) (lf 13429788193594314162220)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 132505178595533) (lf 141303419314385)) (node (node (lf 14429708439) (lf 14227767303) (lf 14429708439) (lf 14429708439)) (lf 1515577) (lf 122060556427418) (lf 141304359002361)) (node (node (lf 6375858207) (lf 117659019165736) (lf 6375858207) (lf 6375858207)) (lf 4228325409) (lf 195720318328900) (lf 3211559))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 10920724719606218129416) (lf 5436448843) (lf 9298240007368016167116)) (node (node (lf 3422740499) (lf 57349) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 186922681647172) (lf 25233924152)) (node (node (lf 119309428007061) (lf 16912449543) (lf 119309428007061) (lf 119309428007061)) (lf 16711622825) (lf 1826911) (lf 3350935)) (node (node (lf 2214830105) (lf 131953475846196) (lf 2214830105) (lf 2214830105)) (lf 13356277955) (lf 196819964190790) (lf 3277107))) (node (node (node (lf 237573) (lf 3457383) (lf 237573) (lf 237573)) (lf 8560118009301034107016) (lf 8707854109071898132676) (lf 140203907735787)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026295952) (lf 52232641372183) (lf 2072701)) (node (node (lf 10671579283) (lf 14630469649) (lf 10671579283) (lf 10671579283)) (lf 1548349) (lf 69825364418591) (lf 3326221)) (node (node (lf 1400995) (lf 125358553464916) (lf 1400995) (lf 1400995)) (lf 97926090784102505085681668) (lf 136905372803303) (lf 3506497))) (node (node (node (lf 253969) (lf 3506545) (lf 253969) (lf 253969)) (lf 4094009381) (lf 13893198023) (lf 9372026984762365821102)) (node (node (lf 7822230220957885309060) (lf 16912449541) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447573) (lf 136903762043033) (lf 69827243532351)) (node (node (lf 12684894365) (lf 92369177608216) (lf 12684894365) (lf 12684894365)) (lf 1135011022027194524) (lf 23623090208) (lf 3326231)) (node (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (lf 56630687883331) (lf 130307900137643) (lf 3457353))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 139652607492186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 118211393151171) (lf 1071986469458493610)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 11611234469) (lf 16040845519) (lf 62129856946225)) (node (node (lf 10256524826167014998022) (lf 1187847) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103366241058964) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 8117414157133615939732) (lf 119856968712216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564847) (lf 1925349) (lf 3490073))) (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (node (lf 15503515811) (lf 136355548954736) (lf 15503515811) (lf 15503515811)) (lf 1486237360290627659) (lf 132507057873069)) (node (node (lf 663569) (lf 3441021) (lf 663569) (lf 663569)) (lf 7449468967) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 31338296188949) (lf 14630838362) (lf 31338296188949) (lf 31338296188949)) (lf 66524279119913) (lf 139103053766869) (lf 141304291885296)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 1441185969646010416) (lf 15906709733) (lf 3424553))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 128105521160359) (lf 7315497029) (lf 1957999)) (node (node (lf 10403094675) (lf 1187845) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 121510599237829) (lf 141303956054201)) (node (node (lf 7969822186296669536392) (lf 10201735192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 6376054863) (lf 3547567)) (node (node (lf 88521156264080) (lf 14362001480) (lf 88521156264080) (lf 88521156264080)) (lf 1663171) (lf 16040927463) (lf 3506485))) (node (node (node (lf 9887797121271134814212) (lf 3309933) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 7449747535) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 14630821978) (lf 117108257235091) (lf 117108257235091)) (lf 31339638579237) (lf 1540282755446259734) (lf 141304224653533)) (node (node (lf 1286173) (lf 15436226662) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 140202699612367) (lf 3293455)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 125908377247941) (lf 136904835899561) (lf 3178821)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 25841275035683) (lf 136354743648356) (lf 25841275035683) (lf 25841275035683)) (lf 1035941177349128326) (lf 62129722662957)) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 5436465225) (lf 1657386792661942320)) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (lf 12416508055) (lf 12765696389844702937114) (lf 141304358756543)) (node (node (lf 4228128799) (lf 131951596797976) (lf 4228128799) (lf 4228128799)) (lf 17114325151) (lf 1892547) (lf 3244315))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 139654620758136) (lf 26940786663461) (lf 26940786663461)) (lf 129207314784459) (lf 139104396091621)) (node (node (lf 1712273) (lf 3359103) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 5839151171) (lf 1007667)) (node (node (lf 10330428900450345598984) (lf 15436144742) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8120639513) (lf 139103053717709) (lf 3187075)) (node (node (lf 14966841503) (lf 12080185396) (lf 14966841503) (lf 14966841503)) (lf 1441184869865881632) (lf 15369543845) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160357) (lf 15906480331) (lf 69826572574799)) (node (node (lf 29138736029715) (lf 10201636888) (lf 29138736029715) (lf 29138736029715)) (lf 7583703081) (lf 120960776315076) (lf 140754200232120)) (node (node (lf 1270031589472165906) (lf 12080783412) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12684976283) (lf 8523603999) (lf 3227913)) (node (node (lf 3422871587) (lf 1917000) (lf 3422871587) (lf 3422871587)) (lf 46734412128323) (lf 128108608413863) (lf 3277117))) (node (node (node (lf 1286277) (lf 3309935) (lf 1286277) (lf 1286277)) (lf 15771984035) (lf 6375989319) (lf 140203773485263)) (node (node (lf 99516339658901) (lf 15436128358) (lf 99516339658901) (lf 99516339658901)) (lf 31339638464533) (lf 122609976533143) (lf 140754468831452)) (node (node (lf 2214830101) (lf 16107315312) (lf 2214830101) (lf 2214830101)) (lf 12685058221) (lf 1144036915530088654) (lf 3195157)) (node (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8412670172895966150788) (lf 1080992019110461608) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 131956831289446) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 44535120453641) (lf 68726792429613)) (node (node (lf 1433759) (lf 3162491) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 7583965261) (lf 141303419363561)) (node (node (lf 14429659287) (lf 12080701492) (lf 14429659287) (lf 14429659287)) (lf 12349390998) (lf 121510733373595) (lf 140754602934462)) (node (node (lf 6375596059) (lf 98967321215016) (lf 6375596059) (lf 6375596059)) (lf 4228358193) (lf 1053968771944300706) (lf 3522851))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 102157552558725185994768402) (lf 3080313)) (node (node (lf 119307817394327) (lf 16107233392) (lf 119307817394327) (lf 119307817394327)) (lf 12416622745) (lf 1135028616763703452) (lf 3260675)) (node (node (lf 2214846489) (lf 125356405981236) (lf 2214846489) (lf 2214846489)) (lf 5033746499) (lf 1062977070777794724) (lf 3178801))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (lf 8560081976655523119240) (lf 14832738501) (lf 13503521126143398363182)) (node (node (lf 29139004497941) (lf 12080685108) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 120407194837147) (lf 14228267092) (lf 120407194837147) (lf 120407194837147)) (lf 104466222497946) (lf 69825364451407) (lf 3244301)) (node (node (lf 1351843) (lf 17046683720) (lf 1351843) (lf 1351843)) (lf 55530505183301) (lf 131407143297191) (lf 3408193))) (node (node (node (lf 1679517) (lf 3441009) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 14027448519) (lf 9372026984762366017742)) (node (node (lf 6641530511650192507012) (lf 16107217008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363446580124630417428) (lf 122060220711062) (lf 2089087)) (node (node (lf 12684861595) (lf 16912621692) (lf 12684861595) (lf 12684861595)) (lf 16980091037) (lf 1144036915261587614) (lf 3211543)) (node (node (lf 99517145063587) (lf 138552827412566) (lf 99517145063587) (lf 99517145063587)) (lf 47834058006599) (lf 131407546245291) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 16108044400) (lf 11745435815) (lf 11745435815)) (lf 1477224663142154248) (lf 13429788191944442740780)) (node (node (lf 1187857) (lf 3277179) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 114912791199888) (lf 141303419314353)) (node (node (lf 7895918115861830975622) (lf 14228185172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825639465) (lf 999920078253801626) (lf 141304359002353)) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (lf 4228259873) (lf 195720318328868) (lf 3227943))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 5167996997) (lf 9298240007368016167084)) (node (node (lf 5570224147) (lf 1105925) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 186922681647124) (lf 25233924152)) (node (node (lf 119309428072601) (lf 16912539772) (lf 119309428072601) (lf 119309428072601)) (lf 16711622809) (lf 6376087639) (lf 3416479)) (node (node (lf 270365) (lf 136351522422836) (lf 270365) (lf 270365)) (lf 13624713411) (lf 196819964190758) (lf 3309875))) (node (node (node (lf 368645) (lf 3506535) (lf 368645) (lf 368645)) (lf 1400875) (lf 1695823) (lf 132507192090831)) (node (node (lf 83417800140907063963435012) (lf 14228168788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 1540282755446358086) (lf 208915598884972)) (node (node (lf 120407194820755) (lf 14630920282) (lf 120407194820755) (lf 120407194820755)) (lf 4094074925) (lf 105785658223678075989245982) (lf 3162383)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 132506789404841) (lf 3522881))) (node (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (lf 7315234853) (lf 14966972619) (lf 9372026984762097385646)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 136903762026649) (lf 69826438225983)) (node (node (lf 14832378013) (lf 98966247473176) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 193520355377184) (lf 3375385)) (node (node (lf 125905692598437) (lf 15705260122) (lf 125905692598437) (lf 125905692598437)) (lf 56630687948871) (lf 16040943819) (lf 3490121))))) (node (node (node (node (node (lf 286739) (lf 3260747) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127008023044291) (lf 1941613)) (node (node (lf 9961593105864873607174) (lf 3375481) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 8781650092566125297862) (lf 62129856716849)) (node (node (lf 10256777027746147745798) (lf 1105937) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 846777897163456660) (lf 12765696389844703002698) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 125354526933016) (lf 1302559) (lf 1302559)) (lf 1564831) (lf 1876163) (lf 3522841))) (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 138554572243056) (lf 15503581351) (lf 15503581351)) (lf 120410416455883) (lf 139104127639781)) (node (node (lf 1187977) (lf 3473789) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 5704933443) (lf 9445818464106941382832)) (node (node (lf 84626873552489231146975240) (lf 15301640199) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279119897) (lf 121510733455517) (lf 141304291852528)) (node (node (lf 14966579355) (lf 136350717116456) (lf 14966579355) (lf 14966579355)) (lf 1441185969646010400) (lf 15638241477) (lf 3457321))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 14027432139) (lf 69826572574823)) (node (node (lf 10403111059) (lf 1089553) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 121510599237781) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 11274616849) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116994424494424216) (lf 8523604055) (lf 3383707)) (node (node (lf 1335331) (lf 14630469704) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 15638257863) (lf 3522869))) (node (node (node (lf 1286289) (lf 3342701) (lf 1286289) (lf 1286289)) (lf 15772000427) (lf 5302214727) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 15301640197) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 122610110881991) (lf 141304224653501)) (node (node (lf 2214830107) (lf 1916945) (lf 2214830107) (lf 2214830107)) (lf 68723570810925) (lf 140202699612319) (lf 3326223)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 954875284410613892) (lf 136905372803241) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 138553766936676) (lf 56627600613411) (lf 56627600613411)) (lf 1035945575395639430) (lf 68727060930637)) (node (node (lf 1302663) (lf 3473785) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 7583965263) (lf 1657386792527724592)) (node (node (lf 10268893331) (lf 11274616839) (lf 10268893331) (lf 10268893331)) (lf 12819161239) (lf 12765696388194831515674) (lf 140203773386943)) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (lf 17114325167) (lf 1892515) (lf 3277083))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (lf 120410416439491) (lf 132507057823949)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 5839151123) (lf 679987)) (node (node (lf 10330428900450345582600) (lf 1916935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 139103053717661) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4765294659) (lf 130307766132933) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447385737) (lf 14027432133) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 11274616837) (lf 46730922074131) (lf 46730922074131)) (lf 91882494582086001678942224) (lf 120960776315028) (lf 136904768684216)) (node (node (lf 10404368998033204142098) (lf 589841) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819194011) (lf 52232909938767) (lf 3326217)) (node (node (lf 10699336765825203077155) (lf 16107044936) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 55530505150531) (lf 16040911047) (lf 3277119))) (node (node (node (lf 1417349) (lf 3342703) (lf 1417349) (lf 1417349)) (lf 1053937981860438178) (lf 7449731143) (lf 140203773485231)) (node (node (lf 117108525703317) (lf 1916933) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 122060287959238) (lf 140754468831420)) (node (node (lf 4093911069) (lf 16643981329) (lf 4093911069) (lf 4093911069)) (lf 12685058205) (lf 1004422578034032798) (lf 3227925)) (node (node (lf 88255274378863047984037892) (lf 15705227350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 1117020816129425576) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 136354877866086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1477224663142154308) (lf 13429788193594314358828)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 7583965257) (lf 141303419363505)) (node (node (lf 10671546515) (lf 589831) (lf 10671546515) (lf 10671546515)) (lf 104465954029718) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 4228112407) (lf 11274879016) (lf 4228112407) (lf 4228112407)) (lf 4228358177) (lf 1876069) (lf 3178789))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 10920724715757726105608) (lf 1053955576194228418) (lf 139104127590605)) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 1744981) (lf 25233924152)) (node (node (lf 119307280507017) (lf 16643981319) (lf 119307280507017) (lf 119307280507017)) (lf 16711622837) (lf 1135028616763637916) (lf 3293443)) (node (node (lf 270367) (lf 126455917625396) (lf 270367) (lf 270367)) (lf 5570617411) (lf 1892455) (lf 3211569))) (node (node (node (lf 368657) (lf 3408231) (lf 368657) (lf 368657)) (lf 8560118005452542083208) (lf 15906480325) (lf 13503584177088541343790)) (node (node (lf 46731190542357) (lf 589829) (lf 46731190542357) (lf 46731190542357)) (lf 797232803100295312) (lf 1761367) (lf 8523833435)) (node (node (lf 10537361555) (lf 14362001425) (lf 10537361555) (lf 10537361555)) (lf 12617859226) (lf 69825364451359) (lf 3260685)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 55531042054213) (lf 1071984270166769830) (lf 3440961))) (node (node (node (lf 1679533) (lf 3457393) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 14966989007) (lf 9372026984762366017710)) (node (node (lf 7822122132367603810436) (lf 16643981317) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 136903762043093) (lf 69827243663455)) (node (node (lf 14832345243) (lf 17046683665) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 6376005665) (lf 3227927)) (node (node (lf 99517413499043) (lf 139652339056726) (lf 99517413499043) (lf 99517413499043)) (lf 56630151028807) (lf 15906726091) (lf 3408201)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 16644915320) (lf 127005338443943) (lf 127005338443943)) (lf 1477224663142137864) (lf 132507057873125)) (node (node (lf 139273) (lf 3375485) (lf 139273) (lf 139273)) (lf 7449485359) (lf 131955422773392) (lf 9445818464107210014928)) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (lf 3825639449) (lf 120960977551514) (lf 141304358969585)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 4094107681) (lf 195719848296484) (lf 3309863))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 3422773267) (lf 1089543) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 1531270608053633044) (lf 25233924152)) (node (node (lf 6789122479188201341064) (lf 17046683655) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 6376087631) (lf 3449251)) (node (node (lf 270361) (lf 138550545711156) (lf 270361) (lf 270361)) (lf 1614019) (lf 1612349146650951718) (lf 3391797))) (node (node (node (lf 368669) (lf 3539303) (lf 368669) (lf 368669)) (lf 163830319906859) (lf 5436465227) (lf 132507192090799)) (node (node (lf 83418980732527781374738436) (lf 14362001413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 12617996332616565440534) (lf 1711436586065690684)) (node (node (lf 14698143899) (lf 15301640209) (lf 14698143899) (lf 14698143899)) (lf 4094074909) (lf 122610245099727) (lf 3211535)) (node (node (lf 29139809902627) (lf 15705210964) (lf 29139809902627) (lf 29139809902627)) (lf 97926681115943859833552900) (lf 136904835915945) (lf 3547567))) (node (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (lf 7315365933) (lf 16040714443) (lf 9372022478413690945710)) (node (node (lf 47830433718291) (lf 17046683653) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524836) (lf 119311374647448) (lf 1720444884832075870)) (node (node (lf 12684861589) (lf 10201137176) (lf 12684861589) (lf 12684861589)) (lf 8523341871) (lf 193520355377184) (lf 3408153)) (node (node (lf 125906229469349) (lf 131956025983066) (lf 125906229469349) (lf 125906229469349)) (lf 98530627489893313900199942) (lf 16040943787) (lf 3539273))))) (node (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 15705342052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127008023109831) (lf 68727060930661)) (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 1712209) (lf 1657386792662171728)) (node (node (lf 10256777031044749778950) (lf 1187975) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12819308711) (lf 12765570287405265141786) (lf 141304358887647)) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (lf 2089151) (lf 1876131) (lf 3162395))) (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 1319057) (lf 3506557) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 10330428900450345598996) (lf 15301927012) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825541145) (lf 139103053766861) (lf 141304157634800)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 1441185969645944864) (lf 15638241445) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222821) (lf 13758980293) (lf 62129856897103)) (node (node (lf 84672462880915) (lf 1187973) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672361) (lf 119311307415701) (lf 140754200363224)) (node (node (lf 7969822190145161560200) (lf 11275477032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819341483) (lf 6376054815) (lf 3178761)) (node (node (lf 2617548835) (lf 15301640264) (lf 2617548835) (lf 2617548835)) (lf 46734143692867) (lf 15638257831) (lf 3178809))) (node (node (node (lf 1417361) (lf 3162479) (lf 1417361) (lf 1417361)) (lf 11745452195) (lf 6375989323) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 15301910628) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 122610110881943) (lf 141304224522429)) (node (node (lf 1946378261) (lf 1917073) (lf 1946378261) (lf 1946378261)) (lf 68723570810909) (lf 140202699579599) (lf 3522835)) (node (node (lf 55528894308389) (lf 119861129461846) (lf 55528894308389) (lf 55528894308389)) (lf 1026932878448541828) (lf 1117024664621465828) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 139653278580836) (lf 56628003282983) (lf 56628003282983)) (lf 44535120453701) (lf 68727060930605)) (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 5436448841) (lf 132507192107241)) (node (node (lf 118207768879251) (lf 11275395112) (lf 118207768879251) (lf 118207768879251)) (lf 12752191654) (lf 122610379350219) (lf 140754603065566)) (node (node (lf 2080595991) (lf 138548666662936) (lf 2080595991) (lf 2080595991)) (lf 17114325151) (lf 1925315) (lf 3359011))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (lf 89462576903014139050622984) (lf 129207314800843) (lf 132507057823917)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 6107586627) (lf 203417839091762)) (node (node (lf 101715094462613) (lf 1917063) (lf 101715094462613) (lf 101715094462613)) (lf 11511308765289616048152) (lf 1135028616763703500) (lf 3219847)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 5033730115) (lf 128108474179749) (lf 3309867))) (node (node (node (lf 684626317392527492) (lf 3506533) (lf 684626317392527492) (lf 684626317392527492)) (lf 128105521225897) (lf 14832771277) (lf 69826438291535)) (node (node (lf 46731190509587) (lf 11275378728) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 1270064574955225115) (lf 1187912) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 12752224426) (lf 69825364451415) (lf 3178765)) (node (node (lf 11208532131) (lf 16643981384) (lf 11208532131) (lf 11208532131)) (lf 55531042021443) (lf 16040911015) (lf 3309887))) (node (node (node (lf 1679493) (lf 3375473) (lf 1679493) (lf 1679493)) (lf 1417261) (lf 7449862223) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 1917061) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782372) (lf 122060287959190) (lf 140754468700348)) (node (node (lf 4093878293) (lf 16644186232) (lf 4093878293) (lf 4093878293)) (lf 16980091061) (lf 1144036915530088606) (lf 3277077)) (node (node (lf 88255274414894044026257412) (lf 131955757547606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 47833655337027) (lf 1117024664621449384) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 138553901154406) (lf 96218610196643) (lf 96218610196643)) (lf 12101424440460528091144) (lf 13429734148748914294828)) (node (node (lf 1695919) (lf 3195259) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 101553901283135817486237712) (lf 141303419347177)) (node (node (lf 14429642899) (lf 1105992) (lf 14429642899) (lf 14429642899)) (lf 12752044182) (lf 122060556427466) (lf 140203706269886)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 4228325425) (lf 59930162274341) (lf 3227941))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (lf 10920724719606218145800) (lf 1679437) (lf 139104127590573)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 46734814781461) (lf 25233924152)) (node (node (lf 119309428007063) (lf 16644104312) (lf 119309428007063) (lf 119309428007063)) (lf 12416524441) (lf 1135028616360984732) (lf 3326211)) (node (node (lf 2214830105) (lf 15704948788) (lf 2214830105) (lf 2214830105)) (lf 11880072519325024026691) (lf 61029808136231) (lf 3309873))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (lf 8560118009301034123400) (lf 15906611405) (lf 132507192090855)) (node (node (lf 46732801155093) (lf 1089608) (lf 46732801155093) (lf 46732801155093)) (lf 1080961229026328720) (lf 52232641470535) (lf 1702429936701104218)) (node (node (lf 14698127515) (lf 14362484822) (lf 14698127515) (lf 14698127515)) (lf 12752076954) (lf 69825364418639) (lf 3293453)) (node (node (lf 1368227) (lf 119860995244116) (lf 1368227) (lf 1368227)) (lf 55531042086981) (lf 136904835916005) (lf 3473729))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 119311441764505) (lf 69827243663423)) (node (node (lf 10805813397) (lf 17046839422) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 23623090256) (lf 3277079)) (node (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (lf 56630687899719) (lf 15906726059) (lf 3424585)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503532199) (lf 16913350780) (lf 15503532199) (lf 15503532199)) (lf 1663051) (lf 139104396091627)) (node (node (lf 270353) (lf 3391869) (lf 270353) (lf 270353)) (lf 7449468971) (lf 131955422757008) (lf 9445818464107210014896)) (node (node (lf 18143619768341) (lf 14362402902) (lf 18143619768341) (lf 18143619768341)) (lf 8120639541) (lf 122060489179290) (lf 141304224751857)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 4094042145) (lf 1603340847750348836) (lf 3375401))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 82814444134824463330082835) (lf 1106053) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 7969714099905612644488) (lf 17046757502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 8523604059) (lf 3482023)) (node (node (lf 88521290514576) (lf 139650057355316) (lf 88521290514576) (lf 88521290514576)) (lf 13624729795) (lf 196819494158374) (lf 3424565))) (node (node (node (lf 630813) (lf 3178861) (lf 630813) (lf 630813)) (lf 11745468587) (lf 5436465223) (lf 140203907735783)) (node (node (lf 83418980840616371454885892) (lf 14362386518) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1378130076700524562) (lf 1540282755446358038) (lf 208915598884924)) (node (node (lf 14698111123) (lf 15302008932) (lf 14698111123) (lf 14698111123)) (lf 8389107765) (lf 140202699612375) (lf 3244303)) (node (node (lf 55528088969251) (lf 131955623329876) (lf 55528088969251) (lf 55528088969251)) (lf 117111747289283) (lf 136905372803301) (lf 3391811))) (node (node (node (lf 385031) (lf 3424627) (lf 385031) (lf 385031)) (lf 90673421238059478307651620) (lf 14966972615) (lf 1974385)) (node (node (lf 47830836387863) (lf 17046741118) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524820) (lf 136354006220952) (lf 1720444884832075838)) (node (node (lf 14832345237) (lf 116558433779736) (lf 14832345237) (lf 14832345237)) (lf 8523341855) (lf 23622975520) (lf 3424537)) (node (node (lf 125906229502117) (lf 136354072559706) (lf 125906229502117) (lf 125906229502117)) (lf 98531217785703672605851654) (lf 131407411765419) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c5848a9b066a0dec10486cd074a0d6411a82fd047a2332090c0fb11ba2bd45c9812116722e4c45d8021173a13d418e88d911aa23445aa8b0911fa1b5447088ed156229442ae8ba9885e2e9e0af851e974b1cec3be8b8697271aa40148025004606f4096877d0efe1cec39e8815107a12f446c8b9315292e565bf88e495eb237407d8b9502422bd459cc8d5063200a40118327119a1b242f285e311e2239424a8b7f167210725d1c3190d952bd618e8af511a22e7e1bd8b0895eb2e7427a88d911aa2d5447e86bf06320c7419388d1119a2a6c57a8b9f11d12d5601480250e3a2d525a8cb5109812e8640a88a110752e7e0148025159623c438f88f90982204c40a88170e8a1cec39e88ab1076228c37f857f0dbe1b6c321848706b21814350823b05f92b2e0148023092a2b2a5cec8c311760c7419388d1119a2c2454d821b09e213bc23f81ab01312e6e3de881505e61ab425e4b998e7e1e045c34b978772102a5cac8dd01f600a40128023037a04b43be877f0e761cf440a883d17262a5426088d8972714e42bc4b918e7620542604b8f91aa2e3624a841c971714e42be4b89866a1b325c3c1bd02592e161b786f09667057c1ab4b218c5a01da3d4c7430f511e8e32786fc8f13222c3d145cb91d2172c278478785ee05365c086de80b303ec0128023031e06f40a6878900b22ccc47a405996421e1c39587c916ee0524355805b00b2009c0128023025a1df43bf873b0e7a1ef43ea82f311a22c241bd83a506b20da453b86d111f92e0e56a8a9696cb1524381414d837a05345b288f496ff00a4013859c966b18c459a4b3386562cca0a6c1bd01f605341bd8b0916fe23425c0ca370f7d2dfe1bd8149063a1d745ad414d8f1206f40c780fb029a2dde0148023063a0c9c46888cd1536087c553c8e911aa2ddc1fb8aa710b52d2e5a58b1096fb28dc40b4b7b8a7615e25bcc6450b712dde104821f11d223545bac3f70b7d2dce58888d8918319142dd414d804a008c09687810e7e1e943fc8b0f11a22d6c0a688c111f92c3e014802700462a6c1048235161e2352460c149118105360118025025a1dec3a288ab0efe1cf43ea814d07512dc62a2870091830e1c3ae414d80b2230400088b90e021bfc2ab854f053a05325b2c32b16c92dbe37f8b6d91562dae3a28b69910a1aca5b3c66f0e1d2d96012802316652d8e10f8adc8f1301640c78001117204243b9872f0f12052a5b0c57916bf1bf45aecabf10712d6e0138025004604b417b8b3f0ef92d6622e842096af0ad404c4b5591e22d4e260849516a3205c5a7c57f169b1cf441e4b4b90361b7c3a088a694bf297c4554b498bb21b1a5a3c3350d952d163c18b438e82223c35b4b418a9215f4231c4630df92cfe45087bc967b2b8437e4b3b892a23c259cc7f5166f22844244b358c6601da599c6b7025a223c598c8430f052b0e35a864515852cbe59386b4965b1ad4595c73d11112ca644a8786964f222444587d4964b1c0423786fe8ebb0d641a8414d810a05343ae8b2391321e22590c0590002052a58fc6070b352c7635b8ac10e012c6e26d846d0df92c663a288ab0e012c5e1c388fc845f0ce411788cc962b0dbc1a84b1386720c42588c029004a2c32587c419119a0fdc10f88e8961b128425e4b0b897a2362584c33506212c1e39f87a4960b1574217851e960718dc03b4b018cbe1c4257fc6b915fb1b7c57dc88715f3228444f4af789ea1b3257ac33915e12bce27a86ca95e3087c1894a9d8052009454e4aef8a721c02576c53f0e012bae2b084f295d32a0c1774ae78862147a3e2c7430f892b9640a873b15c7221c35b4ae195821ada56fc6b9110e22843de82f295bb0cc41894adb8e82206a56cc495083a1fd456bc73b1092167256ac4bd15a7213443b881895a3210c3e14acf8fea2b3645088149597191420e86ff157e1fca564c33f0d992b1e53987c0958b115c29a4ac38dfe2b064428abf915a22aa55ec5b915772a644424ab99112222c4394ab78abe13ca55ac3f50b712ace46080031172021410a875f0f37220c3cd4ab1918622ec1c2838301312abe3a28aad910a1ae2555c027004a0bca554c5d70d8d2a9e20c8aa58e821fea551c6250dd92a861fd84db08de16e254fc823111622c23f7c8830fdd1536254854d07f6136a54ec4a309792a0e35c8a830f792a6e19a8312953322b44294a9787aa1672546c44915192a5627a84ee95271c743874a918b1a007a547c44b050e01da546c44b0dd52a2e1c5838901312a263328a878e361c3a542c849150722844434a8190ee216253fc0c9097529f60c0835094f70d440d5851894f3057c28c4a77870e0d4253ac88d0b3229ce39f884c94e31aa4537c3d5097129b626f84bb14d7297c40f4a69870e1c5a533c71b0cb21c42532c72d0015298e39d88150975298606884ba94bf1d144094a5d8e8a207c26d4a5b8b76082418b4a4b801607a45254a598a4e01da52bc373148929561c3834e94a71d743a8c0630e5e1d42394c729001529462c78591003d293e06c8a4d8016292e0318729112a1d3a524c75b112a2022523c8530b712916314862700ed290e2b185169483181c51fc35f0db928f600580850e5a22643ae4a3b8eba021251cc6db146f1cf44514a358d5e1ad443d88ad110928ce1f685be9463044c27845d18ba20c5a517c0ef099d) (q (ReplayFast.packedGroup 6 0x10ca5c7c45307c92dde01f804309e6247a5b9c32116b7011c0964b5593ea13d44f24b4b8a7e27fa52cc52914b11ef65db87bc967713dc2784b39841208d256cc31f0d6d233654286b2909b0dec18847f98e7620ec2bc45cb84320c4a26cc8150e76105e44386b2872f2db4380439396561aca119c8770ff1016656688868003016446488f509b20c6400086c9072e1b2a000c8f509b200a401380230002234418d88cd0466178c2f288e511aa2b64478400191ea136418c8059119203ec46188bb0042105c35f800111ba2c2454d8393171d000647a800109b20c6420b88d50d5200a401280230b96236459d84bc89b3000447a80591192213426c839716170cec3654af586821b2a26cc6ab0d5200a401380251562234417987c30e821b1c40d84d895630d04364484d91ea00043558029004e00941198ab111a20bcc3de884d0f812ac647a800104662ac436086bf0d52016446480fb118622ec0148025004212f446c80ef028601441228a9a956300a401388151032213639d873f0f4221345bb859d11e223942f18b391199172e00088f500b2232407d88c316b62bd447e42338466105a26cc4fb1615105e47a80010d5201644648029004a1b3427d84f911b2235446e84bd10261d1440f841711fa151447684db07ee1624474441780021aa4014802500b2232447a84fb11b212f440a873b0fea13e446e88d500461c744788b9d092a136420b4233976a23d2000c8f50b96000402c88c904660e5c5d147c784120c4a1cbc029004613ec27c88d911aa237459d8b1084670c6436440018b9623d40008233063623342f185dd0bca239447488d511e22dfc424884b0e761cf443888a3148223e438c88fd0c8a1254345839716a91e1e19786da84670c6402c88c90466237436684fb1562236446a88150e7620ec3c388f90e3e1c6447888fd092a2e4c2a283990af91e1e1af8b4a865f2afc44e423380b22324082c4f90d99000646885cb11ea000418c87870d7e016446480fb118622ec013802300422c2454d8209020a23c41c988cd059608cc3d0873b102a01440a180ef16e504162f28b98800323d42e5831911a21e1c02c80fb000222e40828b090ee21cac3e3832f04522e6635f8059119203ec46188bb00422e3e0288145028605dc0ce81be8f0f016446486cd09f22e6446e45cb91ea172c02c88c90f0e237419d802900461b243658ab111aa2cee40a88190e761cfc3fa884d16761072558c4fb16e51e7e32c8a928f0f016446484f9176a1b2a2e5c8f51562172c46880591192009c012879f09f6236446a8b1117361e1c40d873b11f21d0441d871f0e321f0c47888fd05ee12545c98545072a15f23cfcbb50b9623443668b8f0e3e1c64478879f11f92ee63a288ab16e11e7e07d802700460c44189837b04122d5446688d50f3e08d25dbc8a10f412ac647a85cb11a2016446480fb11ba13e45da8ab1171f1e1c47c4ab1956223645cd873b0fea00a4011871f171e23c25cdc029004e00945cd478786be1e1a558ca9509e211fc5584b3b96ee2cea558cab106211e1e01380250f0d2ed602c833b11912ece1af86de976315145b88baf953e136a5d6c88b10452eae53584da974b22b440f4a5f94be1bf25cec4fb11b2235458887a5892a205c5a685768b97172c02c88c9068203ec5ce86cb09f6236458888190e7e1e925cec5cb00b223241a080fb118622ec0108b990d7e2e7447e8b0915360e3c1c98051028a050c0bb81be973b172c5cc80fb173e1afc02c88c9068203ec46188bb00422dc445587451026211c5888b7711b223c40778b5500a2050a5ccc05911920d040148023173223f438e88f10d9a13ec46c88d51622125440a873b0fea20ec20b84d90aed2e6602c88c9068203ec5cf86cd172713ec46c8b1114be2dc259cc02700462b2a2e5c8dd00b223241a084f90d9a1b2c07d88c3004e008c2e588fd0e321c745ad88f911e2236439c8815102e1cec39e87a111461b6c30388e50bc62334565c2cb0471172e46e805911920d0427c86cb0d9a03ec5848a9b06f6082446a8b390e3e23c456585ca971b2a644234b398de6009c0118b39119a08d43d0873b10921c8c5bbc5df17292d6e1a084f901de2a540a084cd0ad205ec0df4b558bc6177447288e916fe191442686ff0e7e22ca59cc6f3162f17943914b0f87ee16e257ac8bb00421b5447088ed14a203a40af80c680b3016447a832b004a008c35b888f0e821e0c5c3446388c2118a3b2c02900462e3239cc029004a1302090c0850e721d9202cc0fb0242016458788d1063a2c3c46886ab004e00940118af4961f2ddc012802317321e963d287f9161d2bd61798ba50f792ace1d486850af9016609080fb16ee0162553c37b16e11dee24a857c872700a401185dd154d08be42988ad0fe5016607d812100b203fc11781bd00520094011812d0ef61df43c087450e761cfc41588150f4a1fe458788d116b60e4c1ac88f90dde130446c852311c21fee254853b0a111e7e01480230f3e1e9c3a2874111561fec38084d908310e4e1af8b5a845f08bc36181bd00460094096877b0e8a22ac188837b16e22c5a117c1bd0046009409687810e7e1e943bf873d107a1f543bd87451156009c57a88d116b60d7c47c871f0e3223c447e85450e0215f437e837b06fa0e4c246864506222acc1174af5804e) (ReplayFast.packedGroup 6 0x19c03286b3110a221c3a2873b103e227c65a8cb786f229da65ac0ef06220bfc07d835909be1aa436f4cb199623282659c659195d32c66528caf870e1c42656cba5107132ae3028ca9994a1a8a653c73b113e1b6a652c65912cd328e28788150116021c291856c9943143c04580870ae5327e32286fc993b1ad43038a3899370d7c6484c999532227264bc8ad10dd322607781468a1f32244b7850f0d65324619786de98eb0cbc37e450f992225ac2878c7512e632244bb86d10a7202ac0548c95910a221c3a2873b1156227c37e86db0c86181439086a2992728e435a4b2d965a228a648cc8912de323e29c8c7a991b1914645cb6d0df93226287897718ea25cc40a853909ea31fc4a18c890d9a1b2c39e87229843045c610473d8da217944a3894f008e0c9c0de8579107220ec41e87450e761cf4455889f0efe1c0436f812b06f60d7c07d8b0912953226287897718ea25cc36885390116021c0338065066a0de44a5835f0dbe22743a288ab0e020dec2b8851106a1321e1af8c858af21b7c641caf91075320639186c698ff029c052811318fb0cec0a24c75902a022c04385230ae1143e63a896b00ca01a42af8535102a14e4287896f18f7317c4a7450f8e3213d4365850f18a9319630286ec8a1f25ac29c850e8e7f0324632450f929e1254165850f10ea1cfc41f85768e831d04420450f8e321a3434586050c86143c4b34c7981d20c0a63bc0a7014a0c641958943022613dc0a24c7580ca01a42af85350e3630d2638c113167531b61ca857898cb0f142674be583ce166a40ac06900ca2f9440a855f0a6120566258be512a614e4034806512ee14c42888c6512d6259c40a80a90156187c351864318da31c43a288ab0e060dec639c5fd06ad31c641c8847110a1acc4b785e50bbe253c4a3895f07aa15e42ce81bd03ce250c4a58af589f22bd240ac907118e1b9c38f896f14a21acc6198885110e250c1a887450e76043c1bd88ab102a031c38080c90d5212ea636c61f015602a463686430d4e1b9c38f896f16da1c0c637c37b06a131b605580a90d4a1b8c3504c6b815602a438f85d90d4931964bb853912a631944a74c698c861bf2632cc57107220ec3a2873b115620544b38c650dfa1914633c58912c5319635484b907aa318e2c1895e98c318142cc4c5f98ae31765a686b298b730544a14c5981ae0bca62bc4950aed315619c894698a722c4628c88b10ad2ede5db86b890f721ec3574c4f8c3e259a626c32b0d6d312e03480650a6d31261fb849509b6311e40f8745107215da61dc33b09f91d065f3874110f12f96043808b0ada14445f28539187531162c18966826f04e409b80c69887006400d859298832084450887c987730ec61fc58912cd30f619a894a9877254c4ab84a1120e231c4b18c390b0a161c00f894f09fa0fdc26d881f0e8a204c60080c9021a031a3fcc7f9102930e64b1895312ae257c4a78c3789420fdc1ea84db14d729ac25c4c359822259a610ca5112cd2a4648388c70b162a425f2c95312ae30844b78be50a72029c0528c331286051409f83190192305a619c32b186306f435b8579169b2d344444c218116021c0348065184215cc38c8536984330843654c2f86b21b7a5d5cbab180130b60f382f69857011c0f38aca9853079c2ce4c27859608da610c9570a72022c043806900ca15cc29b871918422d1c4a54c25903e1d14611c8390af130864a98c1d183f0cec4a14c1d81ae300460dc8150e7620ec60ac1bd0af12f964ab89530a72022c043806900ca03ec2b9853717ca25bc38c8c1b0d96252c60e83191286035c6008815037a1cec3be812697cb255c07d84a1014e029453684df0192207c60a87451296221406b894317ca051a60ec0a7014a0194463810d067603dc0a34c1b983630545a3896e982b03ec4ab84a109be207c3a28813110a12e460a810d12862f944a783d512be0c040fe8947065a1ae260ac0a7014a021c4838c150235306e07d8957019229b62508a6c98332e944424c1795ca30025a1c4df1686209a60ac333028d143e388870f0dda1bac1a3808b00d2180c2878c13878610ca608c0ab0152196430f86a2981f0b2c3444c0d81f62c22605c6430d41302625084b8980f14e4321870e980b0ce41894c03867e1b22600c4a109752ffe466859a97fb2a142cd4bf980d201945fc4bfb837a1dea5fcc4c50a612fde21a851e97eb1c6c3764bf38e361baa3a1c7430fb52fc62a286fc97df076c1804bed837a049a51bca3710952fae19a82fc97d312543434be7892a1a325e5c0a9014a2f2a5f2c3190d6d2f8e32185ba97c30f4c2cc4bdf87920fbc20c4bdd89561ca25edc3c509a12f6625284a714992f5e2ec871f0d912f5648188c30136033406a8a4c97a713d44a783d512a52f460db80d3024d29961bd83168f33002c3cc872d91321cb2397c72f079e29925e7c1bb14a7294c0424bcd87ee1254343886f148f22b45234bcb867209625e4c4a112ad2c3606b8b0c978f1d3c0314bc58abe255a5dec5390a7e2ef251cca3911112f0e2508bc181ae12ea5dfc3d50b312ef628b895a8e570dec1a747298e561ca25ddc3f709b52ede4478adb09752ed61ea859915a612e25d1c0850ca61d8c41a886a973b22543ff43eb8776111c1f5430b839e0c2c1804b9b8dde1bb42968b349733087c12b4b93951a))) (q (ReplayFast.packedGroup 6 0x25dc4b38545152625dc463890700d229442c783e7099e038c39e8942994730fc4b1850f194619146858d069a230b2c3464ca399de30fc4b1894f07ee328a687cb0f129d212642488a110e2303a651cc3f12c616e442a88a1113e328a686c3f7129d328e4b98ca30d75342e39d89769a130dec18a4d078c86191438789769a0b18744b34d038d8e30ee61d86c89a03181c1ea86db16fa12e240bc88b102d33fe569859899fb28dc2cd484b9116212a677c9670a1e255c67e8cef09e533f6483808b078230fc205477f91161dfa42cc859116533ee300851e99f3222c40b87bf05e233de35684ba98ef241c0458a9118ed33d6368860716f2326436d47f791161fda645c08900ce231c4838c8a99e705b42bc4cef822e3396463890714a12fde00d80c517ed338e39d870e98d71c9c6354cbb8c020d5265cc60106ad32c63228c6699170764528826c9843231c4838c8b184213ca645c907011631de1e0840a98d719a43874c5b8c0e2efa437c3d509811f6e06283508d770194034853112b61f6c4b7886f12d61aec4ab853b18f51aee28786bb09de231c4838c20955f2a044124877955e214a437c87710dd2c7656086fc90ef1f6c4b78cb10d76256c28786e70e3625dc29f887719ca255a43bc95b0daa338c63b8b1c90df1f6c4b78cb112b621bc61a897690df1b5429f886f19151f6e2878cbb0fb625dc43ac3870e251f6e658895b0a7e1b5465d8c450d761f6c4b5886f0dfa22ac45688390d960cec62d486f815602a463547db92b614fc43783590d960c6419d83391286251c0de82cb07561f6c3ee88450af121be33f895b0a7e1b5403380690dda181431e886f06f617dc1a7486f90de258c3228701116621dc43a8cb90d0d21be36586c7063217744a7894705962f9c4378875115a21dc45587d716e20ea44ab81bd18fe250a65dccb1188a1aec4ad850f00ca231c03486e70e321c7c4bb896b0daa14fc65d8957152a338c67784ed07da33cc4b1840507ce133c060812f066a03ca679cb7918a61c0265dccb112b61c644bb853f0e3e25ac3738cbb095214fc36a883b10822284421882d116a14246378b7099e32de462986fc99df338c27686cd07da256c29f86d50e0222c4445885716f217144b14ced8c0e28e2675c35915f933a61bd830e99cf12a45dd4ce58d66153c254888711122284445882d11623382671c37b010e01941a88161018a13ba670c6d50a121c04637c14918dd337e19486bc99bb1a2c66dc87710e933461fb8ccd892a1052665c6b300b212e2634c4a90a763122568c53f0daa322a40dc81b15a20bc23afc75f010928e651c86b2957b2af43594bf995f61aca3ffc43b08411e0e44a87ff08411aee4ad850f014e029403280690a6214d45fc878318d204f427b84fb0632255c4a7896f0a761aec4bb86b91112222c41e8c5719a225aa35dc4fb12de13dc4ab811d0d76332a660ccc118ad1aee36a84a90a762b845b881950dfa0a94481809b0d76221c44288a1115a20b440f85050a12136c23280b7198702143b088690eee040a635c64319b931a62878ccd12de13d44a78957095214ec66189770daa336c635871f015602a44b183f709b6209c42188b518d2337662786a298d331a44bb4c6b98d6195c4b34cdb8a7612a44b584950aee20f4445882309b633661fb8c6798ce259a661c4f512ae253c38c870f0c86330c4b18cd787ee333e26d882510b321dc42c85b8999b250c666896b199e2224445883d129e335624a8cd3837a15fa666cccd12ee143c668c71b194a1c3a667c6b109fe31dc35e4ccd92863316666888b107a3312666c8890d65331629f8c148f0703ec3c18977198a332e36a853f09ee13ec4ab896f0952137c40f8827115a210c41c8885116a33262bc8b71198f0e6435e4cc58f0625dc29f80fb128633144ab84a909be207c45688391829331627a896f1866250a65fcb5d0af12d3e19286b68f07143c65f84f709ea253c4a1896f18ee2d3c387878312c6330e3348966969f1c6c35e896b111212540de8b4e8f07250c07d870f0c8606f435e888d1112223c43b888b1086216441e87830b7215fc209812a99832d3435e4cbf92ae12a429d895701f6137c40f88ad1072316c44284fb0d6625ba65ec57f196b210c420473b870e1cea651c50f120e231c4b38a510b06057c4af851f0c0e1804370835906a9328600d815f17ed1cee287873b12ce1d1632c87168e771cec2878089010e019c0328717069e0d443a28161003232fa3a2c15f0e89323e57d86e08e771b9c03380650e760de240ac6070b311d160458089120e231c5488a510ced1cee373850f0e2e1cec65287268e77022c0448907118e1c745848335061e173c33b85fd14a203141ab450f810e241c29c88150a1e32843a2896b191e25bc6518335197a33043858b091976046c41d80e90e760bfc44f8cb49983328c647896f066a328440a850f011602240438067168e13142b683010a220e1c38881d306ae32fe2fe826c99473284651806900ce01941bc8a770a2214d265ec0a7014a0d0427d8c88997715dc65cc495129d32de303895e996b0d643a2896b194625cc370860718c7318c4b34cb180d2019429a4c8f8e8a323c4b547458a72328c6508cb10e3a25bc2878c331286021c045856d0a222054385874500ce01941998cb68e8b25cc4ab8c331286) (q (ReplayFast.packedGroup 6 0x7a413c905003d023e047801e811b023400f40438086007a020c041003d00f601e801e806700cc00f47d19176007a048c091003d00fe01f801e80c71f44031400b8fa2002a3bcc7d10ef11d363e8874c810b20d40424735906a1cd23aac8690ea91cde43487368e6721a4399480590d22012398c8830e611e5e44187968eeb220c3ba476d91061db23a5c8830e951ec644c87b089672264259481191322182400c89910011eb644c87ac8ed722643b54793912a1e4a3d5c8950f551dc644a87708f23222c3c8480f914221f21dbc8a1076d073645081cc8fc3228441647df915a21ea3acc8ad0eb11f76456882a8ec31f743b040bf8fba02fa3c2c7dd0f091d9e42187668f77210c41847b99086209a36bc89b0dad1ec644b86d68f27224c36b46af91021aba3c8c87f0d5d12ce40784b28f1f204425943b78fbe0eda3b3c7e1076d0b7e3dc82de8ec71eec16f427f8f6209fa0e6c79103991d863c981cc8eb31e3c0e640bf8ece02fa042c76301091d563b0808480c71d6403147538ea6018a39bc75500c5002e39b800a8e6b1cd400547338e66002a398c731001534be0218d2e97a30c745e842cd81420b3206ec02501b9037e01280de83df009c0f741eb804e07aa0f6c02703d9042601b8108820700dc0814107806e041a109c0390425085601c821487fb00ec1fe4401807610021ffc03b07fd0f6e01483da87b300a41ec43dd80520f72025c023009501260118048892f028c24b404d8046013206dc02501b536463688a3e9b1f1b4437f4d8981523622228c0ab08a131fe27c8c7e972f010c5cb4c118e3630425c7c031171d1276055849c8813010c204440d80861032205c04308150fa601883e880a300f4028449f8156127a24dc0ab093503ce01680f281eb00b407a40f7805a03da16ac0a905a90b6605482d88383029c0e041c3814e070a027c03d009d046e01f811a87cb00c41f240f9805a03e216bc0a905ad06fe05381be844f010411343e780620f9a103c02f040d080e0178202840b00bc1024201805e08026aec02d1ab934162238d0487d700c41f54d8d8bc61b326c5c1f303f209b26c4c28105ad361e0de831d074936160c085371b0701d41bc4d818c3e27726bfc69f08ee1a9a6bec42f0909227e44f86b68bf317e428e47bf91161efa6bdc54f13ad227e44f88869af306941a84d77895227526bac6210c4601da6b9ca450dd935c6132834e8eb71d6c0424d6f850e09b26b6c27b05dd35ae1b386de9ad3152c3804d6781a60d9c178475780c620d43ab4d65872621ca6b1c6df15f220826b0c6d10db91cb6396800a8fcf220c3f34d5f90161f9644c87e49abb030c0b880f69ab707541a74d598b06161c136834e9aaf1b4c36d489f9142227c36e4d5585060d3a6a9c6690e2d354632187169a9f0abc1ab4a49892e29240424d4d84d60d3a6a5c53909d935262af87169a8f178c3644b218c0e2c8264bc68710a7325c4294d458b0627726a1c4a913ad2c8634486dd0c772be4438462f8c5e2c8231cc63900ea18ea3f5c8950fd5350610f830e9a7f088c18b4d3d80e601c431e4d3b8a32145c1498173151a01da69cc1a703562a5269bc3f70d6630642714d35914620f467986de9a6715643804d318d56216437f4d2f881211cc24086a09a5b0acc1364ae98d562ba2695c52d0a5601da692c5430afa117c26d4d158d6a2aee55d85be986b0c0417e817d01e91146228849a97271794601487d90fa1aba5bbc3d513892b3e56784189517349438e8c3509aa2a2c2af87130e1e2ddc333838f01312a2e5458d1496af01045ab4a8b9a4a30d438e861f0cb22fd438883471516180c00b8b929a2b349438e8c351a4224bc68a4d298bca349e19c86c89a4b159c5444d2387aa272a690c6671a3f0e343884d1d805a00c42674a6f894629ba68dc5df0b65346627a84cc986b1c7461a4d1581322a2c68a4d17871e34562b487129a0f079c6838be49a2724dc04c4d0b834e13ca3adc8950eb5341e56382ee9a0b0eec21a4c6b8b722e342cc4c41805a05f459a4b6b8d5e310426d488992c622244bb8ca30cfa143c5b58c6b12cd338e393870e96d7258c44489770a1e197c6714889994625cc368867d12de257c677809b11861514359888711122284445889f107a22c436f86db0aee15e45288b7102da09f4303861108c60a943a7c0630ca61d3c433c89510cd207e5b5881e994733bc35d85230cfa328c4b74ca589722b4c2ce4ca392be254c625c4a11046332a61cc387062d307e1ea8415159e12e2411c3d5129d19f633e850f1082208a5f8c60b0b35210638c8874904733bc61f867d0d76148c4b389770a8a13542c18c388e7b1c64387467d994625ac6258cef187e258c287867d09f6250c4a783f712e62fc44bb86d10a8a06f42bc883d1076210444588a11086208c44f88b509c62ecc5b880fb173e252a33ecca312d6312c61f8cef0a1e1cf42ef867d12ee215e38e86c68cfb328c4b5850f19de30fc625873d0bbe02ac054808901161bcc68286a10b0619f239ec97312c6253c1fb873d0b72215c44588b114a225dc5f8cca5152529463688bf091571b4436d473d8c862a4c4bb85450da2258c05580a90e7a1a844a7860507ee1b6c451889d113e222c45688a11046215c455883b09c616fc5b8857901f608241bd81bd183e0c5239ec6431526) (ReplayFast.packedGroup 6 0x2d0a30bc7570c2d3ba644e87dd0a09297635a84a114b93b9e25e8adb0d5d3b966288b0e9dc70fdc4e04ee18dfa19145084edf806a00e449281e704693a860518ea0960718d45814edd9c5a079c4ae4edb87a2105276cc03b006e138276bc063101938361eb86091c193b562ec86cc9da7183436d4ed187ba1f9c3a94ecf907a34d46ef8bc6823f2eb440b8e19023e3002766c3c90e593b2e43686529d930c9c0de83a89d8f182c3444ec5841a16ea761c4cb1d830eec22383e69d7f320c2bd4ebd8bbe1c8a75dc74b0ea53ae629184ca9d6f06f406e4e9f9d3e105275ac5771d6706342bf4eb18926110c3434eaf894612e2756c3ef1d453aae27b84cc9d53148c2664ea7888e1472752cb8105e1216632783f510b21e8a751c4ab09b50b1e163860f0d113a86050868a9257028c495461790c6185a74fcba50fe53a762eb86cc9d37138c74cc825046636ba74bc6110c261d4274ac177037d3a4e07d8e189d23128426d4c7d822613e463e4e8f892a1a2a746c7dd107139fe73f85169d1703646004e89892a3842743c3ed18e13a16249868a9d0711fc2b84e81808e106273fc1a50a3939f6110830e9cf705c406180f28803011c20d8401083936be01d80351b5e245273ccde7130539de31286f09ceb012420d4e738c26225a222c445093539c64a58013002e00544344e6f952e0f5430881df17b212e2736c32f0e012d2e451889d16562afc35b8b4b0e0139ae4ed864513bd2406210880700c624040054e69887215da733c48b07e6106a732ca8305e1398e27d86ca9cc300544184e5f802a22026d8cdb101b9397665a85789cb7138c26d80bb0205396605784ad09bd395e245857c9cab13d427d89809ca700940118b869ca3044c0a14e4f883a2532726c4ad016e137a725c18b0af129862538a609637155c58d4e498aae2ebc3d14e238a92388a723c9b90c8a26d2722c0d50259390e37786ed0c6e2962067c75b147638ec5db84b907ae0f3c5e380cf0e5939061ea84189c7f151470c4e3d978238ee25284a70e591f063e08a73152d38e63ad875f0e620f2c5e34e3789f2379271ac0d901a22f1c3a987290e96083402582349c6712844fa481b90363002718c223080e384a717c3d5097938b604e80a1047138ae14e82a30461389e35b8887159a389a714c75b178e0f5c2604e278eb61d7c5e383cb0e62389625380d1176d0f2e25283cb0971388e23185769c4320ec62b4c7f928631fc4ab4e1f87aa168270ec58311dd386e2ef86c89c33128426f4e17837615e270ac0d905e1384e00b801300813846023841c9c1f182424986869bef079c5f286511bed38360f385a09a771bbc69d86ea9c1711ec6824e0985e612de25b859c9c0f2ddc2604e05958e0bca701c4951ba9380625284a70e5137fe62b898a9bfb277c6fdcc5713812c2e27c8b0a9bf312c43984df78b3a28ec22187509beb186403188649be7011c3af841b083a1fbc200c3ad080137c649d86b49bdf13d43634ded92c224a45294deb808e37a60de812a8e7f2cdc59f859d0e7e0bca6f3c4f71bcb044c2774de3841e083451e4de189ee132a6efc48f0aed377616583a29bb7044c1884dd983c60bba10ac239046e071c10a4dd78596226a6eac2cb0d15374e2bb8dd1943612544e54dcf89421e444584dcd974212e252eca5d11092d7e3228b5f18ad372e0c085309b932a7c37e4dc796e2361c6e2c743116d370e5d2883918ad370660a897a9b7f203c45786fc9b7b274c1658be6882f203c20b4dbb823e15e26dcc5d90d9136de21c84209b6b13ec5854db381f60c426d8c76d0ea536be24a841a9b5b028c04f857c9b571f846d18508900b1e3440284209b5327a429d89f692b7256c00b8013002a20b26d3c3db00161fa26d2c7830fc5368e26f818f101e052c16d87310f1536860c480b702ca052a6cfc33b0d91367600587f09b370f544e14d9987ae12e26cbc4210e62200a6cac9b10a7626ba6c9c9d70a7627526c4c801084124fe25484de92770ca418f8992926724cc49bc53f0a8a279a499c9f50a76280a497c5670ad2005a495c493091a294a493c08b010e15c2491c043007e13c224ec4750939247e36989fa920f241c50d491b892a011c20d4917812615ca2b7c02f005a0c022b5c56f012a15aa489c091011a15ca487c1a90235242e0e982fc80a3029402849078c0e281a482c58f0b22007a47dc8e30a6a132a471c4cf02fe132a463c117062122ee00c88ba9133074444c48bf867625ea45dc0e9115b0c0417f828f040522861f384ca913706f419383aa91330a0c100489783ca166a00fc8f3003d224e46f88929117236c445488391f6220a440c8f7110121fe47f887e90fb23bc43e487b91ae21ea434c8d310d121864658860908723ac421483591ce20d2418c8cf106120b6471882c8133231c04c482b918e20aa413c8c5104d00f6015803c806722f401947d180421f4244ac2a71b1101460158050809f00ac027404b813a012a024c09d0091013604e804c809700d40254049806a0122026c0350099026645f8098802f005c04c4015802a0262009c0130131007e499801e9127247c00f488b9236007a441c93b003d220649b801e90ff24fc00f487d925e007a43dc917003d21a6489801e90c3242c00f48439256007a41ac927003d20c6487801e905b248c00f482b920e)))) (q (q (ReplayFast.packedGroup 6 0x3ff679e8011001e0034018882d186214fc7fe5003801a0044007856f1df6400c449811910c206f4803888f196a3eec44180311a3a20b427388d70af215fc29f849511fe23cc802c71b0e253eee4438af9001e0034008886900da01ac36c8379200a3eec41650079e7a1af2802c011001e00344438af910fa0d3c13480991fde3dcc47f500381f6003c00680111e7a01b403584d50d6e046c44281a703422e947fc882d00620de41a84efb9c3a239c007800d002215bc4348f3d005a00ac77d88eb1ebe13dc46f8ad9110a2e94099813d01f63fe4416803111060d7c8018d411062079c5748afea0072b644488743110a2afc70e88e71e7a00ac008800f001a00bc1bd830d07460af4128883103ce2ba45b88ffd870e23fa7fcc4a90a76137a099c06b026606fc0ce83109ebf01ac016802b03353bee035802d0056066c3598885174a22345408887167e003c00680110ade21a479e88c5117a00b4015802109ee235c46f83f71a2a16e410482a31ebe04f407d8efb1a6e138429d85470a8612b4416875f00621cc4441835f1fa93d7e0358133037e067418a4f3d8022003c00683191e7a222c7af88810ade0c7c4344f5f86320044007800d0ade21a47af8ff180d600b401584fb03353cf618c8011001e00342b788691ebe3cf447f8ff910423fc447b8ffd2009394627c8e509ffb003c0068011063215bc434806b005a00ac18d88cf1ffa400a802c319062203ec0898e3f11bd3cf6007800d00220c647f888f70ade21a418d831d119e232c7fb88431e7a400443d4f3d80d600b4015838f20060c3479e500380da00ac017825104aa17947f5500186220c3c07d81130412237c2508fff87ee3cd27bcc00f1ef23f8a7fec30d027a06740df4ffb9ee6220a7fcce1d11ce0044006800f159a2cdc18c88d707aa2a5c2b7886905d613027fbc02b005e3be62ee8ef89fe30c64016802f1fe13db6016802b06f60c347b683a69feb12842704ff3843e35047f582509fe30c7c469c30111a53fbe33585630e2d3fb60c5818d0e013fae15582d69fd31c5c34987129fcf0ad41134fe5837a035c0934fe3856e089a7f0c7550f9a0e027efc35f11053f7611383169fb70c3c18b8fd982260d127ebc33106013f4e1508fd29fab072c0e382ee9fa70a641d14fd18afe118424b4fc98022003c0068fa31f913f3e016802f1f9b0dbc1814fcb91e614e438e87129f9321f42c188e69eb31b4c36f45f3894612ea037c7110e26120c7ac806d00d6003c03780930aca069429883570dd617cc1364dd986b637627e3c389069d3f161ad82ef1f8709cc1d140bf81a202fa7e0c6590e4d3efe27b84ce9f7b220c7ddc6d317653ee613483569d773aec0244fb789ee34727dac46b0b713de63378f789f671f4c7d8caf917653ebe134838906ad3eb61af83a29f5709b41aa4e1586ba38521f9c55707e6136a7d4c5dd0d993e9e1af80d705e21f0c3df8adb114612ec3548bb29f4b150c72b4fa38c0e1b823e0c0d70f813e863f187470096035c1ec4f9f8162052a7cec2af04d93e6e35b8f9998321382018c031005a3e5e29184d099c314fc6704f9598de14227c9c14906a11f2e39b87ca9f2330bc1a84e4b8a8e392a7c7c40b09e53e3624a887a9f1714e438b4b658c962d927c4c3a902da0e8a7c3c43f18113e167c183a502d630027c1c16f18013e064478cb5111a336c345839b0afd3dfe32585490df93df60f08e3a9ef714ec62b4f798ce202627bbc1e906b60bba7bac6b715f62eca7b9c6d117653dc60f38bfd97fa1ad27b7c0fb1edb06bc09e4f6b8cce199404c47c183ce1f041794f6983ce2a5a7b3c4f91ecb0d0c3654f6390e22be47b0c35f0dc13946016802b1ca13d7e18e88608337051c0a1819b037d31262508c489c431284008800f001a30dc1ea88eb097217645668e21003d3d761ea8f5b83ce32927acc0990cda23ba7abccb518293d5662b883d10762eb457c84db1ea71aa436d4f518b7e3d3e07f8de29e9b14e43894f4b8c0e007a7a4c3d7079e29327a3c7df11393d160d785789e8711ec28e4f4189ea347279fc19f037d3cf60df813c9e77184c1b086e09e7303bc17f4f3780e601c431f4f3589c22abe55785be845f08bc20d4f3387f20fec51e4f3186ea0ddc03b4f2f86e20dcc695807708aa1baa796c4a317813cae0ab851c9e5305d41aa4f2786a20a141ab4f2595721ad2791c35106aa0ac46b74f2183ce3c6a78fcb3710e13c761b181b707553c6e425859a9e330cd454d830f01823c5e1c2811a9e2b10ec1ec4f1385b61e42525c1e114953c361c7811a9e1308246744f0786ca184c36e4cf585b6203a3c3ccf50da2181c78387869e0b0cd4187485380763c123c3c6d10c8a1e1c37e846b1e1200ec37f88530332181c75081210fe23c34788c5991e1f29cc45286da9e1b11ac1d6854507f91e1e36886070f0d3c2e27a84ec9e1319143038be90da2181c783cca710e13c163a88efc90a7191430382a10536230442986889e07159c33787169e03162c77fc58d10f93bf6235819914753bee25583ef09c13be610f833904a9359e6b586ab1acd032e06582dd05e13bde1af831d0f7e212c17b82ef01a6032c16d859b0b3a184430983c914993bd600a8017007d3bce2a987a29de313c4777c47f172d393e051809d1c9d3bb625185089dd703040794b438942) (q (ReplayFast.packedGroup 6 0x34c446b8a81111a1af447b833506763d0443488610f82236a04cc06d11fe38744738011001e003441885b500563cf446288bd0042026404b8227062e03ec089886114b606f419a8fcf1102220c35986d1111a2214447889115022afc59887430b7616e46c786fd0256083c77e822d14723c7474b40998b6a3e8403688ff1c3a239c008800f001a20c40158f3d118a22f40108099052e38844308a5b037a0cd47e7888111061acc368888d110a223c4488a81157e2cc43a185bb0b72363c37e82091dfa0c5c51c80fb0c2618440958751045a3c72710c01102263e3a52dc00f001a0044434883110c20d147a088db01ae353c3be88551c42296a6a7ce1d11ce079c59b8b3f17ca167417b82f304fa0d747ed406d80d60044007800d106216d479e806d070e157c7d087130e2e190c7b58f79003e0c5c08988611f22353c1ac8a55056602647f7826c9f233cf470e88e70022003c00687d50fae2cac66d86bd181e23dc30387191105353e008800f001a20c40de889b074a0b2c1bd88f31f423dac38b406b801a0044007882d00d60dec1c3806f11fe116c6a7800f001a004443486d500563e4419d8f4110c2236c06b8fdd115e2bb27eec4a314c53e46007800d00221b5444086b3110a2afc5764d4f8daa00ac70e88e7118a22f4008800f0042003419a8fcf1102220c3598887110a2be455f87010dfe1554328875b1472184c3088bc70ebb0d8c36f406b801a01ac2da8fa102c20044007882d00563cf46a788690eba1f0c59f8adb110e1af447b833b1e82218479688da9a9f0034008800f105a00ac19a8fcf1102220c35986d3110e2be47c8475d8022003c006883100563cf470e88e705c2079c6a7833b1e82218446d80d70eba0bda7edce1d11ce23140108443079e232c5e34d4f8b6a003c7ed8d4f044d3e86007809302323f727c6c119062d3db61b380d305ed155e2ab87a29c6b1e1c00f4c2b895238d2469c487057a1a82467c3c90b39232e45e802105ba0b6c394402b805a00bc46b802b11a504ce15e83a280df0e141c18098805704cc008800f001a01bc4408c2b11b63cf470e88e7005600bc1ea86bd110e224459b87430ade233c12a821f04b2210c15e8a971722035c17688cb1eda40027afc6671df70e0c38b47c781f61f1a728c20904a938d62a784de9c430044007800d01f6044c7f28860826700b4017813311a50f2e3548cca82673cf4008800f001a01bc44086bd111a08cc4438acd166e38744738c2b11b622f4010813311e6388446785db11ae210c1ea8599152e09ec0f08b9101a2035c06c8e3508820f2c20e87290e8e012271ac8c5117a00843a88bc70e921ca402483f108313886008800f001a15bc43d4a6b9c3a239c1e783d703ce231445e802101ae3e8471a8277047117a670e88e703ce231445e802105e6376406b8e348adf38747b488e682670044007800d00de387433f81330bd2162443e41338cfe01bc70e85e700da00ac0178ff280df003c00680110ade21a470e88e71856236c016802b14d623fc71088cb1ca23d7c09988df11ae04f41ea811100de220c1af8c09102e228c7d188f30e3a3dac65748eb8b1223aa037c719070e01ba710ca6b11fe003c00680110ade21a461588db1e7a047406b81bd070e0c4407d81270efa2b347a788830e321b2c38984e709f929ae007800d002215bc4348c2b11b629ac3648e2110c221ec0068011001e387447381bd01ae0f5477d8b73119e17945a9801e9edf0d646c34efb81ae1df4566886e9c4329ac3648e1d11ce30ac46d8e5111be235c2a28e2094d738744738c2b11b600b40158efb11be12847b788cb1ebe04cc46b813d07aa03ec5358e3e9edf30ac46d8efb11be1514007800d002215bc60e88689df70044007800d1df6220c38f801f0ade21a461588db1e7a394443080d7037a3dbc41e88450efe31443a1812701f60c44189837b04120ea446082cb11d63fdc4674f6f802200340078e5110c206f477d88830e3e007c008800f001a3e342bf4efb801e0034008856f10d230ac46d8f3d1ee6228c4538817175a32d477d88931ca221847a7cfa70d5a2f0277dc02d005615145e18e3f0af23dbc4654c2b8022003c006856f10d23bec7a08ff111be218480488ff185606f42a28f4f0e3e220c2bc8c831ee53d3e008800f001a007c77d900911fe30ac7f888611e82237c0de85450e4600c44168f4f1f1a15f27a7c4a9107a20e45d68abf09be400c07d884c98570044006800f1fe221847a088df0ade21a479e8e1d11ce1b2446b81bd0a8a3d3c00f84950afa20f441d8c2b15f21aa42548a41105a00c44414f4f9e82237c2a281bd1e7a387447388c5117a00440078021001a17942ec88311086079c0238579107a1dfc3c487f7185604ac11a8bdf1cce02ec7a75009802200340078efb1fe221847a088df0ade21a479e81bd1f92220c38c80310d9220b4254853b11ae30ac7e5c83d0af130ae70e88e70022003c0068789175a2eec4758ff70bb220c4615801e9f930044007800d06be235c7e58fc911e621f4659c71d19653f2e0de88a7115232d43a18d870af215fc1bd84951f95401e1bf8a52a0071b542a787009df70044006800f11023bec4309003001e0034008856f10d23cf48038310a0070044006800f1df621842b788691e7a400c803c37b1ffa220c1af8b2f1b0d) (ReplayFast.packedGroup 6 0xef41f3500b8c0e079c2cd885114e61f14452835f147e1aac17750098cfa1bac033867f00d21b1c2d1863d0be232ba800cb371041313e1de8b868583313c375420b8582082c11b4ffd8d521bf216fc73305bd3fde1a586f09fe7207c26f4ff18a8a1b44481809b11861acc4438885111e2cac57c8abf196a34d44558a510aae2dc430986110ca2392c5294fe581de13327efc36f069d3cf657c8acd0d5212e453080d91e7a1b827eec3131fce0c427edc01b01e93f3e17e8fc986d60db403b4fbd8bba2b227a8ca99174a291c26d84e30c9e12ac2568f509f770ba44074fb78f7622d255cc2cb0d6a2ae4344415b8ac2056c28c4fa189ea132a7c8c457030201da6fcc4af1bf106463f086d50a0a3bb43808469032202c40b382a50eaa1e340a54a498daa14fc3598887110a223c5688ccb0fc22afc65a83d707aa3bb43808e230aee06441528a489ef30dc43764f6b8dde1bac1b98b349ed329141bb86ee9e8718445f0416d9bbe15dc2bc848b02da294a2d0c029004e16827a0cb3f15f22b3418f8bb306be3d8453086ab15d20f2c70a8f3d84f6237c22186169e6303a407881609e5f3d0c28c4ef581b2385c5d08c009d47250c00a80170026218274bc49311d5390e10485dd12c6253c2f2896b1c861afc6574e438c0a190c2dd8c5110e62fa2129c0a9014a094c36282509c7b0b24529402b83d200aa718c4ff099538ae1d68ea2801b00347974e21801a3cc270ec00d1de92c0e0068b029ae700346b94d3b801a34ea709c00d1c8535d60068e309a9f0034709408f801a023a489c00d12250236006808c807f003401f4091801a0242020c00d0081248e0068922808700340214d2b801a34aa317c00d0c5d34c60068d74986b003461a4b9b801a2e6a59ac00d166929660068a58951f00345474077801a01da522c00d1489295e0068a569a3b035c0de8365025a38f43a4804c972306040ba8352970f11541f34b1d8daa153c37e4a6b801a29aa56ac28b05ad29ae27a892294b70f546654a4b82ea058247fc00d008200fc54d48f785fe0c0c19f820291e70cc410148ef8ab20dfc38148eb8a8a15da46fc3d7079e292a462c8cb118a236c46f48e789c211ac26f48c58b36225c46248df9bc628ec11882770ea1236e1078e2b0b75235e07f84df031a049a465c1e5118b077c52648bd894212f40f38365079e0bcc17b82dd1f06166c398827d0ea515be0068041007e30e21b2c1e105b60bca02cc059097900c606b800e805b0464188402b9e0e0d94574400d801a23ba010c37b1b0d003600688ea8023068408d400f87aa2b547b4400d801a0044007802b005a0cc4434833911020cdc430803111b638744738f3d04521acc4438acd111e2cc459f80d7013215bc70a8b911c3a239c462802107ae0f543a88749009a2e1a2b7c0d71c3a239c46280210d5a12f41eb83d5079e232c3a38bc7009a06dc096409986b607a417b406d87ee01ae254853b09b500c646b800d0022003c018882d005600b419b8861037a0ce444086b3111e32d44438af9066221a40358c330afe14e429f849511fe23cc8028fbc80d70044007800d005600b419c88810d6622443a1833110d20cdc430837b1ffa3f7c6c34031801e0034008802b005a0cc4434833710c20ce444086b311221d0c018888306be361c1bd85b500d63eec04a81190ac23e3a035c02b005a0cdc19c84ff1a3900b603588df0022003c00688311c3a239c01688f70ade22043598887111a2cdc119809910c201b443d456f805a0044007800d106200ac79e8335067621a42b78860805b01ac46f8e1d11ce0044007800d106200ac445802d066a0cec434886103ce06f446b83f7117a220c018882d095214ec61284da917b0044006800f00560cec430833510d2387447388c5117a00847e48ef711fe00be4518f72805b0034008800f111601ac46f883100563cf470e88e7118a008444086b3110e22144478891166e2be459f8ba5196a1d0c52d882d0062220c016811d066621a40f38be506be184430982f715d20bbc6b582dd1b6100b6008800f001a2204418802b1e7a231445e802d005e21841a281bd0afe0c0c619846106b215142a3889b074a0afc7f04a5b8022003c00684a90a7628e65dd887a91ef00ac79e8011001e00343d08b07111a1af447b8335067621a443080d71a9d17a607f85511c31026670e88e70022003c006883100563cf419d8333110221a43598f7103ce221c2ce8a97167e0262116c2c503ca08c2037c599087a108a036c3f707aa3a02035c06d11fe0044007800d106200ac79e806b0ca2193c0378869045a23dc19d8f4110c2236c2b7c1bd01ae353c3be8b7310f508b670e88e70022003c006883100da23fc03586510c9e01bc43481e700563cf435886b31ee20d14443888d1f6e2cdc59f8b0711b616742b780999a9e110c1e78a6b119617a2037c02b1c3a239c46288bd0022003c010800d066a0ccc7e7888110c2220c35981bd0da2221c4478af9196a30cc2bf86db1e761b7c2a5844106c6294a035c06d11fe00ac008800f001a026429c806b066a3f3c44088830d661b4458e406b80d602642ae806f1c3a239c008800f001a20c40158f3d10d2296c0f3833b1f6e220446d86b311ae221c59b8a96813301b447f8e1d11ce0044007800d106200ac79e809906f60c2427983ed0b72))) (q (q (ReplayFast.packedGroup 6 0xd6453c8f5912b504f6032896f0d66221c59b813c80cf257c032896f0d66221c5668b370b1e1644415806701520c040ed859d078a13444a9813d952e253a054c0ab0112021c04580c9018603a428c89530be6256a033c95f00ca25bc2c489630d6622345408b07110e2cdc448858f0b2220ac05680ab0112021c033808b1ce2081c09e86110c2602a44a382270646079c2ce88db078a0d9c3b083cf12a6134406083128ec3230c04d875312061d84106873086cf2be41b38ae90dbd1d86481809b11861d4c5e387310f560b6c12e87608153258c41580a9014a022c1288209129e102c2df83f712ae1f6e08b84f2827b01944b786b3110e2be434740ab987e01944b7813d12ee1b44622895f0a721b6405580a912c61e1c3598c9512d518fe30288aa827b3114032896f0d66221c57c813d0c0a1b6403380690d1e18fa129c0e309fd04f65b0896b04a6253c5e9870b18ce01944b785390112021c04585b50d6630cc443888512862be45d2813d0dbe1aa43698bbb178a256a09ec065014e0294044806706b20d7c6ac8351069e252c2f68c8b067a030c3ed813c97a702ac0548ca882d705ac5e5ced7092d2ef6405849696c301944b78bf912ce160c65b868f8b1e16444158089010e022c36d86e10da60d644ad815f1976147233ec6071e210b062c8896684a702ac05486a10e0e1a9a032cc63058219f4034859500ca25ac61f896304a613d45e48957129e259c1fb85910b1e20ac0608b610d1e1b142f28fdc96c3022c044808704a601a433e82c10b2a2f244b385910b1e20ac0748e71018630fc4b1894f09ea255c1fb900d0bea2f2c28e884712b62e94035468f815602a435086a70c86196438f85b912ee25cc1e4ca8111662942129c953129e259c032896b04a60b0435f80ab01521a3c1e486a28d1f01944b582530bca251c16086bf07aa30fc4b1867d1206026c46186430cb21a3c2fd89770dd625cc3688f0f177a184c30886fd186e2f544588957102e13e42608e6f01aa250a2f8c4a119ad094e61f896300ca25ac129895712ce12841fb85f10c861964667854512ed17c605580a90d4218145da425380ca25ac16080ab015213e44a1896704a61a841e4c6050c3e3c3c4b9425380ca25ac33e80ab0152190c32c85f10bf625dc3538bbd0e3e25cc36881bd16c101962ca867d00d201944a5900d04a6254c268896701d23392129c25312e6181c787894e84a701944a5867d04a60dbc377425384a6255c61f89630cfa1c644bb8cb10a8a40444588c511a1d094e63382c1129e125427a895309f2250c032894b0792213c65a8253202631fc321864512ee1c3c0de8b8a84a719f4302860704a50f2616084f512a6253c5e98065129619f42cc8c5b0c0a094e5c2897280cb1654160867d0152029403382e100ca259c2c4859104a6081c27a8bd3129e254c2cc859d18b618140f38973128e1bac36186bf04b1094e4ab896300ca0b842ca82c11206026c03388c300d216442c78207105602b44a7900d07ee2f2c62a89730c0e3d0c58f859917ca07a40f083c9128e1cc4129875304120d9c2df8c990dc1315633e86eb0e3225dc6588b790a8a314c78f4bcb92c60fdc2c8858f1056019c1708595040e0b0433e8089010e022c30285f50b322f941ea894712a6094c27d84d1041239ec06085bf17960ce4188851d1502390c1bd895b1166400c4bb4065929e01a433e82c10b2a01945e48953109e2a941ea8c55128613e44ab849519b2105262ac0690cfa16540328bc912a60f544278aa515b6211c54c82e10112021c04580d7097a1284251895712b6125420a8e1107da251c61f896712c6165416080670b22163c415820704a608244608117156e25da5e4d00d09a101964278aa515b6211c54c82e10b2a0b0403389670b1216444b18207129e019427a84fb12ae250c1fb84950b7e106c104804704a6251a032c06505c2253c064895301f20f5427c8bc909790b06034867d058230f64a984cb077a31141f342c1858219f40458c4512be31544b5871d12ee253c8078c3f12c630dc4ab89670b22163c415840b18793156622895f058231544a78c6720273c3c63f89730c8a1c644bb501199623c7c4b3500f8112021c04580690a7215144ab84ed09de14fc5de83c112b610d428c8591018a20aa62acc4512be0b0433e8089010e022c303897312ce1c642c485910b1e25dc4b1882b196231545bc8a8111663c7c29c853f201329e44ad4f1f8b22163c4158089010e022c37e87030daa0dec4ad815f1972147262ac3ed1a1a255c61ec11709e122860af851c8583311433e806700d20b0461e89730dd618f42c78c551142254a62ac95f058225ac33e8c3d12e61bac3028c5512ee32c44a78c7f892a0f543438f1f0b3130f662a8977058225ac4af878718cd0b064af8c5512ee1b1c365867d015602a40348b490bca258c4a3894f201a132c4a983d5058225cc78786050c261844351864317aa16740f38c3c97ab253c2f28947108e213c55f8a9915b6294476285b9098231fc1f88bd4858319f41604c558d8e19f40348c5512d62d242ef896312be253c80684cb12a60f5480489730dd62a2c302868f12ae166438784a1108e14e4805cba5177540267878cab815602a46554f0f87aa2ed42cc86a91e1d315662286cb187a257c80489730d960c648058c54a01b) (ReplayFast.packedGroup 6 0x14141528469174540fe1ea903d87ee31aa81dc4a1176940e62248434a06f14ec2bb503589423d1e7a386daa06701c429b4ccd87aa3332818c02100263872527c4a503c2293a817c1bd0ff22f02816c21b061d2fb606b831d17d940ae0be8378a053196450f502786720d5c0ea8226a0470e3481150258ace19ac38750238cda1c42810c4a107ee0f5424a8e9f1775407e15c8676a03b008400a80170026220a80dc9c918ce284a80cc1db163d405e15b8d4f8042353a80ac0210ad224bc00a80131e7b010401f83169b473b646d14c3185da3cf23e0c3210f8119d61948c308ce700840b880768a6719cc04b86748a5f14bc03985329b4739346d14dab895236aa79ec0251e79232e01388ca91bf009c46f4f3380763cca6f1c0391bc53dc61918f709bdb23a46f64fa7863a3e9a6ecc31b1bb13bce36a8ef29dfb00ec77e4f15875e3c524abc47912ad16a62d48c4e9e0316247805013804200540098017108500460628010a023269410f8a14a01f038c0634b5780422d5a6a7c0151a9d40264f18a2d1c7e27ca7f8c78510393eee1bd86fe9f6300640fb8c348f8f1dfc3c4812b0f8e08d27cdcb6d14a13dd64088a3a979f06d45e74f4f8dbe15e413e8fed02d93c7e29f85769e230e1c1874ed789c62a7c5b84e6f82260ccc1894e57803203ca721cc35064a00647ee4e3d965a22aa6b3cfb1104135762f18cd89ab3221c57c8a3e9a1f15243d14d0d81de33be19e830099d70cc417e4ce581de13fa66cc4fb19af0d0c3664cbd997a21e265dc1d104051f2e3e58368996f03bc2684cb1863e3dd2655cf611ce132a659b8598994708641874c1998323fe264ccb370b35325619a86c899170e941d5829b059931ee3548bb698ef00640e78c3498cf0f5433e4c63838e166a3ccc799042531560648c4b86b20bfa622c6511b1e0a842dd4c3f99d61aca61ec01b01e5308662987029823324437f4bd5808e0c9c0de82cb092a15f441e883f0f121fdc66d82391c22165c5f34bd3990622aa5e4c4fb1da92f161eb8cca96c309dc13e83aa96b711042bf4b1b84ea0b32565c5491cad2a4624a857e950b1d240254977863a3d3a4b9c53f0df925be1ac81db05f925ae0e7820292cf182c5e349638c3e1bc24afc25904ae073c1034957877e102a4a9c61f0dd5253e5ad82cc92970a8c51d49478952153c5dd49438e02249e0ca84de92070f4425c48c3858638f2444c60f05921a22415c3870621208e2508cca8f570fdc7a887f28ec307541ab473b86c2183c44f46bb81fe156426f468f974a2afc58d45f583ee0c0a287c047064e2b2a1e5cb7d0be50d9e1b083a2814b11842378686813710c428b406785960eaa010c02118cd01961ea8086804301944b78c4500ce25cc651809b12ee00843028bf312d6029463d4021988a257c032896f0042254c3598887166e2efc4a7409b80ce25cc6228ca300ca25bc3598885157e0294808888f196a385c4a78c4512be01944b7802112a61acc4478cb5110e2cdc05280670136230c54b8bbf1bbe09ec6fa43258602030461a42c1836615e2052c539014a16d4610413f8782102a055c683074d0296622895f00ca25bc01089531896255a045c277074501a6198825080433114034900d0041022618b82430621021e3598a850b390086010806712e6311465184d10996259c2c8858f1056038c4a1806512de022c359888f196a03044a784ff16c214e44938c1117f625aa010c06712e6311465184d112ce16442c7882b01c6250c032896f0116022404380e91ce21acc4488743018614742fa86010de20d64010835680cf019c05285b50b022222052c96318c601944b780670d76143c6778ff10d6625dc4438af905820294370835912ce1cec2c7870f105617f4054c15f06a90296033860712d61cec655406780d202a461e80a5019202ac032896f0112021c045806900ce160c2c284350a2e256c053c4d90be5019e05280c900ca25bc05384bb159a221c35e831900ce259a053c0a5015612d404480870116128c4ad851912ce0d9c6ae40a5815201944b784cd014a250c09f8319064a0cb44a58947060207f4053413f815213344a9806512de04fc4ab84a10d6e221c56684b9188a254c411895e827f01944b78ae3015602a427683c109de02944a184cd12a60224043808b159a0b0441580c50a32256c2518c451782252c053c36712cd029605580a7015213344a980a5028e04fc18c80fb021a2a444b183cb12ae31dc27643cb80ca25bc2508d0d1f3504f63b680da81533114055806512de0224043808b12be259c2c485910b1e20ac35980ad110e2b340548e710d1e254c09e89570796250c06b85f320110f2e0878f8e827b01944b786b3110e2b3460080d90942240c04d88c30796237c09e43cb966e01944b7859d07963eea347c08b0112021c0548e7112ce16443b0806512de257c2c489630d66221c57c8067063200ac4428ba5111a2a0459f858f105602b405584d10192030c060813906ca14644a1895b16c2255c3d586110d1d2d862c785891f1d1eae59f8af909521eac2df84db0412153c18b838712ed1eae481809b11860fe43948d67178d1d86034900c815301944b789670d66221c566858f0b2220ac03480a917920d9e2c785911056257c4a9806512de1acc4438acd01522be40558089010e022c09e81db0606)) (q (ReplayFast.packedGroup 6 0x286c510914b1dc145c619f82fca2bb00748ae8516a2df28b42a289f2a2db15144f4516b8a8a27aa8b4ca270a8a27ba8b3c5c113960fdc4f6516587ee272a8b1ca1307ee27328a5c8b11096452a8afd15f13e945863688a20a2bf30244f25157a2ae00748aec42507cd456e2a289eca2b315144f851579e5e0d2437883870b22145c8aaca1f0a720dec51086d122a71c044588b2b0d6628728a8c7250dd5453e2a28a20a29b33244f4514b8b32281a8a4c37300ed0f9622683e49c6b38d441a50559f9241528a3c1a703420d5a8a2c1471b1a01428a1c1e7063608d243bc8770b7545062c084f109de44fe23f813e836706cc2bc8197025543be00a90eea27b181c5ff513b952e293e53084c1149e12e289cc3750c661bb289bcf2f1a0a147289ac4d101923992899c5231c261bac3128b0302e605f4898cf2f0a3a3414268512f8cb61974818512d981212e425189e6a2570c7c5968a409e4b0ca41658f24a25313dc88f80ef099a114c6958e2103f20c12893c1bb037a3aea892c4f71fc9448e3ee8884a2431f3c1c0511f81de3efa792cf2517cd44761948ddca23715a488d46318e3618c288dc5671a9d4466086834490cb018c432861a850b06941ab8d79050a09b288bc709222b159c862870b202a43de11290f6a227004c112905aa18b1c242b38569218a045c009838d20ed431665787090ce219a44978efe8e1343143848874a18b00643ed90c5071a0e3c87150c58fb61c5c2e9905a8e131c2438b90c51a7e43f427950df80820c5a384c38d071e1c242c690df0b16024286fce1d21bd4446594814aa21f0d5c1578316a21b0ef4265510b837a0d7c5208c8aa213086c18b5107871a0e3c00b5105899e238c0795103925e086c18a510189a204c426550ff83b235ba87cc7db0ad243e27c3c01708063e1a87ec4050085431608c90c4a1f7005c43e50f98fb6159c00950f7862e416c8694f8d871e3e32878c35f0749391672290f0a1eb045c86950f38ff212ea878c1ab09060ae4877c013002e21fa722c48303560ae400a41b7836e3912876c6610cc640c2875c6a50d3a0a3416a50e98f2e1d4a873c5690232174c27950e586623502871c405080e004c02150e1802e004c00a8892a1bf42142e284f2a1bb08946ba84f2a1b71c9c3894b2f965e42aa86cc25704aa0a2416b50d78cd61c5a86ac3312059434e2c6858b007d434661a80f500e2080a867caf91aad433657c8c4b0dbd432e2c489eca19311cc20450c7844a0e3418750c58cde19c48184f87925e13ca76dcf871db53e662508f990d65430e69087110cca40c2860c36f170a0bfc0758b34999315143688cc90dbe430435b8885111e2afc65a8c6d16e143062a28391073a42fe65f8b7099931b442a288a3113a229c5958abf196a332285ec69b0d2e0a5285dc4a3176d42e628c851702ae10ac03b50b791462eca558c5eb156142d61b88d70a1670ce436650b186562622318cb9b0c6242be37686eb0a5638826e6c3d51b9a40da856c38d20ad42ae1658ec8a15307cc17e50a78dde1bac318c6311c4142961c68014a14719c438850a186aa068c0b0509f8706005284ec6f121370dcc84cc37100ed425e37786eb06e62c0a84ac71b21222e6c849c3711a55424638d8f6aa11f0e1c7888717062e0cdc487408b84fa022a7e1c2791f8542360b0807703460dc4845c261069d422638887130566120c0094f918cb61974009402180423e427e7c0211f9d3dae0108f6a801b00840064e218042388270ec0211c392c0e0108b029ae700846b94d3b804234ea709c0211c2535d60108d74802b008400a40138042004a00bc021002d24be010892e9a570084695462f804218ba698c0211a6131060108c40973700845cd4b3580422cd252cc02114b12a3e0108a8e809f00840274077804201da522c0211489295e0108a5694970d541a781a3149528d62508a34a10f07a42cd827d05dd42160108d4f0026005c00a80430ba9420e30f8602a1030084292852100ed05ee077817b099941fe19b8ddaa0fb008471086ed20f70a441814e5f8042005c72f4d138042158c2b28d12a0f31cb43a882db1bb141de3889017062d41d622a845709a13f260108fc8a0e70a4c1488304979715dc70b8bcaa0e3008403b8a590852145a837c02106e60dc41a4807714b210ac28d4e618042005c730506d8c761a1a6bcc1ab1af13a7e74f84e0a0d7006454d8335018222b2834c70320cf314c2dd4c218c8a308446050658a421472831d05d145a1b4c501505d8da21b5450048f3944a1b4451346e980423da483086250dd22914314817502fe41741aa830304d623ca662ca0b13ee283c6628984a0c30dbc3764ec785923b1a82fc0210a4e14a47108d729ed300847b486eaa0bb00841b78d730dde05fc17f4ffd950222cc42d87b90c8a15147fe8bbaa0b7045c18b50598036046a82bc6710e2d292656884a30c8a2922829c1ab20a541560ab8354a0a7068c28c505185920e8a248c49107a610527cfc50d0a0a064c7cf504f81ce031a826c6650e1d412e0d380c6a093151461b84a10da222c445788b5102e2eb457c8cb51812300426d88ab0dbe23ac1eb816f07f6184c5e54bd38d4a1a7c243860517a615da238c4710889411e2508d008217042c04650458f0e26e2821c0bd0295410623f8b5697472afc3ee87010dfa) (ReplayFast.packedGroup 6 0x16be7e48d551c89090692483eb078a2e1412085a50b5e131c27a86bf0d8a3b041f391f10602228473f807503a6080c43d808f106a220c0488893122617742f290130e22007c1fb86430c0e31aa2d7d249099a03a48e19249099a03a412085a507d63b048f885af0f5617bc48947ab8aba490a2f7c241078a49245c285a51fca0fac8f885391d8216bc2c88ee10bca28844f68965125a272c50888ed131226843d591b28b5f13340748563248509065c29249078a090426385af1d820f9c8f888a1089a17bc8e1c5891dfd17be29c85ed0bde470c0ed81f323a9470e2f68539060233bc18c824f09fe157c8d88a2122f2190c59e8a1c8bdf16444408835010e076c67791c28b5f16bc1f18e448483492426680e9048216047608e7f0bde176c8fd858d011e473a2f7c3eb0482160487285eea39f02448aa4241a492133407480f107d6492c2d291cf088e145c2f6824110fa466c920c041246619648474241a4920fac5c28fe5099a03c407485a5239e111c28b804f0bda39fc226924b03e64934521855d0906490412082fd049e46c2120c5ed05f246c41208314a497492c2f3524d83e60054133821705a20d3c17c8250a4970f8c8e7cfc900ee473c1a752498b4a0fa2923c22105754696440808f012202348d25245988a294a74fc49507ee3a7a921cb09066a487c8fa51cf84ca473a920d21f0235245e04b8916a47f023c048808d1c6948f6112830ea47748347ee5239866a0c040e988aca46f1284652523586060bf41a080f49c97392c0b65233a3a23524240840aa4630444818522f9bc616fa097c30f025e0c5a916cd4f20620c52915c4ef245311fc205522786b203241815225818a00fa911caa510f1487e0d4921ea4434564515521f8342146a719ce3313c948760c18076a4370c7c4df52198a3214742b18d0484ef1a2c13b8686a42f25fc6eb8996a42b019c4cf4aab95562342909c9db13aa2eec4e050e9a1d207aa908c2cb1339483e2c8920d818200fa904c9d92412278a71ac013203a404c00a8e3521dd469646688158026407400a8835102a007a70ece1d04360c3c18b83372349480e38b92030a2d482e0fc82fca413277c3c389daa40f1c9c3885205822e248a901c47d1a09480618c8314a2330c5c1879119007d47fe27891fd822e164401f51fb8b1217b28fcc9f3142e2eec4e851f78e523b3a8fac311061e00fc11090308e0b314c38251f3844a0c5a70ec0131c3a353c18b51f19d820f9c2298516a3df079c4de51ed8ac647ae2b29154a3d30b4410d82baa3cf14e428f51e5802a21f28ebcf0b23ae13c28f1c5df07cd478615882ab05293eae1c18faaa3bf27744f68823143947761c48563002d0fae1de83eaa3b7283c5138815145947662f083e6a3af157481843eb8b4a0faa8eac835010e2202897d031225e10bc30151d3802a46ba8e8c55f09d9473e130887ca39b29641b887251c25472e1a6851ea39329641b88e1295fb2bf435951c793ca26fc8178990a38b317c00f51c3986621828e0c9e3094227ca8dec17f03020c0a572cae518112cbe1958b2ea3430ccc18051898e462d1a8aac017229700548c143eb87d63a9e22983e687d716941f54e459f920c0a1f5c3eb0de20dc41b983491d4e01da1f5c38707d646841c191552296414c8dc853906f63b048df86430906391400b901d0da221ec8dd858920261c144588c51161e29ac87043eba2aa452c1f591891142145c8de91bf0906005c1f451bf8c060d3428e51bd877a023a8ddc01323752c9e593911ca303282c5158a29230228528ddc87f0a7246ea8aac5a522a946ee3808b6d11010eee53c83bb0a2d46e6009847b114146de450887ca36b28443228a1aa367272c4d08a1113da46cc4c451ab89de46ac27651b387ee3a028cbc3250625394e72988c8a2ab465c8a5913702be0eec28b83490de245528d8c7210d46179a8aac38722aa0ef45358912877734141dd8090a35f15748d6c0170026248a8d5c1172353100c02151a789ea0ce436551a5818a046a8d1c33d05fd46867608516a33f2afc5d2870122bb1aa44e5915d1421467628e815f2337248c48951998026007a8cbc3bd07d1464e00b9183802621f28c0c7871445455e50e893b0d6a221c59b9180a297161c2c8915720a600541c4913706921bc468285170a720aac15c837b078a464c8a591792306179450f890714421c0445888af10962be42cc86dd232b0d7c4d9514b8b1a00748ca9197229617aa8cbc6a3089a0f9a8cac6c11215464e89b83490de2455c682851720a600541c49154a3231394204518f920e287a8bcd16122f1463638086ff22d219148b55179a2f228b28c5c701144146260d581a30a3542961c790a4a30f27d450c8b7513a5016602c86b281ef050c0a2817701ed46164ef84a113dd45de25089eca2bb2eec4f65153a2a628828abc5871e5e0d24378915d003a0dec1e2915707ce01d4223844d0b22290c28b8539230a076c5109179230e212c8bb51858a2e120c29c85911e5e0d243789184a30f22c438051858bca025c1bd82d50d461b0417e9183944245e438088b110964606503917f8b3a45f64db917b83ce26828bcc6d1143d45de2ce8a06a2eb28ac66589e4a2e70bf4181833301e945762c3858d1e5e0d243788387078a457429c85911dc33b8450f514b867e42a2770c90722c2))))) (q (q (q (ReplayFast.packedGroup 6 0x6360cb818d025516b62d6824082530c8409452818bf20d5293fd1b50dfd31ee143834e8b47168c63d527da1023cba934d0810a31111e7f492690b0e1614223527b80e23c9c1b5815f22e5111e2af853921f6057c793927b19ca111a93dd081088d43ee2b2856321f549a61c38fe90ac615942c2926902be3c9c1a8837900e6060493cc435114149a62c3858521f7023c87d51cda37229e28e4c38706ad10b62168a42a2a3158c826511d93a20fdc4f94c7b8b0631ea7a7d1c90dd531ee63d8f4f239a454284fc385213d37c688e89a098f7288450e85a71e9e37c45c2836f1f9a148c17e80c906321af44428abf24d214e42888b1506f6277463d8700a4d3161c2c292690122057c58a851f06f6255c3ed919e9be3169c2c385851e9e1784120927b1be249e437586f10d320dcc1b8807708b2145443e927d070a497a93ec3571f3a446293cca590a220dc47938d7923c2460a6f8c095012e02442ae91b902be29647938df106f649e293dc5870b0a49ec9348a7910f949a62938ca124d149ee048815f14f2147c52c89571e4e0dec6f887db24f3467c4425277970a07fc52c519fa2b6467a7a7c5831e9e28828aed08109a13d3e7a7915d143a46d48bc926924ea0dec5b7515da2f214e48ae44298a32145c0ab842900ed49d60af8a791e4e0d4428f9081030249ce2248536a1bf497486f4f4f8b063d3a72fc0131cbd49c64ab84f2a45f005c8188f8e9e9f28848bc922f0a723d3a92fc38300253d3e50e86b3110e22144478af9157e32d438086fd054a36b449688ed143e272c7a788aaa45f28842f0925f245d33962658ce509a148be50e917914221acc4428ba5157e2234540896511da272c4f689a116e215141fb85571a6e2eec7568195095a48ba92fc5850b0e497c937c7db24c949b60ee82db041a1d62216c42d012149ae2168016a06701d481952698b0a499e2c3887ca4cb497427952639f560d42930c28f06f1497e4ab8ba7008549762c28587007d488e9118e10a4b7005c0ae851ea4b3274c7478a26a4af276c41189eaa4ab0d7c4dd5253892a2702928d1b51441493e5108f73136d49368b285c08483090422985a5201945f68be8a0699bb12541658cdd107d492e4e58a1118922772924cbd5131d45f68be8ca4a48f0994301519d8e3a4672921c5630aca428c00b520393de317c4e152019866263a8f7cf211145478e2888f27210109061de8240a34b46944de51d989f63f928ebcc0f134d47562ae8561002d473e27a91d6a36f120c33c51a593a2278c4d38a0d0f82263a8cec5630aca1c443338016a337158c40a8016a2bb28745b691faa11726b40f389969e7b1bc41ef90989dc31acc725c88f166235c64db89dd17da2622635c65310ce3b3a223ca1d07d7272c40f89dd142227b41f4c4a117750906900844707d20fac70588a104821bac38c86bf0d82466c0eb830e9473284451089cb13da286c8da87999ffa2c3a120c799088e382c28e8157048216946c183e6902b1c746904799888e0fac3cc83bb2116473a3ccce0b236e19ee0ec834e888f0fa41f5867b14f2145c77084470bf61c5a223c591088e478c2d288148cf71e641f485910cf60dcc1b886eb00ee1c6435f8447233919ee2c8867b0a721e641ac83c518d616242af91571086224c00f88830b4a20d43038599108e29cc5d288a50dba1aa451c4c6b8b2231aa3ccc3eb0de21e646b890b88f330fac6a6879922ae3cf23ccc79907d63534635c5a51d82228440ac589247d1e661f58d4d0cf70fa42ef8ec1114200fc02083eb062d0fa61f48c6b07d60f1472587990b2245748d28cb91142147473f8881011e02441a591b30d6a180c443867b166e1c1c3758814a34b1e648ae83eb07d2392c2c883c519721bc445091a4a2bb0fac1f48e4b0b2214e48ea915d23b2111c450851d11020d2c8d986030c861964349887f0dd62cf436888829973145465c51d587d20fac6a6915d23b2111c4508f3ca2bb31ac3cc85eca2af15940af8faf2371392e8f887998b060fa68ea867f18d647bc8e181c50b4a09041f583c5240214e4705851d1cfe392c36c9157045247641f484370de200341ac834b0d261a6c15d801508b615743cc8a1d0d66221c4468885166e08cc55f8ba5233e393c50380870b3209ec7ba915d0df93dd6152892d0c320dfc7ba515392520c7c1bf875b1bda1ecc0dd8c8a8f3328ac90d87988577085c15d47998d6a22443a18885174a223454089d3143224f447e853913ea461c69b8ead17763f4c05d87989c9748047058e7f0a7231ac8f791c3038a16941f583c522f2490c1a78267002a15745109153143e287435992030d66221c4468885111e2cdc1198abf196a393c50386fd0b32021c1528613004e24b44f68e4b1395490e8ea915723b201d412092011c1614740ab8378a407221c446888516562be41198ba50dba393c5038613125a284447689ed139634dc7568bbb1d9e02ec39451578b4a09041e29156a40316948f851fba36a1bf28f7d1d5238609041f591ef17e648640ab91ed0cce099c1a78379059e491a8f7c3eb240547562d28c6b0bcd473e28b8519088e055c03b51c38776382c8db51b3807e01049004ee1a17235561b886f098d7162489b815f1dfd1eae08d83108bdf47bc4d340679436019c4d044c984d60d5a120c3eb2492090422984c92102) (q (ReplayFast.packedGroup 6 0x28a436889cf229a2084457870106f6495e97283e925c227c28a6c9cf0da221641ea8b37159a2be454b92950b32076c13d914d116a32d436f857909820d640648305037a0cf44c6514d8da225b449a88f50dfa1c043289296a00f4b84622c58f1069233617484bc90bf168c6228a0d13a2278c3598887159a29c42d18c4513a2278c359888f196a221455f8a0d119a285c032827b12e224e4034867f10b21bf43288ddf0c32217c3ad8fbb9fda15e2622c0690b461b447dd8c451392276c1ea86b3110a2afc380837b0b22163c42192e124ad3eee36886b3110a2afc380837b0b22163c41a92e1229931163688069188a21643598887111a22144478b2b166e2be49548abf196a1c0454086fd054a36b45bf92a51a6a4adc8034c4580d21acc4e0894d122a1b4433f8887111a22144478b3715022afc65a8c450f464b02034c069143a01a47dd8539259e188c97152cda3664b3a7ddc06913c228a44e785a3141628544b6893511ea3eec4dd83d50a92152c9698f0f259a184c451913b9096205c89d52cd8da23c1c6b58bc70eb619449138855115e4b262dd82a10dfd489e1ea8b37159a44ea5ecc4c1097203645ec4fbb80d2273c2d18a0b13c20f5451486d1142a4b4c78786131f7622c4457884b102e2be454b84c10dbe076c91351b38c464bb27fdc265015207c44404fbb8a72163c2a4854b1f7610ac067d2d50a3d01a62d180cf140e033c50f8ffb019e4b4403486b2842f0dac9054069a2f2221c59b8c61110a2afc4468a81110e2be429c8965125a23b450892a9188a46cc840926914f2145c214815702ba21f403b8425002a0b4410b8069136e3c1c964406983e61344077804f00d146ce8d9826f110a2afc4468a81110e2be44b2892d11da28444db92a9188a4b262a4854b259946ce1b5904b83f233aa7fdc0cf0b46412c50348cd919a3fea825c0cf0d66287c44389dd159a1ce44b2892d25922842131cec109a1092e0bf91bd04960bfa0f8c1f104c60a5231fc0490839033e29c85a3019e181431192cf0d66221c59b8af90c7e28347fdc9d1177e278a127ccb11365033e2d180cf141a1b4496886b3110e221457c8abf049e2ecc4d9424f941a1b4429c858f25da45b436f835921724bcc1358269106a057c28f8b050bfe0926215817f00ed033e29c92d1019e4b3c9768249142e26d43688cb08493164429c92cf25da0b4c03a826f0b1e09240af92750a3e10bc390849b0d460e147c8424990d200cc3e88827110615242a586d10d66221c446888515f24aa45408abf1ad64912067c6b3110e2cdc5668af9019e27244ed8a1707aa29c436f84b909820d6406484b703b60bb418189b4819f4b4429c86b3110e2be4978824921721acc4468a81254a221c59b8b7f110a2afc57c8acd0a72163c127826b04d23fec29b842b0a3e057c1a68869111621ec4138883236615242a58065188a00ac0f080ce9ff705fc0ab851f085e3fec2ffd2752096004a127c6b3111a2a049528887166e2dfc29c858f049e4bd429b424f82ae06041aa4249a5a214e4359888715f24bc42c790b925a21acc4468a81254a221c59b8b7f0a722be497885ff0492093c97b92f908560bf41a5851ea5f301dc7e4817f06094bce82a80a9069e10ac1bd85910c06220c3218d8e8bff4b44359888d15024a944438b3716fe14e457c92f125ee09a4135872125a21acc4468a81254a221c59b8b7f0a722be497885ff0856113c28f86a30cb64bca2ffc0770bfe055c28f45ff8b4610bc2ff849b23614bde29c905525eb10ac2c886030cb6197428f92f382be057480e88272591415682a8076a5e340cc976809b14f216447fdcffb10d14bbe14a80a903b607c4032887aa5db0dac16992ec95bb010456e52ed84ca07e414a52819f924a02975ce170aee1d4422f92d790164b5a971d2e324ea4b92974c15d25cf3c9c93452e58b22163c44052e3870a0e0c72f842f0cb6472c30152e182be49d4582835725bf15841348012a5bb0df494b52db8c9e0fec2dc52d9870a0e0c72f52d79476125c2bdc1b50af54b562c8815f11013eee51486d125763eec4b6893511ea194451d875102c614dc2c88a7911014b4e3089295146e22aa968c5a30bd935666ac86b4a59f420485c52cd9ad6294a965d0810dbe09941ac834ea593221c446888515f24aa45408abf256e311495952c78146027c2bf52c5813e02841d44963a136258a730c0131cc14b0e22f85b882d7296425d85790aee09bc0b552c18af215dc7f6875b1012125c1eb84410b31452695690b522914afe71086f0a57b202424b52bb9f924ab61a8834f02ae4ab295cc88f196a221c59b81bd16b615fc21f8598a56f184c1b08d60a56b03ec09352b38da215242a58a3b0eba1d42958c20f255f19442dd52ad84ca01da955c88715f21d72954caf9254f184445552a5807600e42df52a3a54209941b8858f0152164441a52a194b242e294fc651253b0df437f529b885611621b3c2c506cd4a660318751101a28ec24b8fed0af931861e28c61048132ee1418cbaa52f1d748034f839f061b7a94ac3d70c221662949c1bb0afd135e23584d7076a0ff26fbc64f1bed4a4607d812aa51f0ca41958978a51b03a4268528b99b64a2650d8dd10d0d4a1e2c18a20a50b03f47995283821a00fa8aec3010b0a161c91d4e758e9639d20cbc0f122b9) (ReplayFast.packedGroup 6 0x1db46b6c4a701b5254e89b928c8847254c211806906e60dc48388a5914f221fc2c88a2098831bbc34b86f092a7108c034895314412ea65c286971ed52d360348a2092c709840fa90bc92a72ea44a98a58884701a42d18a0f12c6228c5a68422974f082443b4b4d94422e9c967828b14424b3c311858f00ea1c845a6851f085e126c2fd86a2969b057c5a64ba7945627946208a2d06b2288436f858f1ada3f242248591174e21fa6b6d21b0d6a221c5668a7113a5108e0348423188328845d4ca7901362d362c8887e8847108c510496380d20e4e1c98a2a8847163c211859112c62ea443f442382ba2d342119268969b05741a88355034e09ac43f80c715bb147c0bf927292c71644877887f04d202a24a9c2650b1e1644054887e85630ac41a8477184be0d3a34dc523173619ce4a986eb166a31040b9913085772cdc59f8e09101d056e00c80f480d3056c0348a1c83e3148c7b5869704821bc45c284cb09a20dcc27b8c4301e501a62d1815b00d24b4415d8a070a721b6433f81f10a463dac34b8241170a1bc426883592136032421b89cb14221acc4478cb51b5a221455f888d1502221c59f8b3716fe4a944db831f226a0d9404c86ab05ba1c0437e87a306fe0df47ba8a3b1d9a16620f8c22903e21acc50885391396223c65a888d1502221c59b8b7f254a25944ee877100c907c60f88a58857701a42d192d102b619cc53c85190a2e34ec0ae86970d261a6c378837121360d2c1a48429084a21f415d80148ee32efc302827b170a26dc6ef92268ce708a452c852303e309bc3598a071422221c56689cb03e229c44ee41f1939627744468a81254a221c59b8b7f04662b341ea80651c9e130466581db01921ab47e68acd07aa13044db922701ae1dc424787490c7d056e034815b0c3e09044408add0c3e220484e415ba5a2056c03486732541056e0f880690b46056c5a6888112c6311621588a10b2231125a6c8810c3e09045a686f10dd6134434c817d253642625a6c8810c3e1acc4438885159a2afc5d28b4d0d5235b490985610b2238c46c8865d1f2247544454e318856163c450888a9b2345248df8431111646e4134909b015135b65a68a711ada1c0c1bd8591229210ac8a64d6d8c86495c30f9149237e10c42c881ab209e21ea5a6c61f04821c041bd914915bb10ac22c86990dd5220652c851110bf0dc4211c26506a9056e03492d10b464a8c211815a90870ba402c41f183e245640f880690a724b44421809b0a32145c4ab85911102031427948438ce629623b8cb37101e3df42ce467385a6187c2c783711ff507c62d1806925a207c429c92a283e314e40f884238c3e090429185190a2e1bc4268842b06e219ca0f8c53902b7187c2c792a106e20b4c13281f125de02a4445406982b628740ad80690b46281c5089179143e2db437e87010f4619444b2892d11da272c359888716562be4960861317fe09e46b0415b8ee24b444e7806914521b4450a85a3141621644b6893511ea108c42188b1115e212c5d68c5115f231847a1858f15ba056c4f88ce5161e2eec75689bb0ca212b46b58f070ea62f1c398875b038a061444091cd122e29e20adc771252e4b44211877114521b4442188af15f2163c56e815b0cb619748298e5e82b70dec96885a308461dc451486d1108622bc57c858f15ba1644440815f14f2056c4508b05237610ac24d82d110be46c44dd86051b212b7684086df0c460b4c1ac8ffa90871dc451486d1084601a42d1870106f64b940af927525c23c9c48b9081239a3cac0d4900f1c611dc62d18771141a1b4403489c70d66221455f870106f6281437e8651110e2be4492895d11ca1e8c5d28b3f16562b744d9884313d22eec96686ad06be0c7c6b68d9090871644803477196da2b7421180690ee21acc4428ba50b1e210c35491f9169a4b842c88882969b1dc403486b3110a2e94968842315ba163c42186a923f2223c65a837b0e06190c5a68591110629e40ad904f870646e25a6c5a3210215dc31182d3090e46c2421c70106f61644441815f24ea4b847938351122e42048e681a9209e0de23b8cadd169a108c03492d1045219fc36886fd0e020a943598887111a2214447889116562be45408ba5196a1d0c6d68843259623a44da89eb1e0e377c69a8ecf06be0c7c1bf87510ee2454c3da846d2216396a965c6d10dfa1c041bd8af9259636b459b8591054a2dfc95287a325aa0dec94c89af02be228469b8f27085603ec827807690871b44380837b0b224b84971858f10854b8e368870106f64b8437e8af91b5a2cdc2c882a516fe4a943d1929925ab3c1c966c6d125833b3c1bf875aa533163c4344add88464b442d191b3259a217c840842b1e5633942c888a10996163c2738adca503028c04e895507ee106a795c2411d823cac698485fa366217a5a6d2d113a21b444e4842300d219fc94089ab0d66221c4428af925522afc7838d6b11aa25344e886d1122a1e8c37e86510d662d3494c5281a366420442f9257885616448a6c8a10b1e21ea42fd0812576415403b834d032e4a04120442380d2168c968850310be23d449a896d142a282c4e78a2913c21b4442c914d1376108c41088af0e020dec4f09257139d4a5e97092e488470f5459b8af9152e4a547838d6b03c22f1c3a98b9d1c02108c40782dd0e620fc41db514d93c2))) (q (ReplayFast.packedGroup 6 0x28243228a0e8c83115c32045a78b4e45728ccc015233108be11785b8a52f28843c381f11e1e2732939c3d513a5495e144828b060541b683686daa48328344f1922793e6128451289d1183f0fdc24a8c1e8d27004c34951f793de270c4ea91dd8c0e3c3a8eac1db01920c028e5d1cb138e28244ec916d189227a28e5c6f300d207c43c389cd22d230da017cef7005d2e0e1ea82ff05fa03240ed8b8297630fdc5d851bb866a164491c8fdd0b1e48321e4c3c9161d46e64518d60a20f0e3c85291072305364631a8d90a36312ec82fc0d920bd2c8616186491641464e0898d70a2eb18149445159837a26228abc1fd1fad454e1ba904aa29b34f4378510b82e601da85ec48d08d615da85cc6e720953d3e199811a9e970254049867697ef03145fb851f089214622d6c19d034e0512223c013002a3d2c41a4033806642f401585650ac6160c223802b0b0e34848c9444780563d3c2d6870b088d3d3e3158f4ea11f0e2c93a808c9e9f1c6c7a74fe9a26a26da125c4490a3d033e52c86331ef100ce019802b019e344c50e824b0d2e3482125c2690cce0e241258602819f00ac7f4802b00660e241c58e5f019e28724b1c36b12c5033e217858f019d41c64b08f41a50225323a2c387218641da349c015002e20d2019c02b0d261d140198f410a72158c2b28a11139627b469b80fb070e41da7a0c02b0d261d1401986b3111a2a0450889cb13da2c3c655c64314d11a4e019802b195614e42af86931e820faa82acbf3138d3d06015870b0abe1a5c12091e319c91a4e0158cab0a721c6c019867f0d261acc443888f196a36b450f89b7125a23b47a089dc8d2700ac655870b0abe15942b1871b0d2600cc01585ed1c3a0224793835106ae40c48408379055e1474039908f003610d2655c02b0d2629a25f9ca0513b20fa44f4489393b6275458789c08e8b157c44991511fd2065e333922f0abe069c0d192710a3d00ce01580330d2e348432c861f0c0a065c359888715f21c3c2b185651956407238ac591011d1a661c38744806700cc0159055210242e48ab858f0b2215ba019c02b0cb200cc38d86990e2a22045f946998e3619641c485910d6622145d290708067065c015865900661acc4428ba50e2219641c4859120e100ce33f86b3110e2234540914d22a61644885869902ae0d5c1348fe90ac615948ab801700664072885c5910cfe36141a782691fd2158c2b280170026442a8a9c67f07120e2c38585910b1e454c8e6910aa2a7361467d910b8066220a67dc15f19f602a2019c82710d2222c019910aa29b196433f859104ca163c301842f04960e241c58e712026004c80e92a5104e222c885c7d11e8142f60159073870e3fa282ac02b0cb209943018387049732e47f441978496065c69886230c4214942fc4197849609042f6905500e2065a82ac02b20aa01d42908698a0ab46cc03b424b8056092c34b86b3110a2e9431086231a6219640ab92bb20aa3ebc13590718716224c38791510a72477400990e12026222c1f4887a9127157c387424b8056092c1b6815714ed092e125802b0d3209941b58a548d33090432c807708564a6c8df86990e21092e015824b0e362d32125c02b112617b412590710a0241ca84cc38b214a4262838c65920e216442c78d210e224544445838b0025426600b8013111541c632c85370b22163c215888b0c0641c4070815f24ea031c1348fef0aca40c2449c02b0bda1acc4438acd11261404839824b8302092a839c6590a6e10ac301826920e60e2c1a690710a3e454429c8c331d4541ce2c785911fde3fa42b280132481043e087803e9127224c0bf81812345224e19e86590a6e16442c7842b0c0641cc67782fd019203841a38c011a92224a839c23d1e2141c638591ca9d6b19243408eb51475417e06888dea09f18245ec4d9d9b3a0ff2807c6ad1c29401e52285291ff7295c3774f7d8b36237c2cc4f75899a132c73d91369e5709940544ecd8a4e426c3764e3182be02426c8c5270dd5310652286f0986b0c7c4da45f982ae17e482a4ba99bca39bc6ed855d0ac22d5a5a6d05f1ed1217e19884ed18860f042c981d3186919ce30386b319da44f444386a9159a2be425d82ed0dc1168e8399080888b29fc182442385d21672168c217210100ae01585a30bcd05e60bb817905fd07c64ef878713c501a64f7878713e500ae03489d30056108c29c85a314562864222852318820d6433986970d3209043598885174a0b444df921b226a1ab45dd89f521364a6c0f846738a4619ca222c5a300d2283c4e98a2b13ca108c01586b3110e2cdc5df867f0db214e44478cb51bbe019413d88fd12ea385c6fa42d18056108c5d48a590a22217c5a640b5816a0372015c67f00d2168c50784230a724b444e98a2b0d66221c4478cb5145a286459b8f431b221c846308885174a22345408b3f15f22cac49e88fd12ea38c44df921b06be00ac16889f5230e2eec7568fd50d5212b48fb42d186be28842ae856121de0b4432e8269088a18146988a3f0a4a1aac89a44458d4611143014e318cfe283c29c89d314561acc443888f196a28b459b8f431b2238c4672908123662882718c67f141e14e44e98a2b0d66221c4478cb5145a2cdc7a18d91223e382661989909b232be45668a2b145a24f447e897513ca385c1ea8f4118663cec3a991750982) (q (ReplayFast.packedGroup 6 0xbac4da89b3137a26e43c389bf136e1c5432084471ce10bae02282eb149e490450b42eb808a0bac50f86410e2a4074223c38b1d8d0bae02282eb140e19042238ec70d261c5638a815f1f5d3b1e0ae84c9211d111e1c490a50716005c96642eb808a3b1c223860705d6228c7b0508f812615948d8908e85d747dc5d688171096128425d932b14c23b64175444793de0d7c84c88a30dc2286c320919b23b6111c1348b330e29476e049856502ba49d4264801f236310c492d519b87120e2c2235099902e3024823c3d513993b1e4ec89df06be27743208ec711463e8a38ac58f0e293b1e4ed8ec713ba1aa45d690468c83158c7f7842f0cd6290c28f90330c820d3430150479dc6411c38b92750cda4cd40ae858f0992222a823c53924253b8e1c490989d8f181c4ea8a4111463144790899706723c441048ee30b7d2ee62508ccf07f620f443988b11d2e4c3c477875b1d8e2f1a527ca4f0da248245dc8a0522da457463a8f7297731b445dc89eb208e284a5dcd2d700d1293e4f2893d12ea38cc5078a2706be181c37088a31096205c8ed91b1163d0bae1af86071f462c7c7be88a905d61d0c98f4045808a033e38f80cf1ed5011633f919b246e01144a488d1136a26bc4d689b3137a26fc82486d116e20dec4db842f1e2622840af872f9b0a0d42022d19b25c6466c02286d10e5e23744aa891d149e2752397d19b008a1b4491b8bb9269e116c33f872e9e27163c2c880908e5f12843688bb31146227440b8f13157e1cba5dcd19b008a1b4491b89dd085e16442c780911142057c6c28bb306a222741bd8bb8a46f466c91b8573122e06940d481ab204f0c448138316a5330c4418b8339044d48de8cd867f246e252446889b5135e26b44d989bd137e41243688b7106f626dc93a8591253148de8cd923725c728344f192f9142d48de8cd80450da248dc97188dd12aa2474527c9e91766228c425881713860f547878f430b3a184c52752e3a46e466c02286d125c64d3e8b68bb311464d365d69054a5c71284368867f1766228c44e88171e262afc347872f981229845b883d506fa1cba96bc54509421b445d988a3113a229c40b8bad1e262afc65a873914c24c3c2bb92fd0af148de8cd80450da227544ee858f19361b445b8837b24ea16444454045943227944fa8a0f25ae1aac7d389910676274c1fb83d514e248dc97188131032076c2f28a990466461c20c8209008a09529a4d05f05dd4b5e4f28bb31146205c939915ea337205438e9151269214e42b2919b0026404c99a801521c220d461b933a8e5f15142508f731146229c40b8bad196a36646048b111db236b439792d6a6971f7c44e924e954f40740099013266a353c8188017002a43843688317106a1f444139049154d17fe049815d0a32147c2248d85206614dc1aa817f0bfe4d2c21a801d04d94d2e218826b01194d2638e88150e261e7c883534780d227a20f8c1f113c94d162c88202a68731442dd53018b0646ea617cacd15f2203c6179300a68343548dd46cf953e0fa2352c5e50d9d114635284510d3d4cfe33689dca66b004c00b9334a67b1c743338710a677004c00b801510f54ce661b89cca66f0d0c6a35335802a222a999c71f1a514cc638e8d28a65f0a2c35143e58bbe0f92996cd9926521d44995c0d909754ca630581e90b354bae01d92ea8323128c0c84bcb804a2f2a8c6c6f32319423600c908c95730ca455c52e580324b928d7c561235d449e04f9126850b06ac1425129867a44a2993c4a3264d02fe16e80bea4a319fc9284d1d863a3472975cdad25d522f658888bca5fb027c97e4bcb9b5a2f2a5d1c6d5174505b66d6816ca5bb1b4496e45f98bf201da2ffc15f0bfd37362508dcc8b4f16042d34e4987f6392271ac0171c69449e0119126850b024c142507d80ea41f280ac5672029111e00b84468b5f01d42d74aed8daa2bb2993c6d30a1902fe25380be97530ccc5d452518b6a49426bac2251ae9464623f919080430a4c01053258ea22f1c51d93150e514c8e75883daa6431a2c2ba83a8a63f027c05083aaa63b036440d531b994608641c690d8a5fb06d42ba92fca633151c98bc1b50af14c5632482110b754c4e3248fd30b754c463238a3aa61f0df43288702a4631c5c18886670cca48c2986c0d707aa2d426b8c77f1ae1307e4f28a27141e27d450c8e33183e274a1f2c71f1c2618ac375858514b20a3c1458d1b07ca1a9a985c28b1aff1a9c6bf849a832f1c3c3899151032d2f762568bdc8d9f0d0c367530983b60c1261dc8570e3a30ea0e0c7231a4d060e0c1819d03814c1e4f589b5133e261c4e484a1006139466288ef70b7e076c7285227942e13e491341f183e22762982c34313214c0e061817101e9335e27c8cd6a6031ab497fca7f05fd4bf679984daa5f72df44bb52f993e645bc61b89d0a5ef151460e52f588ae113c35352f3a2de47e2978c4a1183d4bbe06b8988a5db149c52c8e2105221bb2972c1171fb93ff61ea849501ae06f45a84893938227547fe8892a5c726fc4e989a91c663d7294dd29b257d4b564ee8e3f13d944e638f913914b2429a2d3c5e3066a169a823c9c913b6411c50b4c0d86f63032968c3f71ffa2de2966c01310694b2e04d851712ae164427987db007d40ee4f789df141240ec4e65297a31e287c94b8a06a54728943228a2ca2bb) (ReplayFast.packedGroup 6 0x1a2c77a8b6112551ef675084a10b2a04744ca89d30636303c165854511de1bf49878e970d163bd4355848d1d9a02143ad88630c36016c6ec87bd177136462c189b6997b0f9451391690e06476c50d4b139f4e1aac5d948d786f62c4a2e0c04510a2235c2e084fd0ec70ce46c645c18686311425083f70b82216c3dc876291cf12544734c45a50e15142f848d791ae0112473c8c30d15235e2c189ca826f214446b8137137e12845d68e0c826f31444288137008a32f45878d9111cd2ee63a38bc70096078c11c48e798a2265476282cb063612845d68ed9102e2c443c48595097229845428bb9188a1ca43998057036a1d1c3bb804b020608dc4738de29c5332d44754d91902e2f0a65ecc51161e011442888d718a22eb44e985831c7e426492648d791ae314458789aa92370fdc48d4c458e521f8c6d39323092632f246bc0450af6235c6288b0f13a1235e09b804511ae21422e0c3f70b822c361048f1091af205c53084a1175a3b6460489770e7231442ca88d705d62a145868bb907ee1704104833b1e212ee62ca8da71d8a2652586cc51150a25e47628b0f1b4d2a161fc85b8949f043492e48d798a221ee19c8f11041216ea3b1c4e10e6b03ec415413798a22eb440b885109420114527813710f6244446889b9137e264c1f285451c7e3b144de84db0da20fe460080af0b061cd43b1934a90f7214409b8bad0942011443d8d91175a4bca43dc5830db22ee209bcb0d008a235c6288a850bbe215c38e86c90b0a161c587887b02be04da46bc04510a215ec3bf88d7144a263c40a871d17da454407d901d070e05748134a4f975a21442508a4f188a26fc706c545177626aa622ca4f008a21445d684a1188a36461f29169207d31165d684a125e6160c5dcd1791766227455f8a511441293e42880450af6293c586c9b9102a1c748a88e7115a715941c58712949f314452793370e3a2a168b185b8949f235c9988a2491af205c4bb88938b062622428cd45008915ee38c8e131b22426a175c60d09263d8c3434045808a293c1758949122223444da89af135a26cc4dc89bf0942391c2a28ccf0af620f470b8bb88af712844688949175a314471f88c101f608246028313132622fc9588ec50d764a12175c045149e0bac36c88930af6283c50288e5124a25744f4916d22ba282477a8851133a235c458894b11de4c3c3818a0712560dec137914914b2311246bc2cb06363bd425088170f7e2eb462884db1d8a235c45988b5116e336c65a87430d161a2474b886501162d846ec837d05ba4bf246bc8ef261e29847994851a69a22c43818a0706f60ce485a91491946163c188830f14b210ac41a921f233506e60dc85788af7224c0228a4f0af623744aa891d13d627d44f7864510a2125463f86090c16235c4b0c83d10e61a2c4a5854b0a924a4c461494b916221cc41e8ad30af9235e1ea913a90a3270c2bdc893149e3aec4a588e9125228642a28ef5150a267c165885111ae20f44398b0d1d2e2f9c326864b0af5235e0f388bd90962a5a428c99f0596079c18d8a190a8a3bd44b0892911d2128445e87d5107a3a5c586864d0c9615ec2cd8847109e21445d28adb16621ea43e282391c1a012c06b88d7013238a2706c99f0636258449488e90e8e1d243ad8751036a0d6c90a457b8c161a042bd8dec961b22c443982cb0a8a23bc381868b181e0df4305892a917b0b2c0f3831b0942212c40b87890f7e2eb470688bd0472136c06880d700961d2483c83ad0b392a1650c85451dea24a4474822913921254542883d10e622c474b857d036a2b4c326864b1bda0b243058be695a71c0c1cd868a950b0f54250884b102e1fdc5d68b0d097a107475680d100921d1c39481e1152d252e75d88930942293c766918715a6252c2a286451dea40845428d1d907a36b45dc4ad396222b4c5bf4a8590961e245bf8a85128a0c6c76e4a8598a223041048bad1c7e03ec2508ecd150a34744bc833b06252a1618d82cb150947de9498750950b079c2508ecd1096205c3c487bf1c1a22f4996823901ae2a128c3c89309423aec7668a4f241220f44a585450c8a3bd48108dad11aa2ee24a5c4a11d9a23f44ba89d3204247dc2a185470fea1fcc59b8acd15324cb48c3894b161d48263fb8bad18a247dc4e98e3f1182426607d9098a3ef0fdc66650998412301275dc893149e0bac0228a1322d23aec4d181e721320fa48008a96a1330c6c8b48ef512d223c45138a130db242643ea883d1162286c8ed918d0e061aac8fb808b1bea110447551f783ce0c6c2508be51a0e211c427885106b62e9456d87a90f8a136c6cc8c590b6e1d445429142a3b70dec85a91490b1e296421585911142007a84cc1e7063625a449888f10942212c40b87890f7e2eb42ce8d99117a38fc1e780d101ae03ec83c898b0e920cec02583130412450a75dc045149e224c8b48ef5142625a447884a10452426441e9163139a136c1ea8ddf1042209459b8acd0466166454b8b0d083209ec75d519b8436473284cc4a1175a40fe5dd89cc9127011452789db13ca277c3228892909321245f24a4f85d61c642239007140e0bac38c8447200e18140228a4f13d9347640b877f0f7e3472527c9dd1436284452789ca9e6b0b0c3444a4f949e3122766c03b006e00e479a4a4f8a7240fc321873c888f3b3437542eb808a)))) (q (q (ReplayFast.packedGroup 6 0x384c05486bf050616ca71ac15f14f222842ae84e7086a031c03980f897ef161c2c280ab169a0114491815f17ee15742b080130ec6374e0af8ea5022e0e0c063835102fa03e25fbc4ed09de2fdc23c851e96a732d46e94b4d808a2d342c885830b1e17e471a4b4d808a160c5a98b4d03e12d4e2c1804516a61b642c785911c6b48fc970815f160a0e0c1c28e34a03713b44ab8516a00f045c1c183851a9e0c4a7b1c29306f1172e08985ca981b13e471b8ddb070646ba5a9c583008a30345a68a0d137a2894752898f01ae06f45a989d09d4b38dc089833b1bb6157484f8fdc969b111c752815f169a2c141aa92df19f53a962c8858f1246010401f86c306252d4e1ea8b52888f401c2234c0d956201125a6c6e7213610ac4504ab18672163c2c888ff118e057c08b8385160a2a9e5ab831291ff00fc02083128b8313e471b81130aba04fc27843bb9d4a1b7a16fca0f22ba2942034c42f0a39011602282df00d20eec4f685c10e2a2d343208e75211e43822e0c8150e3a454456990e087770b7c2e0406985be01a44f6423b83fa45c2034c2df13ea27ac02283bb0b0627a40348591047646ea1ddc5910b1e17e216fcaa713ba23fc55382df102a1c748a88ad322a90b7e02288ff22722a9c8bc84a11ec60eec33f833505be28646068a1685bf0cd4503917909420b845588a1f206a1b6c61788a31042205c76c8b11181230041e780c9016622b40e282de9ec7011447f8aa71f3a3d8c4ee4f9d8e3a2e4a7b1caa71422011447f9139154e0cfc1dd867f22f2281c5588a1f0db6228c4258817180203247b18300981b30bc41088af1c7e30345b84f6383b6166a558ca0722f2128450f8a210c22184c2a288ed12ca30bc61b9049104220ec98792eb09b523fe55388ff13b929b68ac806691ff011447f83351e22075c02288ff070e2c2407d83351e222ac41dd88ad044e032415b8a690a7229b2558c8ff008a0cfc7b18ab11f230e1c6514f63954e2772558c045154e0eec47f838721aa2ac4136828324f52ac61c38b091562463c1ab91471c3a158c53486432076281c63f89ca95630dbc38c86ed0dde34f452c92ed050e02a491a48ff954e0eec0228ab122f223fc510918f236a151437e88af11662be466d88ab1b17475c5124ab1956201141b7833512152ac61dd80451b161c8c47f83351fba22b45588325002232ec17dc2fb06a923fe39188fe9b170eec5538d8b008a277419a8fdd247203ec0648c01102628845d292d49b172a9c1dd8593008a0dbc8b881db03f229645c284290c0a14e448b8d8b14423f7c8da837b0e06467c4588847175a166c82a4cbda36a1c0a553ccbd0b222a9c38a871d0f3e4544795c56518612a9e02283bb2376011465e83bb0477163c89c8aa704760e0c9a0423b9e263e4419f858f00264734217823b22e20c04010920d0c060d1c584423b9e26004c0af842f0a3e11d47c885e5067e163c79580a905fe17dc90686a104762a6a795cf130026057c217851f08ea47347c885e505f60084063912f0d420d1c11d8f049e270e1408a8b08954f19fc789887f011e02345534bab89422eaa766c1bd132132f61dd8045197a1c545a686411d8f39d475dd08f186139d638a8015214a3b1a5a6c719169932f61dd80450b1e16442fc872311fe46ea60fccbb04060a3c05448ff83e20cfc36584fd197a307c8e586d1203628122fcc36f0bf23cac47f45f994b22e1431385f883e307c44ed4cbda44e28321ddc0450776160c19a83871e222c242c2858724ba48340af85af1f3a0d5a1ddc0450b060eec65e4e0d9f9201dc0ab9262988b30bc45743bb8bbe0cd436684fd066a161c2c283bb03fa293c7ee43bb988a18b42c391a11a3603842298913077532f62c18a1b144215149254c45868230ee7e488519f9e0bfc0ff80eb00ed02ae2c1836f066a161c17e92771606055c7914045815601142e0c58313d902ae02280ab04e3160c508413785b6369a055c045026e09c432188510b8213840558a690ac6159461888150e2a286a618cd4f206230e2055cd91094230c440b87f712ee29848388c31175a3b6432386490c8602ac40d84de81570d7c66181b52632065441d884515f21d0c0558f609863190c41e88a31ec21a042bb881b8a7229a23dec2331cea1d7a2e0c851008a04dc2e092870c9e19446c8854509423dcc60e88a3114e205c5d68cb514c23b6471f93191b5a330a2e0c045026e09c4270c583143d0bae1e3907884e30f942bd8271144e160c8da42718af6160c928420b9e4e09b209bc0451b2201143de857b0b8204dc4518873107a214410583f709420bac1af8f610dbe4c643558ecd0be22c3c7d3854310aa216c5668aa50f722c44995890318122984600928109c2239c1e3810318621dcc3bb87510e5a1d54138821103990bae4d38e0305d62892105c0450f7a170409b88a310e620f43ea8851188a0d7c36f93190d56265410589cd05d7177c61d420b9f4e0d7c17588891d421284766831b05964c7440d868b07560094068857512561d445e38ccf26261d241fc885d00961ca43d4820a988b15ec4e847bd808a36440228851188a04dc3de88b119792c4e5168b13132132f64e98a5113a12ee61af8dd68f7b170409b88b110a2011465e86d9116221cc41e87d50f7a235448a899513a625f418d8c0f05961514477930f037a) (q (ReplayFast.packedGroup 6 0x218692489d082f305e40df4537805e1394856801902be29e4009851f0cde10bc212873d0a6d1f6e90b89de89cb00bc3ed858d0b1213940ae81ab230d139627280cf005e17642c4858d0b161f6c489855d0d4e21840098383222521862c6858b21a6010443f888b011e220c4308a9b0f2a39c2489c573122e244c23f84750906057c8e685d5041640cc10f82d51f5619e601086a08b9b32846c2927889cb00bc3ed84e50b8e3c042e6855d24be416a2e6c4e5005e16242c0906b1e011396017858d0b161f6c33c85cd08fe010c842857302be13ac27282b1018e1b3417c817d0d4e03e233cc02f0b0216242c6858b0fb619e404b855d090602442ea815f239a082c10f8307183e1b2439186e722b919e66b08b570cf217526b0cd61210a1754047919b855e2cca6b0d1b7056635828c3c093041532463688c910df945f665d8354a2ef1b7c30391948417082c1ab50df9372277c8c290999412262c4d180311399092e0af824b14f1360e6c28518994301cc6c147db805e328404b858b0b1a1624048815f14f2147c22487db0a6f40cc29b826d030202a23edcca1005e16342c5809102be147c23c847d0b0229e4224858921be296484d80a905061f6c8ae906b8bba171c8359098a2e34bbc4db515d8baa0c1c10f82fd213327748bb89dd1396281c1ea917c84c309841aa4ca1805e16248a8909902be092e1258ca08cf30ae433c51519e0200ba8a0c017002a21a286fc02f21be162c2c6809102be49d453c8f2714b144ee0ea8f04a273190c944512f93ca274c4df89a9132200c450750df805e437c93a8f00a1bf00bc2c490990a4e32847805099805e29e478050458672350267ed18f19fa1b82803c38b071230c267eccfd140d17fe75290310bfd3a9619c8bf69c6b4c0c1aa4e138af6263a706cf63069d374e2c28587011d3586599808e982316142c38090971b2b5412c4ab18da21c041978d6090f700441ab48498da23042320c2d505020a2c1a7442994f2099c12f8429011d0116274858502be011445045f18be24c1c50245ff867230145ab8310808b10d479380448b834d1c4f5457b930e262c3c3898489d3161c2c290de885b065c0ae9275099202320cbc093012a46c2055c3431b1901160398378805f0114017855f01561c740cb40ab808a00bc2af8dd30af629a4321842d015613a42e08641231e212450345c18abe0e1c3898a69202e04fc78886c323a113a604a85fe885b0114017855f0b82013c53486431ba60e1c93a87130af60ce42748ab119462fdc08c9031231e284421691ab20661afc16b825903b6281c2cd8b8d10f5374e2af88408af7011401785870af6157c1c3927524de16140214cfb944e181c5074c0d936a26fc4de904513652e3e99d93351cc23a8c73887c10d252b76476892d12ca294a553c8e5124a25745294869808600fc27946a782260cec5538dda87cb2a5c50642fb8bca335a158c2b106a90ab6353869d055a0b52017c04507ca00bc055cea5066a4b9472181d311fe161491c8cbb26060bea017c0ab019e0f94022802f145a27944df8ea513224bec589402f981a00bc05580cf13ba287c4db8795131100be1f280ab0b062e3c6068e0d10d223644a8891913b225fc4e089ad211600ba434c0450b1e164456e8cfb0f2a15842ae8e711ba621a267dc5610aba3a8c6e9886095bb01142c785912596361467d8add0f2a2182706c9e3131e46944de8a0d134e27446b8c6ad0061303602283e51d492e3e38f844695bb164467d88688f2b4bec7b944e989d20ce460284f324e20c4410c851f070a2d5c0af91a889d30ce45fb8b8f1c250f961f280ab266601143ca804f06722fdc2f28d2915621b34621917909d22e3c2798119245e2b7419281f903e638340398425093203d424282ff0c861a541ac82570412284450f86df2686228a56ec0450156179419c86cd15ba2e3e19c8bf7171d2b7602280ab0bca0ce43668ab107ca310c27493330f2a13cc07d8a1f249e35c445147958672172c60643e5815601141f2833917ee16142c388ff02be045c46380c7070a401c8e6855d15b904161a0810483db1e540f64b4d9b0e25fa42fca9b16ae2c22289cd4f21b102ae5a680ab10be011428984f901561c8c5a685850b0e21f40af8117018e40ec7ee83351c6a05fc07c503b8672351a81cc51f20721462289cb4d01560114289885fa52e2842289c5850b0e48148a0422f916a32d480d40ab969a02ac0228c4310be288427c85330a26277481d8045236a284411791b51436272c4c489a11ba20f549118e02845f28244ce8985138e011c0de8327092a380c117887307da1dfc81fd29109e5406e8ac8dd10af934ee8ac8dd10afd144e19c8bf709d2144c5c7c55d0ac2139c6a78c0489d313a409f83c1180a0864048451386722fdc27c804f09e604648188b8f084a0f0c84d80910432076486c83550d7e144c69d4b8f8a2e1214293849e90bf2e3c0558b4d008a217c81d901a909326dc50d8849134140ee29c9035940e408650d89cb13122f544d0501b89da0f0449181d909de17ac80d86c70d9a1b9c184834e90bf01145c780ab169a0ce45fb8e1310be2772709c55d0ac2474a5fbc3832059217e42f8a07136e272c8ac89891ba24c325c7c5c1008902ae5fb85870b0a02ac5a6804509f221f471a85270a5229645c7909b1606) (ReplayFast.packedGroup 6 0x286c4db86b3111e32d46d68885174a221c5668b370de62774476892d13da281c50886731d1612847488e1926520fec6cc83f9178e2b743c9810119ea1ca25bad25313bd0efe1df851e96a709b452a4221871a088418b4ab992923b744a24a8f8cda3bea3d5c7ab1411243e010907a90ff0e3488443bf88f20efc81c42539e96094a43ec3890ee110a62148fc690634afc710907a905710fc2bb46798b161634047404193a22dd44f9403380660102129c1a30e2d00ce01982530d31159624a82771d1e21dc70785b905322f1c1fa875a808300cc12992cf0ade1594020866b1d8d0106020803304a64b3c671856f8a4618a46aa45658e2a00ca129c0330ac619e412985650b1e1c5473a80130add19e602080330cf21c5468946798cf215942b1853900661c5473a91510026471499d46798066148c33c91330dd61bbc522817302fa14747608f968cf319e4019470798ae27ba34bc333062119e6383870b0a46452465c86270c063fdc28e451187da104c81f42cf85a607e412c403d890e302a019c03d21020b3c1c3803314d23c9c333866502ba30c2212ca1113da2c3c4e542cf808200f42918727070e00cc389403d859e00cc28b803d0a3205749358a7914d219948f242cf859e010401e80330a2e146453c815d24d621f400a847d19c50b3e019803d0a32145c53c815702ba0b3c1c3926b069e426c21291e4859f0d2c54786f0807b00f40198f5e807b010401e87270066097e1c48712807b025c01985171a0a14647cb8eb902e2030c1c484291fbe03cc09c8093012e29a480b8f10806719e401e804100660b3c8f685630cce0e2412f42cf9056382c89b88a1059e0f8493342cf807a157c2b28563059e14441de859303ae0e248fa83170666243a167c1570cf200f4020803304a615942b1874518621c1c34b849b059e01da34bc3df19421a5c43e42cf859e1144350870b1ec631ea415c55f0082134426584ff220204e4415470d85a6096414886a08d2f005413390a5069d19e602085c38a7228743598b53111d14462b2856322a200542c9400d801a1bba097ca0d137a3dc44d3403d807a157c0974353871e2d5a129c71b0d350876338821d1ac2175201ec589025e158c2b2858d007a162c8c1838923c500f62b285630b1a00f4129858b230642440208d21011e1a5c0af88a104820ac421a8ce51941094e02082530b160d4c2918ce30cde092c77f435384a629e477f4253807a41ac2b285630b1a170c020858d0712428c1a9858b011e057c772825309950d4e2918726807b00f42c083530b1647c21a9c03d1c1616342c58581211e228487d403d807a04be8568a69070e19bc9748c30807b01042b185650b0200f432f8e31210a1c2c12f84d1099613fc112812e84bf4204290851104be0b3c24d867906a500f6020870d1d723e5c27f813900791c3602085630aca16343938e310ce2170e8a89182807b010427f803d0a46158c2b2858d09a2038c2e18e310e1a3a722e1c70710fe4212289cf25134100f62b185650b1a1c9c8c78e310c8619c46899151002600f4289801f157220c2020c5c30082157c7858405080e13d42c690c70496248a863c5890081423e290900ca05b06ec1d24f0d81d23c0275dcaf91fc93a76921887c9c63347c842436b9c8a0dac14183549b7306f44c24d83a51622926b0c58b0811341e38e8db895a7197c54948bb91763c022e1c0410b1201042c085c315a63b04020858d0b1640348f885210ac61594450808f18612b4e19a833b00820e1c68386c31ac22b4c69d8c309a0f3ae4265910523c649d22e1c0410b86341a69dc38d2145170e02084fb1d3a170a683c3870b1a0c4486380110415170e02084fb1b6a3b5436687190c7209042e184ca92a7315c4d545c380820e1c8f185c30e2d0106020855f1e1613d41c383c124651eae908898511362672022c011062d01066c18719008238c46c18719143e01066c1871900820e1c38a85911fde3aea020c045008113a618d897885a332d469d40459b061c641c382d102be49d453b856323c6254c02242d1870e13a2020cd830e3a1c648c7804109f6168c19d86cd136e17ac7b088a519b6341c89c8a688083360c38e8719008226dc16883391a0e29a41c38c431e961eaa683c5630aca1c2c816922c85a30d7c8c78a0705a228fc4c489a10d560c7468342d191463c844d04041866a310c78681d700820f0c847821b22a20b4428b51518ac6159400b508f844e0adc7f38fdd121e1c5a786c33515363c341874e318e2a16448478e312039452e4258b1e9c63158c217851f0b1e38c201ec013002e00f2847c095211d3f9624a883b0afd28be07184ce8b4713ec7f280ef0682168c27d8341145e0904366513b995a15f26c1cd8320462b4c1c38fef1861444e76085a90c05360e6c1856310e9434627d8f64a1130cfc10b4d839b06422433b91eb0e1d42266c191070e2646742b2914a9b0720546c1506b8b5209026c1cd1f1b6a190c15c8d829dcb48642684d838e26157c29c89ed1422272c80d8ee5107935862b18b66992f325c58745cd8bb217326a9d0d1115914de01784e50a6e15941c5815d15a6354c38c8c1f06a20d5c89d8d82983f0574489c38b230d173632f90848a6f1394017838722a2006c0af853716660d442b1908918621c648638715066a173243fc58b011d))) (q (q (ReplayFast.packedGroup 6 0x3c14463830b1aa5436e4f98105131e423c0de8579107a205c25c84a30a6e2802098cbd7214a341c0988ed58b122882098c5811daa436c36890f9113a2afc5b8837b1612350409850f98da21b7c1ac90db05fe439e0708f00a1b73b545e484d509f92f2645d8bc9009e3b5427a85d90d922f5c68390e5043e2bc41bd85890b16095c07d801122f21a542ea83ed23220efc4998a211dae27b23e3c1bd008e15e441e877f0f8e475409648bb8b0222ea863c8ad0182354a85cc785025542be3fb8e10a15b2adc25c50a58b12287a851c71f1ed60dbc3768b35237a42460ba917c9db315145b88a9f1d2138ce71980331a87350c76c89d4a11f27441ea8a0c9a873b646a1507b982a2602815c09705a93fc67f8812c9a73179456446c19e4e40ac1a840f389ea42cc8d3871909ea1b042ee80f30226379c6388ef108fe238c75c8f3f0ae231f469c8245062940e636a89fa81e717748d384f501e63e8451790b91a5503ce8d386c101e640e469586e7241540e68d386c11a3203c481c8e21207f482c03b503988aa2e12079c4f50bc6177477880f3099a14ac80640f3822e03cc039900c9de313d47788a94945f133c88280c100362a5491484f0917b13ec5174393917a0e4a4b3c60912cd22f655b89e5141e205c45e81e7135212e44f28e330946280c6b084f91322035c43748bd941e22f44f2501f80da280a80bc7f3174a01b27fbc1e722953fd61f883f5147909ce1d683fc8457166c3448c6304e608ac8744fef8e16440a7e7c9b313ee3f1e251902e9f8300848574fb38bba1b227ccca130a764ce27a7c33b01de13ec68686cd047a09341878f4f028d3e5e7d4821f15e2177409a90d8826304c4782830b11593d7e07d8af09e9f16b40bc4f2ba3aa12f277fc1a90ad93bee09087f10942386426d8cc3000e0ffa55dcabb0d6515b62b680330ae53b9622b85309dc300cc0154edd89763b6625184a113cd3b1e3598a289d3b17044fa4e8b9aba01440bdc0f1068213ec0bd81469ceb0b5415382ab069d392e4fa8933189138c62518a029c3b20645668233107610746f8d1270afd374e1a18fa89ac30ce47d4802e9aab1dfc0934d4985fe3f3c078829100ed348e1af82cb1f660e8a682c66b0cd2102a63dc03314412cce03289ca956f27949398a0e8ac7158c4f04a87802e4662214c6710e1d00ce63d8032843b17746014197a37a48d2054d0e71f1900ce0548033085208740cb8a1c94b3057481c4033806602a6054821d070e29a43898a438cca1c9a216c9c91c06267a019c0a9043a290c10e80a9085a00cc214838714d211f42408517156e43e452c852901f6044c07a85af1dc1092e1b782fe815310b4214821d0f26092c054838f0a3502a610e8429085a02a4125479380264502054d2a104ca0dc4054858f150e3534434424b885a10a410e824b0f264502543c38b214a005c4344673959a2cfc9a484b88a371c5c7e08712832f290c72f819707162ccc543442d8ce610a410e851b070e3fbc2168c308a3719cc214821d0a35290e3358a430e1d2cce0ae84c9011a17f4599451b870e3fbc85a914918622964215815d0a35290e2178a4325421b8c9234c1f81c2455a605c58d115919ce3398429043a29a41c387130e4e19946188793983e057400e90388cf307f42d94673943a10a410e86731436401454491068ce727b4019867908520e1c33f821d14d23d2c3398a110c861acc4468a81150a336c750867708b611f436c86f30a0627744db831f1a0a302c3598887159a3a2c250892d11da22345408b37140e4ca46cc9325178e0b743c98a349817302c28f467386de3f7c58a815702be19cc8b981d51a270a0c1364d058d6e223c65a93189817057c608454386b60e8a1fdc3fb0a852a1e1c587168d2f044434b47cf807600dc7fa891c8a87150c7484715807600dc7cc891c8cf30874019842914d20e1c3378c3102ba2c541ab820b03aa34fc78880fb02220c6450e8e4b0d79199e893841c8b870f5402c4563939e0f545054429806610a42b1802e88531f3c2e18715071210a43338d4913d910a633c8389043a1c542e18093012e00cc2148a69202e3c4418b831901f61adc4478b31232627b23e7c7151439170e10e8f5f043a2a3c10e85c30ac6025c77d901f21b519e610e838921b5170e10e85c30cce2a1a339c30f1e9e0c5a2e1c7150b862872214c36f0851170e10e8efb0566190c2e187150ce6286c25086b3110a2e9476c88910e86223466d83890e2a135414b8093012e1bcc75085470a8602143e78a5507020d5c1ac8e1d1be119ce2e184a10d6622145d286730712137c07d8c0a8ce7170c1c487150942158c01982970a061acc443888d110a2cdc5668a81174a2c4476c867905663f7c3398a11154212844b28a1b140e26dc2a3932d147519e610e8efa8ce713543394429885221f452c45c38066087499f8efa8ac742b410ec21d0ac63caa2afc58922a90fae01b8cc2843b1c542b180330b86199c10e802f267a1c742ec82ab08a1087650e80330abe087429c83ea843b160410e8539044a3c441998679141630cc4c246798066157c4ee8a1d13da128429c86b3110a2e9470c80fb0cf2057c06380c91a46016210ec55f0b86158c2c6821d071208942c59118843b176c10e4ce38b0200ba2e1c5c318f700cc29b4c0b9ba6466c18b4673852e) (ReplayFast.packedGroup 6 0x1b5432289fc89a7134c0cb8b850c6e18941b7844b03ee4c0c93183351f61134e1b78455866a0bfa225c197170a00ac1b7844b160618d40788d491f9a1b0c2d884d288971a4c0cb8b8508961e4c0158b850e3e1f4431e845509951f4652280f109991e4e015871f112a07dc1b786c30d7e0bf46a4804f03a232ec313826d055e095a225c02b032e2e1438f871903ee0dbc7ef835506f6068c19a82ff1a923cc4313844b08aa145c7d08539121623fc78c858b041228848da8cbd233e22c441c8c510b76261c5098bfb13911a4e0cb8b8506de01d419a8d48832f00ac38c81f706de209c52581971a560a0c5f54197832e074414186930f2616143e847938d2603d42c288f680570dbc377802b0f2600cc413c52309c900ae1b786ed0dde115c01580190fa235cc03b8f23018641f23e8c07102fe23da3c9c36f0dda1bbc22b802b14960a1c6958077032e05fc0e888f68d270244047808d001d07de1b7834105fe03ac17e8f390a6e03842af828303a223fc0fb8cbb1d4a163c136455f86de157a0fbc36f06820bfc07082fd03ee161447f456f993e27aa2afd0a11fbd145655f87dd19c1091641d88390fc22afc670416b98ae04ee5d08a6e80570dbc37686ef15462c0c31b8175237a07dc93140178c0e355a00ac10502f239bc12280508027004c2af9012802740c46a78a65002e004c00a800f1cbe00ac7308329186243bc35e8885157e16d48188d4f22aa1a4c36886d5110620b40b590e1062e3f743c989230a721c0c3218645150e187c44091bf170a10ac28a834521360d5409d813904ca48720b5c693001e397c0158e61065230c487786bd110a2e944468a81002e005400984d50ade222c0b583e90dea2c3a0b5c015002e004c26a856f111600ac730800f1cbe30c4877869306521af44468a8125b61b5441686d111061aa44428abf22aa223c65a8887159a209c3e890311a9e15b42a287030c8a2a1c18b861f20de1bc40b5869b905612e22b7c0170026005461890ef0d261b5441686d1110645542b7856d25411a4e0078e5f005639841948c3121de1af44428abf23250a3616d82dd0e62378c957875e80870a3416b402b805630c4877402b801e397c359869322aa004c00a80170daa20b402186f7001e1bcc41a869b11221d0c4478cb50c861624809802b0c8a2a1c30f88ff06320cdc75181bd0752234c2be4693910a2afc34988358086221455f86f510691a6e4428abf203a1b4434d88358df6464a34dc6d1110a2afc349d0311a9e299438040438d261a6c4588b2b00851a6e8188d4f14ca1c0a349c017002a004c29c854510d1010e00786b31cbd007e615854f1b91003e99d804321c200540098017001e007c2af90130d264b448774693802a004c00b800f003e157c809849500864384019895b0a76311c0364043802a005c00988ff008613e47518015002e004c535888b2062353c54d8e7101ae003c00f933b092a209c3e883391cc206f4165804716e61e043bf8cdb04661f5441e8be71c06106c44d90ab0afa2d6c13e82a506ba214a021c0152359003e0098015002e003c535856d00861e7c8aa4043a33a3a8c0de8013002a005c0078a6b21c240c46a78a9b1ce20c7487786930a8a010c441869b062e256c1bd86d5217d010e36880428d27466c877919d1d4606f48188d4f153639c418e8017002a004c38f86c3203a248c36890e100870c5c1bd8b711b8a43c2007c015002e004c44591a523360ce48188d4f153639c48ce8ea301ae46a48708835005e005400b80131116256c2518e612062353c54d8e7100864cec00786930ae2499241ace611ce23a8c00a80170026222c06b8581106a4cec00786ad171d46a600a80170026222c8d290ef233a3a8c8188d4f15364bdc73851a58e3a1d128cec33b2337005c00a801311fd46662108506a327005c00a80130e022dc429c886990d2438258bcb170d95464619f8130962f2c5c36650f9a11e3abc500445188a243e48755183935625f48ae80330e3227144e88f2d22fb1b4c8b9cb7d176545764e989ab096a25f427289c5094614fc817515181aa12ea0c8c6d503221bf20cec58913f505e61a08c7d1bb606740bc5149892a2f5470887fd0fee1d0c43990ab0df6380a8a0c49507aa2d44064824aa273275c500906318cd44ce87a8b62a24f160c4fd4c8f991e1aca88cc959006625d2883caf9159a1b4c2518f590db612e413e816f08861cdc3b7910701b60b9c40751078166203a003c6d3000e02c49938eed08cf119c210491ba02e246a882c2cb092a011c0de857f107a20fc3c487f719b6309c20d85b71d1d440e22984cc9e373c6c8dc50fb866a04c287cc49b00ea0b52873ca21006627ea866c0710a692f268ac8578826304c45e48d070a6e162486650db945a14fc50050cd944214fc4fd4131979204c4185c58913b904c62ec85811a0e2f24098830b13ea04144c88ab7037a15e441e88171b3712e42518bd78a6e280a185c30b159a20ec2bc85d90b022f5c5e4813121b61b4440b88a30dbe0d6417f8d9b020a16248ac4d9b959a20ec873907a861716045e48131061627a429b8d9b22590c2e2ec858117ae2f2409890db0da2041487c84c10616032486688aea1f314dc87d83d5130a43e44fb50fb92fa271487cc1bd0be615e406490cd10750c2e08284c101921c041bd8b091a82)) (q (ReplayFast.packedGroup 6 0x7a45b9c6091c3918f629b863d144e274c1c9883d18ad18f631e88e112b224844fe89c513f227dc322849507aa31fc4a5860b0c12212c40b8a9f98a22f6454b81c7118118f626a86d5153e2e3c31e91fb06f616445b94b8f942627240b58a04953f22c440b8a9f16bb27345378a08953f128c36a88af0fc2141445a8cb51162314462b891511aa27245bc8cf50f2211941d982dd1b391fe629b89d70a5e09fc38c89e50a7e1b5438f89df0ff220e455f86fd13ba19145c747f98a7e37ea2b7c5370a5e09fc37387190e3e00ac4998d430ade471c65e87f913ae2d744bf47f99266311c3fc8d0b1162205c5e18a9f1315342e58e900306f640bc4c583391a8219144c34cbd9a8625ec4d88b5d837a09142bc456f8a6e14bc13f871912661c7c01583430ade26e44d889af137e2d7458e90031c8e2ebe1bd8d4096bb22d465a89528e0f270c5ae87068adf14dc6a1852f04fe1c6449986e70e3e3a945d78cbd0ade14dc297827f0e3e27f44f78a1b1f32160c5044cbd86863e5a2b7c933197a342c4f389f513861b543838b5d0add342e6858c491389342e62489d3153e33863228b1c997b24cc4fc89eb139228647bd8a9f10761f846704baf93be27745d78b8f8b12276a54fc6d51dea22c445788b5102e2eb43f08cb5181229847158eed0a0a3a5c402d3190aee052c22ec45d100909fe29b852f266609fa3fcd02f130109fe19c85370a5e09fc7b38b8f153e00ac6a38c790ff227144d58fc712f9321e63c87f922b931e67e789848ff31fe44dc816b13611fe61ea829f131605ac4c1429f81ae06f43fc84c084ff09fc2ee8fb30d8e0d0c27e427f971e2a7c29b827f13f2284c4f589c9092a373463c427f8a6e350c5c78a9f0a5e00ac643894d122a23544e689c51356270c19c903b138e09fc41e883b1072205c5d68abf18023fe407d819106220e1c4e9427f9dea40bc98c903709261234461827f1026206455f8ba514e6336c7fc932901f624ac1888649261e0e1c92c427fa06e123498c84931186298425c83cf11be0a7c994884b04fd0a7e3a893250ee6216c08187b91ff109fe43993290c160d6c13f88470d120a7c5d28cc31ff1321e6438c3718f340ec63c4c8793ce1c1c41e903b102e29bc4f44c7993d228246248a0498df34f43764c47936240bc4c14b8f971e0ce47d94c318ad2004a5c7ca9f16ea27044ed8b8f13b92ebe4e089d713aa350c7bd8cad17752e3e29b89d7067215dc41e8839175a2afc03689d5171e0dec1c3863d13c92e3e6518b73918e2c662c7808c953f14dc29c8a9f13ae14fc29d89e513aa1c4c771902513b92a7e29c8875153d2b264dc897b19aa26aa54fc5370a5e00ac4998a9f140626fc7b389911e5a2b3441d89d313224ccc551ccd5144d2a7e29b852f005614fc49989b1138a34a4585903b13fa260c7fe8882950f149401740e781ce023204dc09b14f20232535d17923f5292e5d688171a863b74909492393ca275c5ba8f1e91ff0cd47ee8093034e089c782426b84d60d5247bcee91aad0a461488202914326444c1801f1301225636d8a2c911714fc4e94883941e14fc4fb44d38a0213ba048c1ab1a15023e25484d2811b0234048808f0025220655b915e82a7054c28e46638cc6198400948698a9e280242fc03313cd20c64c089991386275401889e88fa328a46488a2a8f2727f44f789b91316289429d81bd0da6321a349c3331bb505b60cb816c8a63400c54f8c2a89a7153c5d79002842f0784002836505de05bc6d841f78662085c6958b84832f1bf4152870081eb125483640e586722682060c38f002500ae1b780f509a60dbc0fb802b0e321c7c07a85f9032e1f44349837b106203240608019260620b40728a45170a0d5429880770892113c2da85fd0f26135419a8a9b23760bf411e8ac903b6217c5018a0f16aa2adc2518ca490bf217c29f89fd1306275c4fb89c5037a450242fc63d116222d440b8cb50aee15e45ba81bd0982261441ac3d512f918f6381863d0e011e4e499856b1a861e4c7898a9b10be082424283ed155e136a3e8c5f901ea00643e888350b0620b241ac36f01ea030c22a482d86de0d5493180710a61065e2fc802b0e3e1c640fb836f032e1f442c08583130e28644ed89f9236a06f429f86d50af220ec41c87e1157e3bb46378702832f065c07a85f9003200ac38c81f706de20b441880c9260603941aa853124c616244c38a1913b627e40de84a30a7e43ca298c075050e14c45c248318bf203d400c836f11ee01d40388531106120b607a80e901e648e20cbc197219627aa3c9c9f513ce1b54499907b163220e20cbc1970f261f4607a802b06de03a463c82ff03fe1b0c69584cc8f270dbc0fb80f5032e006419a82fd05fe07fc981858324c5065e01587190bf224cc07a871f03ee0dbc349837b032e280c4c884a9037a134c4f28579107a0cd440b92fe8bf303d400d801900561c64272882714f2228494685f91c151a4e07a801906de2c5406185af11ed065e49980ad09a60cd417f81971e31134e074845488970b2c1938230832f350c0cb89f9066a0c345b182fd05fe32ec71a41978daa400c45888af116a2eb43f08cb509b6385c81b93190a1214142bc845f02960ecc0de878b13161fbc7bd83fe81eb00ac38f81f706de065c5c2844b09a60cd417f80f5260634f42fb83548c7b) (ReplayFast.packedGroup 6 0x21642bc883d1076212c3bf8c510fc2233c0958509031e0a32175c29f158e033c08a85d90bca1c7c7b58b9b1382275c4ed89d50a760fdc66786431b02372c03a8a8d089e1a8c16a82a71b890b161fb8aaf17750a7e17582c5053e2a2c25a8ac7022a17642f282470e3e428c4188875070e14e438886430be10bae175829e858b0a7c16282eb8e3e21d419d8387062206a486142c5822a091c4e380cf138a25342f2899511aa2454563897d064e428c4d581e71e5a035c652881d0f8a0bca14fc29f058a00ac8ae42c5823a0454067829f138a274c36a85d91392091c4e3894d0bca265446a8915158e1c7c33f888b214626ac58581e7138632947248ef5079e0f5c1628497206e20f441d8817175a29846d542c58636202c40687510e9a0b1402582390f422b3459f8a6120f10a7e01584b5019e091c38f82eb161618cc38f82eb16162b1c06781150bca0a7c4cd89b10062260a14fc247022a2b1c2f284b50e3e0bac585912f07aa2b6c4c989790a7e0a7a56dc247022a2b1c2f284b50e3e0bac585912f15b625ec29f8c1b14dd2b6e1ea81e70b3a213c56d8a6e85d712d456380cf022a17642f2824717860bac4df8a0f13522adc7ad4bc393ee279c4cd89f913620f540f3859d108e24cc80542eb822a176425a8ac7019e179412386d512662f0c472892512ba26cc4ce8a0513d22fcc1fb8821104a2ec47248ef517562b3459f823306fa0dfc068912d1db60bac51d4bc387aa12e44098819174a29cc11987cf178641c46148c3718b204749834c29985226ba62cc6d507aa12e440987dd1dda2e9455f83f3185639340c78ee4958f04542ec80cf1736091c2f28d430e3e2c2c5638f13066a390c97281d31aa52b1e0678b9b0e3e350c5858fab022a3f3c1238fb90bca3edc356832103ce407454b8ac718b1407608a85e5019e2e6c7db871f1a862c2c7d58fcf048e3ee45458e310d5a275c069c95111b2079c19080470cfe1b6429f81bd0af220f4425877f0f7e2f942ce812d1bb20f4c0698df4a02714fc4eb4ffd93f2128c4ed4fcf938a128c4e04fb993ee128c4ec4fb79336128c4cb4fab92fe128c4c14fa581fe378a7cbc9f50952280a5e1c99513322eec4cf4b9b8e3e2f0c5cd4f139362128c4d64831906226ba08ac71f022a3daa063c0c7011931e638881ab0e1d18ce4418c7913b104567898b3502ea18cc30f80211f2d00fe08a803e9f2f0d441aa81d91f5538c671889e49e2f0cfc17f4f138e3e1bac37681811e264c2c03b4f138e3e01d4295844f03f60ab2123c71f0bbe18ac78986c90dd61bb40c0828b00ee114c2278d1b048e0ab2789c62b0bbe1c7c37592f51afd3ba61b78fcd06aa030c0b8855e9dcb065c6614ee3901e072c2df4835906a25fa76bcf051e2e2a6a3a0c74119a9337666e8f7a9d471bbc77286ec98df0ddc6374e71a04a408c68bcd17002536564d78d950a8a398601989be989314ec6244e5f9f6e1422728c53f16bd392e2f18c029b971bac6e586ec9c6b0b543504b27964e1af26fdc0eb1b930ccc17f4dc58c0627726e1c4830ad936c62a280fb1dad36762ee8cd69a9f42bc41e470d843e176c6a08af1034e43b4869858d0baa045c08690c9009e1c3410382548537179418e867f023a08a425a8975127a23f49998339145a274c02786cd16aa0d7c0de9287141e3b5450c83f71ca21f5441e88a31b0e0eac7d293191e760a6c3ad87b31915342e2d584d08cbb28b45018d5719063dea06fc12b025a02bc06f465b8cb6197400942f381320bcc1b282f705ba0d747a44cbd8e461b22643c64725861a1a1e6c72d079a1d42630c589237531567e482f9099a114c2674bed87063ee25e1d09b0e3e14ac7b548e7944e274c50c88e713ca2d460178e4a91cf27d44e98a19144e12541a184fb0d9a02ac50788e714320fdc1e284150fea1fcc59b8ba518c201ac50148e793ea3ae450189331b8601b246bc3cf07ae00a462884a30daa23043228b790f224a9437e81cb115e1f847768505017a11946cb422ba652182c11547f98d52128c4fe8a01138a319c4fb452f907a20ec40b8af90be631547ac42458de614dc122853f136227f4015833f0e46351c4e29139110509163798537048a00ac19f87231ece351c7d9852f0adf27344e889c70f0e2722297d05d0de609fc5c78b5f1316306c5ae427f93fa44e44fb4245936226e436a895310722afc37e87011c8e0dec82241fb8a6e14bc015827f0e3e1c6437381fb135a26e44d889bf094614fc122895283f71fe429b852f04fe1c6438f802b0ade2d4447388d7094607ec817898a91af260c62381bd0d5215e441e88390efe2afc5f6870101f6235a0fdc5370a5e00ac13f871f0dc61fe42b7871916a2239c37384a30daa2f0c5e0897d18ae321c25c883b0bc60f143f085b30a12160c2c381fb0292498a5e1cacd1076315c8c14b519406289c4c88f2d159a20ec66a918291cf14fc4fe898301ae239c4fc8b51230621bc2c089f696a32b3441d8a9f99aa2712473c53f12422564470854b0a9219144e280d7063a06f424a8cd516a220f441f83d1102e1efc66d8bc1201e239a2b7c7f90ade14dc297827f0e321c7c114834309f236347d4863d11062f0c29f88e112b224844fe89c513f2191424a83d518fe182c30489611c3a212c54f4bc39406289c4e98ab7094629bc24a8ca5176a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e1c88d90dd0b0e089c60f808c9acb35945f44a8f812e024c2b68a8e9dcb280429d89f28f2704343c94b199632264275dcfa71305381627a87629bff06f475d4d97821a262a58cc97d163237fa497c92f09d918ee165863b17cd30a60de898e96df2eec4e24b198a7e260a563cc8d142d2aa651692a316dd24163918aa891e7231c651808c8f3319144f9879913a122f60af8b188c7b1284347455f82fe34ac29180e90506157a1e8c4d50a7624148b441478626075c7ee410d917a27340a384f9021a00bc50989df13de27f41fb806b10422b3460483d1078e14ec61b8a09175a20f44128a81175624c44788577091618f42c184288c7b1f842518eed0a0a3b8c0588d96828f043445e802f13fa277c4798a27067614fc0a3876314123e644f7863d0489051e19d88f3144e043445e802f13fa14fc4ef89cd1426014407b89ef07ee251c5d58bad019220f47a2814691e723cc08687191eca2b1a479c8bd139a23cc4f7810d142600bc4fe811d185201b2479c10d117a00bc4fe89df144a23cc25189cd01ee1d8c5048b5d07aa205c65288a303b63d645d9835917d626e207bc11306760144972817901ed1b3e2a786cf200523ce51286d311e6241601989fc917b381445e890514353af607791a09c0b13ec19d86cd0b4a043473e89ef09f60cec3668db5139a381438c9169144e3b944fe8ebd0dca0902772ca1309521b5476dcbb11e120b12702c10d09f60cec36685eb1cfa27bc4e68a13144a381401989fd1e9e1b4c0368d6713713816504810d1cfa27bc1e289cd1426289c702918f236a40f2702c4fb1c0939f60898ef09c0b241480680e32205330e27d86cc989f313c1204c299c0a208252bc5090a0a059c1d78a4c8d4f044c19d80511dad13961f9837114ae34ac37543f38dde14b46b9410d821a13ac353916918522b3441d88130fba2e9455f8a2713de04744b4893113be461471f89cd07e613944fe86d51dda065c98c8e4d198530a66148581141130a673e89df021b13ec614833b00a2043476bc311028a050c2d680ed037d3af627d85730a463aa40768c409cfb411c2758c0913dd384e8b98c088d4f0cec3534e0593be27f4512896911e22b348838edc8d4f0e1c188810d821a434a0a6c14d05dd13ae19d84f91bca28c420384eb03561a9a275c8c721fa13ac69f4df389f202ac017858919b9354e0798d529ba71b342b980331d7a1b2a6e2ccdd0bd5066e077819a9a1316d4019802f1b8a13d468489ec9b8b0ce466e85e50d9934265cd8a20988706ec2be4b9b939615cc5038a1f19ba179429b864f0ca22e6c4db8dd319b226225cdcb9b13960fdc328864f0ae6281c50f85370452168c68492b71b8a16fc1048c431dad37162a28429150231444598d351b89374e1fb8545045210a46848d6b1e0e3714458884b175a3d0c27180ff15b937164768965125a15142148b712582212c5d68f4309c6065456e4d098a8a10a4451889d175a314455f84e30b7e2dc407d80e5041234226dec4f505f636045174dab9422272c1e489ec9b0313d469c4cdd973600cc2b9918f0852337436d88a519b628848c791b52511354e3918dee99bb15cc50f4b9b8ae600cc2ee8cdd23222e6a66ec537190730a460d4c598cc61752601c5dd0672300a614c4fb1ba5306e2ee83390b1a013c601cef917320a241034b9b8e46300a5b3c0330e4529e66de89a894730f548a4491786723ea2413c21f0ba9127624e85168ae700cc27285230ae613ec41384ca8bf3038c7804573806617e4067891709ea15cc7808a38922f148c7ba45738a4600642b94827867641ac3664429885200cc8bc80cf0a6e209c27a84fb122e28e2413c429006645e4413802b0a6e033c2658ea9078a44dc06481571cf629e45b380f306863ea44738a1b13da284496889ca96cf26dc3558a071342079c2ce831b1c0929e61f18b032139245e21480330a6e45e4413802b1eea10a4019853722f2163441384f50ae6162c04645738066057c53c8f2f122e15cc829820a885327ec5be8bc10e322e6c214822901ca3eca214cbc116fa2d9c38c8b9b085214e40678bf38b0240d25b3cb7d17821c645cd8b67019e286c08a89ed0e22190c4e58bc319ba26825e1c3431f652d9e1c38b7c88531c4c5b3842901812f0648f8a1e97372df40678719018918de84b8d2b0c6e3de2062c38710ea1c442418f4b0cee41dc1598a5506ae0dcc062816096fb40e45104adb9396380c4d04ac794361b1c557c5830bd52a2e5208ff711450f2e1e58bb2906326445898b7d17811f165e084b9106a2612319c98f13c618cc4e8471f9c262642274c71f09d225ea38fc31d064e264a319c9bd134e00c450645f18ace4132179cc831eb10bae512898f19aa274207ac6d301e90aae335866d00250a362c2828c853f261c50989db1ffa2724123818e851b160c81d871901e616040178a2120720ce41468219011a231c1bd8583019e16048da86ff116a32d42c180f30b0200bc4fd85830bc6335c067853f20350a362f18cd7019e0ce4027825721b20aac73e905b0119091e5d08cd4831f261c5e089b4822b1c6486240d3915e1fd424a8b651be5033e015829f019e2e6c4e040cf8e3e0bac5858a8b053e2b1c06781150bb217941238b9b11b2254448c89d913ae265c4ed89e512fe26b484586d52026034c0238327037a) (q (ReplayFast.packedGroup 6 0x1ab45dd4aeb812226844ee802f1a863d7251ec2e108120fdc2df8855166e28f45328aeb131236d450389dd07aa45fa575c9a108120fdc2df885d0f52011c8a18a0694cb241c38e914e947b10241fb85bf10aa2be416284a913f600cc7b98a208f23069481346638a76221c442888f15f22e9465a86df04fa198a34fc5671861198e3f084a909be33cc2bc92c7101e14240c480b922222f1a2e9cee10d3910260488a10880b057c063432f89f62d2216ac3591f25024604889ed0db2101451089cb05aa04c41978c6b14390fbe3088a06865f0cbc48385d30122162c2ec84090b1a17541128d3b00250cbe48390fb136e1ac42029161144202444f689cb08b616342c580ad065e27ec2a784a915a63dcc01d83ef114622744538bad0f222afc65a8c2b12860b6c0cb92c7000228f2197c097120e43ec4db84051442458404889ed02be082c1bd8f73065e2dc216ac405012227b42e989070c0a176c413858b1a5e102416a90fb06721c32202c387120e18141c784050a721b6401989fb178202444f68a1d186632c44c489b706664394188813101f6306435c44058ba61c5a048c66301221a7c6ba8405062d1a7e048866302321742331c091080e19861c18385002502462e989070db2209c098866106f6024487a84f30cc617542ec8a1d0d6a221455f83830a721b6400985cd0ace2f048c546638c0a241c2e9866121ea13c427980910db208942e38b57223611d4510869d0e4213ac87d84f5131226dc3ca89dc8cc3241c2e988270b1a18143308a1d0bb2162c2ea81170622089427886410d861a7a330c6d9120e174c41381311342272c33186b51442223c598866109e647cc80a48278bb6209a331c9cb0da21b644d081310d7222144478b2b157e2cc465a866109e614e469a81971bbe1c041bf8e2f12d5198607d81131bd626222e9c6d9120e197c5108d67143a198c33089ed023245843218f9b136e2d8c09886b915a222144fd8abf15d61bfc2e98a649f37359c50e89070cbe45846584d67920e198c33089ed0232197c51084eb21f626244db8385062e174c278879509ea2772330c9070cc243ec32f8a210c8629444578af9249d1986483865f1442190c7cd8a1c85ab288450e8d670d6e22443a18885174a2afc15e80970b1a162c16a858b0b1a241c330821f0baa11fc80180fb244a30ac1df89faa007087c5b18317136e0dec7d64d678db204c4195831f0b1a26244db858b25062d8a16ac2d505160a04320835506f6057c80189fa9a770e140744ad38952359c26d45cd8ac21574009438f8bb21c7469d865f15a62c0434e838f08ea1732202c4050b1a045a7d3c33702262bc2717cc5d1c4531ae2a286d10d6e22144478b2b157e32d46d68d351bbe388c36886b7110a2afc37e81970e022cac483867f12d6065469b8a070c2623b4635496b940e184c56e49438ab2250a098ca071342411c18c918f06520c6c50e89b7026201444e5896b06f638bc4ee811181de13ec0884e2f9422463c25a802f13f638bc38e8a2102f21b3c4f64e2f95ea3e9c4f6496b94223c14349820913da0fdc2df8855166e2b3471781db12d60a3c54b8f3913b938be1808ebd019200bc4ee8d431c5d411e4d0832713112b065608aeca07b40f40d08018a07b48940d0801a979f15dc2bc8441179d40d6323868123ee3ad2818c7a30c9e3ed23a3c3d5010e2efc0f381e903c238043a38bc70882130420e80d700912bee3598afb1ad532263278ab48aab15541bf87008797035c1e5417ba266306a069c8eb0df6034a088c14302f6322408881bea04b069c08d50238b22023280ec4fb187903de27c80f6a017076c2874ffd822e3bc27fbd1571fe3161c2c2808c9bff37fc00b4c258a7630940364fc187e63f047b44a4d966e3d0c4678b37167e39cc7b680cb14993e961e28a2e81772eb462884db09c616fc05d8fa49f9f228c95b8fbb8a8a22c47678d330eb5155e2a288a3116235ac2ab8d33032e294a7dcc339162d3eae29f84a319c222c440b88d70971091e1ea84a3048e12e27d4c83b19a93e9e29d8c36947f47bc51f42bb83c20aec67a4bc58d522f127ccc46f053a1d6a70fc3d50c160b24654887117cd127695f929b085612720f2c60b03ca387a6afcb9d165214141d7808287b70f6c6af84968107128c36985090a0a001c0a5808308413e1e06a8bb69ef303240634f758d6e221c57c8ae5088622aa7b2d2a9248934ce1bf8d329eb7193494e4f458a963eea160c54b05813c4e56691070be50aee35486ad05753c262cd859903c20f320a8c03f02a2031a780c40f0971371650289c9142e319c4ed4d478e321c42691cff1097533f624a8a24983f4a949924a57804a295a115c0610455304636c8cfc91cf033c47340f789d603da3ccc7991459031601980c494d71e1c82448c78de629aa2b4c31b1a45094e0d2825282c3371477040e982b2461a046c0e9011905560aa808c82a30544046415982b2023208bc1170119038e071808c81c30384046415f82be0232061c0c3011902b6056808c8037006c0b040198032058208dc019023514064cf89871392143c509435386a615a42b38b57118d0d4e2808353118f0c44463925c971b0c9c88245018a02045c6084501983e013c04b80951f6213bc86e8fdd03fa0bf42808d471f3a1afc5c64c1f8d26044c737838f071a) (ReplayFast.packedGroup 6 0x15cc4fd85d7140e014444584fb09d627b419d85c71dae0c3c07d837b0a61224e06985730b4627ec8da85d7140e177425489ed09d6222a41acb37159a3cac2ce463b8c7620d44db488b93f614fc81048358056034a3f1cd3d1d4518ee2d191b50bba175c4ee89a1140e272c018898909d6168c4ee91b50bae281c069857313f627b44e58dd11b99168e2d18a208b9727744fd8c4913d9168e32180d3070e351a0bcc9cd142627f43f189ee81a7172c0bc85d7140e287c2ee89cb231e16d46e88a1b0066288432689a112ca24b421486db114e2be465a85a31312315c16080d28b4710a450d8c6713ba26842d18a8b136d172e0bc85d7231e177450d8a1f140e272c4d089fb0c76005a0cdc341022105e68da8a1f1436272c2e585e30cfa00cc5088051085226844fd8b8d131220d44db819b13ba31240bc89ec906b26841658bb306be0c6c45288a919b61d0c1d581bb036a241a0cdc4fb06823a2c0cd467da4a228622e5ca1b0bd605848c789cb143e10a441a888b24a2281c4fd89890686355c633867d114627741e28bad1cc601b42e589ec911746d450f89cb231e20d42148a19140a27e44c383431b8a355c73188a70cfa32d41e28f7b13d6172e7df85cb0226379c7f780e2906b281c6ff89fa8fc712a416245a59fe21694267464b9e1a48e20b6c58f02d910069518a1687bb2e6c2c8837b15de026a0b6c5910136057c5f6851d1e5e004c8298cb88247048c4e286d909ea449c13f412389ea13e44458923024620d44498984824713d427c888b0db2418c1ee8a271346277c29f804702da205c3c485f30ad2032419a845506020d640ed8f59113a229c55f8cb50e0215e41bd812316723c120b6c83d114622c436f86db04fa05b21eec4f509f2222c49186d920c613541ee8401107a2a8a200c9a909ea279440b87891e5a17cc4df80c9066a402c18043dd892a14fc78f883d107620e440b87f715f21f8455f86df0db6005c13e860d18a612bc7db84a30dfa0f74322864b0fc61fac2004c5386b200a4284850502d20ebc62989511da1314e24a8f2d0be6032422a89491326018c023880708361194210488b8db2418c44589c112fa305441e883b102e2be479685f30dbe26ac5bac0c918a5248e63c897f16ea265c6a7892298f31b6483184a30972204c40c8acd102e2afc119883b11462c6436f86db04fa05b44d48e89144d05b6160853f18ae24c4478816c953f2a7c4fe4c6b9546274a629c35908a905ee2c0817a94f729ec15885190a3a11ec0094a7b82ba29ea618ce7b0d812f7e6708c5311812ea636a864b0aa62cf25cdd2bb0b2210ac29088bd0a3918d631a81ff9a560dd40ff4aeb8c6a07fe69581ff1fe20c0a31acb85160618d40788d0b1c892a0e54182f694cb14ec6dd8ff8891314f42448576949b1c3c4b5c71107121a7a2b4c9fd1b2e3cb44dc40678db22f0433f89a10ad20c6c1af89fb1eb222a43a180670316229466d81bb120f268416589cb15b62f9c32386490c1a183c56e47c78b0a045a365c58f01c11a8e0b8903c8aa31924988451198f2347c00940c18cca0304389440989f60cec36685e500a204444db8091140e10a451f89a087df32544db42a38952154407f84de833f0eac15e86a2812302444e5414386c62bfa048c14322c228840488a1d0d66221455f819f04830dfc6b4419f8812050c8b08a21110a2afc94f888d150232244438af907de1d744b541438db200cc4fd8bc10122287447683ef0d6632c4443888f0cc626dc57c8cb513da1b7c96383630286262478989dd224a447c0a2c4532019050e0488a1d0d66223c65a8b31111a2a0420483ef065606f46698c33091614e42a0851112d604c62df82a30b7102ee1998f38812302ec4f68091028a050c0988de51dde28c2098c989028a04c44db824113f610a448381bd1766229c65a85790a7214fc510907310ad051612089fb017627b4214890709ea13e44ee8989037a0f2c4db83350a5e15e429c853f14421c748398c94828702ec4f689070d960bec6f2833b022601440a28143033e3a52365c131136e09044fd80bb13da10a40488989145e0f2c4ee41318db209044fd80bb13da241c19a8b471a721c744d0813100a228840bc853f0f8e2622120c0bb13da024448386d9005e13d41208dbd1f42133c4d081312102032433d8a3d0d9629345d48989037a011c096877f107a15e429c89631e160f040464a4d8122241c6de84f50d4e28ba51ec4f506760cd4517467b89ea1b345c4833b145d090605d89ed012200bc27a860504821b3477886d917120c241de900d022e328433d40bb88120fdc2148a3d136e0cd405d89fb095201ac6128821037a30bc4c489dd02223d3c02840bb949a28f44db840907ee10a404888ed006600bc2d18a21131224b44b28a070c260f2442c86511a123eec4d087f70176011c5ef4a4d8a8a14ec8734a3d947a10241fb84d5085202445268a211b5615145cd8ad313f5293620483f70852241c019871d070e27ec7a68ad2947b102436c89a1026228f401c820d14ca2624503804706be10241fb842911da0fbc48386050c26079c4b28ef7149a1e843fa88550472106c58782bd090e190c351871d0aae2882532c9a1081228f410780390db204c41af84d5085223b44838a0703ce25945758db50e3a299451088591f9e30663df8bad05de))) (q (ReplayFast.packedGroup 6 0xbfc4c880eb1d450a4622384e51c62283c4f28ccb1406233c4ba88fd127a1ad44438891166e2b343f087431b322edc06489a306b21bb4751817504d60a4499482bb0f850a461ac86d912ea23f44df87cb1f9a2c5413a829106f60ea48d18ecc934738c44f28bb701921ad44438b3712ea23f449e89a3137e0dbc7e686ed03b618142cd49a3959a2cdc99486730d5a0b6c7a484b8919f3fec37547c38e6e1d4c3c68731075e3e7a3d3d0630dbe28b20a9c18102fa054c21880c68efb038c267428f851e05f403b473f84123c6224ec607115511be441846f0a7e436c3c389f888df14fc4fe41b79af6275209bc8b5196a22c45d6881718122c4474b8e2b14c204dc6e7418d9a560dc4132858f06aa164406184ce81ff005c8a588a281974a1c07f8a2d019626fc0db8991141e063487d8a270c0e1df20c6c18d019626fc0db8991037a274c4fa8a19184a280c8dd8c7a81ff032c4df81b71322274c0c689a9019e289c5109287141e2f5449980ff080b162423740ff93a626a45138a0f17aa14e4291877d0a2e1814760849c819726a44e981b71322011c0c683210196279471980d7037a348a065ca210b0626a40db89910642274c023897511fa24f450781e70e7e28b407f884f0f4e1f0c46782351eda2f9430886130ea60d7c0658fd50e6103fe4e9818d13ea26a40db8991141e079c39f89a3145a03fc190804716622a943dc841b155e24cc2ba812d0256032407d858f0b221012557c9d3031a27d44d1858913a606344fa8a1900da138c501859102da03ec2c784c50809268e1fb89778b1228623bec9d30baa29e239fc0cf144e143e287829993461e9a07fc9a9141e079c0db899113a606344ba88fd127a03fc77b90b681ff079c190804713ea25d449e86ab0e7e1df43d087d30fea08e411a8e6705320d7c33d8d8701fe3f823e0c4cd099603b42d2ca451e7911be23789e485432864017901e836f06dc4f2811d031a274c1508a271daa11be5a88a18854306344e980cf145a08b487d89bf06be0a844518f5917ad0a864df89d30b020e4a116c0cf145a27944fa897511fa28640178a0300da3c4c41041b78676014427d8893036e033c2ef8a2d0812163c76b8591250506de4498a211daa2aba0c6c051031a13e40db89e503cb13ac73e8c7d1bca238c79f41b7831a12d407b41b39ae21f020c6c5a513ca274c4c884d5135225d447e893d031a033c51681b7141e2adc4bb81b2836f26a419381bd13ca274c02389770efa19ec09680fb01ae26fc87d83350b0e3f720c6c991064e06f44f289d3008e25d447e893d144e288424a8583141e2adc5ea8e110fea1ff43fb8b37159a1e143d4874310e607940db867b025a0634613850f2156380c05782a103be11bc71c41b3864e06f4023877d0f421f4c3fa883b036e19ec09681b3083238442bc80af021211ac24787730eee1d443aa822d05420d9a4bbc0cf145a27945668af912ee26fc29b8a031eb22dd42f945a59352274c4c8804709ea16942788f0b01f614e40de867b0efe3f2a577c77b144d16964d489d31322011c1f685a5078a3b5477880fb12d710643fe87850cf706f4193812a8b4b3b5427a8a2f0b4a46ec51045a589ea169433d488b81c6133243ccb89137d1986330834e8fb314dc831473d867e36322eac9a310f1172e4e189f313aa34044f445a381c2031a033c5cb00ce168c32185d500ce039439e83ef1c66286c21489cb13ba287c680888a8e7b272c2d185cb11261f644c445d58e7a351c38c838d03561b24009830708fe17523ecc5a300ce224c027896b1342286c24a80670c860b2c2c089a310f21f646888ec9231e0dec6a349a3996a33524b5cef9043e0ce45cc830f05123faa491c08d05fd0396033858101c91b1e65a89cb19aa2622072c4290b46039457b86c90b961c6450d89dd140e272c6338a1e8cfb33544c245cb87de28822d5cacd102e20ec45186db05d5051627a8d19028a133a072c06709d6286c1f78a2100ce10a419a80e5022a287a072c9231311019e50d83ef0c8619f40338a1f0e321cf44b589ed14360fbc33e8a110b5600cc4fd898900ce287c2d187190d92272c48d80e48b5728441f78a1b0cfa019c2d18a1f0e321b1c01984f909f6268a033ca1107de286c33e80330b4616ac44989dd0852019c2e589ca80cf286c2d183ef0cfa16ac449803300ce26dc08289a28b97172c63384f90156281a4d1c5cb139516ae50d89890b5633544e545ab9436168c1f7867d0066192441e8bad10762be44fd8017140e10a45d989b71346183c30687e1102e2594476864715de27b42d589dd09461d742f984b915ba2f1c2a08d5e95df00cc4fd8ff9066a1cd24d1c4290db5248e4db8bb3063a229c4548cb50e86190c1af81bd21e20eac1bd868517161c5a2d5caf709ea315427a8ff1099e16ac18143ef87de286a483c509095227b231dc54511d615e4340811f114622aa1f7c63b0de6168c39183ef120e268431d8a1f236a10a4545888a920f1bcc31d87230b4608a407286c88c7746d42d1863b120e0ce410f8581009e163412a8257061e300c0fc8fea920f15cc31d89fb0a7e2fcc8da463b8b4618ec449c33b198518ee2b989fb236a277431d89ed139637446e6888b8b02281a31dd1b509d615cc4fd89dd0946262429f902f005626da2d1c5a3236a1774449863b01a6) (q (ReplayFast.packedGroup 6 0xe4e26a87ce8687450c48641e5875e3622088cc4713ad028e36985b913f102861c583511a9a163c0ac409d812a198203ec9fd019e27fa03dc86913e501e6403842080af45dc4554055802e271a011c053004600d452940538726014c4aa81e51b5a20f43fb907080a704444b6809d128a0ce4088896d013a2514050807d00f601e402b805300aa028c57b80f309ea178c2f28971162e253455389690de6181c88c834317cd028e1c9811112da02744a28951005e25644a680a3258e257441e883b051a205c57c89710be63d643698bb301920d6478b894881470f5402a8057013a028c70e8a6e846f07fc26883e31c420c0a0f2c53b0a8a4462092cb450255027604e896d02233174963409d80f201ec02a807d00a6015c1c98ded045204444b880cf12d2253404e8951005e25646248b8d12aa03dc4a0409d822225c404e8959223215cc2028236813b253403c807b00aa01f40298057072637b40888971019e25a4114809d024a2e344a0412580a2066a04ec949013a25041908124813f13ec0f2409d929a01e403d805500fa014c02b83931bda02744aa901720e102764a6809d0146027c743841a813f027c0518233107e15f4297c5391bcd04964a6807900f6015403e805300ae0e4c6f6811112e2033c4b4809d013e250448d895509ea28bc0928ef10ffa03ec85c446d8a7e47ea202c07900f6015403e805300ae0e4c6f6811112e2033c4b486451d4221cc3c482290b2a00ac4a4831b157108de2c1895c824b393c7d29070822301e403d805500fa014c02b83931bda08a4050809f080a25240928319064e25044a68051022225440178959046e3d6445188a90fee1d0c1d3837b0d264a0211bc32712820c6403c807b00aa01f40298057072637b4114835907222fac11b838712ea1b3c4aa8bf3039e39ba092c40512920e4c1148125263e4b141ac837b046f2fac78281cf044e025c1578660824b10143ea87f70f121dfc4a4807900f6015403e805300ae0e4c6f680a1013a027c716823703b6082419a8a9b060203ec0648125128239bc7a0440584520b8418d835f263e1f543c48ab90b0625921c9c07d00f601e402b805300aa162456e4343a19e21c2167d283018d0a8606580d885373b1410685bf08da0ff211dcfd10af108b636f86db06c618443ab40cb819608b448b8a210476160c507423b86862864150829b144208b406582290b2a0e4c4e9823b059e3ae4760851d02ae16442d2815e847727d41fb8a27092a24f44ba8a031f2e24cc11d806d199e06d40de88250c92191c3de43938536289c1a189f5145a181c1c9865d13a50e4e14d8a27145a181c50c834313ea0a8411682cf09960f142cc884f154a33444e9434385420a6c11680cb1aa6178c1a182cf189e132a1a1c29b144e032c1508d5313a6178c50780f3145a181c1169063194e20ec66a9305162d0a8614d8a27045a032c11489e51ac2280c1508e310156283c4e98ab7092a29bc5da8e1f16e50a864c882a1045a42cc06542a185420a6c06585e313a60e4c41e8c6a8543279414d822d019626fc7de873d005e2adc71884b9159a20ec635429b845a032c06785e5053627946b08e31054220c443c42a1819e032c11682a08537033c065822d05360a861a18b168537032c4c882a1053626fa150c0cb0bca2e24116ced5045908ee501893300da32b4577422d845a12d45aa89d309f626440de8a19184a280c167816d144108b64f280cb054226fc11d833f107a205c11684fd080a28b429b852f14051016065828d156e366c4f2422d854226fc11689d28543101427c82a111461e9c51687d917651e9e0658ed511cd0a864fa89d3175a0e4c2c082a0880b274c4f280cb09fa31e441e883b07262be41468b128477274c4df822d132208ec27e422d823a13e41168a21080a289a116d0fb045908ee4df89e5019644cc0178a031c622a8c067823b06b21e9c451881714de29fc8ab8a0e8477032c4df833f170608ec5074c799322274c4f280cb02f600bc7188831019e2a8a632cff50b7d315691284f298a7277c30389d898072be47b94bfd806624821d8c3b1101d2fce7378fe71bb52e6e3598887159a2984665932b1e910b3e01980cb06722e6c2f28ed5005e42044498991009e0a6c16789be973700cc5138b8b141e032c5cd85dd005e148c51686070a42127c66e8591210212d450c89d30b1e0f9c5f984cf028a2d5420683f7179a3d5432185391afa09940af85ff228e031a5f9c03301960ce45cd85dd005e148c2628b1697af163c0464b9b8a6e00cc06583390a4632f25ccc15f06a92e2e019928696eb03845a8c32b13212ce61738cf68bb7176c7704a79891a14f42bb40fd837203f460f49a397f2355a06cc0d9250e283a339c5870b0a038206cca2b01b2289c359888f196a223466d888715f228b42ca860714f219cc55b913d13462abe3038f609347076c4df8d0d18d62642339c60714ea1aca223c1ff196d0a462a0931682c70ff4232846b0a0903ae566904f195103665159287141e28843928975127a111c27289e51c62332c3598887159a03ac25d80d90d561ba44df867320be0d646328bfc81b31c94510844709ca38c44f28a2b250e289c3598887159a12ec06c80c901d60a4406880cd137e26441b78dc881b313944f2816301b235cc1b789be81d70c6490d832b06de) (ReplayFast.packedGroup 6 0xd0a116c7050b75014e029822c806b00d40298c648c2f014c30b4925806a014c5cd40fd80a603f2075c053006a03aa3e1c03500a61f0a3a3c03500a61d1a09bc035026d248602980352069247601a8053179d154601a80530aa1246e02980351e11246602980351f31245602980351ec9244601a805314ad155e02980350aad24360298f128457014c115490980a6259a1e6c053006a0f3210bc053042d239e01a80531fe9064601a80530321237e01a80531df5232e01a80531e91159602980350ac9231602990e887d7014c1f548c3806a2f7245cc053265921e60298c1e90e700d46d3487180a600d44b0486980a637d2432c05310c9214e01a8d1c909f00d402988c2907f014c01a905e906300d40298eb49053014c01a8f7c904b00d402992dc8ffb014c01a92b28ff3014c01a8bd88fe7014c53547d5806a014c5d147cb80a61f2a3e7c053006a29223dec0351bf11e9e02980351ea11e5601a805311951e1601a805311bd1d7e029803511891d6e0298efc8eaf014c767475580a63cca3a9c05310a51d4601a8e3a8e9f00d4700473780a600d46fb4733806a014c7134731806a24aa005c03500151cb601a87328e5300d43964715806a1cc2367c0350e51197601a80531475169e01a80530ebd138e02980350eb5048601a80530241137601a80530ea9021601a8053010910660298736880b014c3ab406380a6018a1eec0530ea50e4e02987508687014c5e3432f80a6378a14cc053006a1b44724854f0e02065c2aa8121100e0a645d58e910322208214cc053006a153c36883f925a6108447b85050c261eec45392dc83a7212c2ce4129862640941874125940228344f184a3211e3292072c36f1e523a8a040c1d301c21614101407f8fe20ffa01cc6e9207100de2c59282806b01fc49a8081121a0ca401a8125121100d603f89350102243419481291252160401b807f126a00e401a86b5111a2c1c76f82351222076c75e4081825224a40408b6312220394484833715e1039603f8935063e0492040c07f126a020403f8935022624743598885174a039201bc07f126a00dc040c9090656049201bc299006e243448c8129125222145d28fa70f9d00de48c807f126a1c5403f8935065200da01dcb6d15d900de03f89350d6a04a4494888d160e00dc48885811dbd00de01a888f1662221455f803b127a00dc197869301010cbe094892906f60e0c1c28013080e43d427985390aba1c0436a8920807724640198921094600d401d8915065e2b3c25c432f825224a41ea8342853301fc36740e5806e00ec2718ff90a8a0e4a03fc07f1229020633d890880ff039448e8081127a01fc01b803b0a8a3a6a040c07f01ca247401b803b00662484254853b1d32137203fc29901ca24740948929006a00dc01d893100fe24f4019871d1a0e24841978319095214ec48484dd10521e146f4407f80a6039448e8129125224c40678939010201fc01b88b90076151436884e310422eb457c883d1162377c528865d124a43ec69a89111e0e1d3a1c9cbfd12790a66094892905320d0e2c089248533039448e8919006a00ec1ea84190fe62e941c940e5806a00dc01d865d124a24541a1890907ba2434072891907aa25aa072c34312120f744868327025224a40728915007200d427a8b4912620a6461343dd868604a40bd892881cb04a449484eb01ca033c4988129125200d401b89091b5e1ff43c2867b02f624321a1c12909d624a2072c65d124a04a4494893901ca13d427c86c31232242448a83430066341c49087f912621b4c6804343927224640948929127a1f64633893121f61e5448840e5927204a449480e512620d0c48b890c86871c7449e865d124a04a449490fb122200e401a914318061e82072c67f16ce248448a8939025224a432e89250c0e19fc07a858901c904a601c8035254a21743d48129124a169c1a192a50252249442d8aa50f4e0ce448a8405123a1e9c1ee803500761ef22d3d2a50252249442d8aa5080a24743d383dd006a00ec48885a7067e24543decaf31c8224622d3c7a712224a94094892510aa2cdc1ee8405123a16d419a87bd15e6076c48c8a97122904a642e87a9080a24743d383dd0b6a00e401a81291222392c48685a7046a076c3decaf5066a2bcc72145a787ba1e9c18c85a70d9104a642e885b16621ef448c87a707ba101448e8035006e2c2c81d8909121a035c09447bd8f521e9c1ee8405123a00e401a8def15e6177c2f183191262309c48647b99a421a7a092c035006e06f409243dd87ba1e9e49a803900762aea367c6b312690f76202891d007200d401d865d124a1e9c49e83dd0d9e24c43c388c11272216c42e8aa50f52450c48680f31232333448a46cf87ba1e9c0678939127a00e401d85bf180621521eec7a7007200ec48886cf126224b42df893d150222cc06789390da2101448e85b50b22163c1ee89210a7e1c041bd811716110f7601783dd02be0234290836b21011b3e3d3893d0cba24943c386ce8f4f19744928039007600cc38c871d124224e44988017114631442df473d88fe3fbc20546cf805624e232ec58312590d4e2f18cd7067e07f47fb8353232d169602986d31aae1b7c282850904fa10f40b48616880b00e401b803b0b7e216c3dc8405124200cc49e854509c5101648a803b007216fc42d87b900d9)))) (q (q (ReplayFast.packedGroup 6 0x275c2c78105133626c418d912713ee079c50088e1138a28fc30986110b1227e42c8855713ce13d43538ffd145d155e1af85451832155a15ec1b3224e27f408290fb237627ea0d9c0cb224e27dc0d98a010f0e1d020d9d127020a266c4fb802b1362079c0d9827f9306143c4e241b38cfe00544eb8105224e224c0ce85ea802b12d413f8015140206cc4c18a59057a26c219fc12323110af6082912718c227ea0d9c10501ed005613f80cb03660054358807d130604144cd912713ee28e44e241b384fe26c44e284b5020a266c89389f7036603dc4c1427f81961ac44f38933138a09fc19f807c84ff449c4fb83d5096a28043ec8c371c2609fc4fc90fb136108468dd89b083373e8468c8ef1077a483a082c10513ae0af48688983138a1cfc2ee89f90d4a27f40cd89b1234e279c96880cb13fa33544228743107a314458782110c86019c5008d4707e60dec7b7473f857a349a352cd29057b066c4d8810513ae0af406785e50e3a28040658f73114e32d466c8983037a0ce457b89330af10af608289d713fa0af450080f30e32279c06589c5067f4b443a042bd8e8227f489389f70c0e066c4d8810513ae3d8445188a715f2212c6288cb5265216641e289c513fa449c4fb88e119aa0af44fd89831caa0c162c8858f0ef90af67f28f43161e06d40dd83930aa1093627a8fa111c614d20cdc10513ae449c4fb833f138a0af40798d8115ee28044fe86a519aa260c0cd911f01de476412684530a6a060418246a5907a20ec4258af9163e25bc7d142bd8d4a04144eb89c5067e279c15e80cf0bca1c748c88a011986418c49989f9130606f41fb8579190a20f41ac8c5108aa1cfc2df42bd93ce27f415e8741833a27e215ec10513ae271424a86a5067e449c4fb88e107ee4b4406587191402181c7aa8c970a8e154415e86cd0e82260c0cd80ef049a33ba3a0c607037a1d047f282c9166e2be47a18fa306c60e4a15ed12713ee1a9408289d7138a4b4406587191402181c19f84fb0d7e260c02781bd0e823f9415e8b3720320962352c10513ae271419f8af31f662e4c4f389f9042228047e089fa8423449c4fb89fd25a2032c1fb86071eaa301c5e64105a24e27dc1088983020a271435289b1043a2e4c57a89f9126a27f2352c211130604144e287a51402449c4fb879109f21a9453547918f4a28041af87910196449c4fb8105138a0f5425a89e71a8644b44098817174a228c7d189fd13f603042c4853912611e4689389f70422260c08289c507aa1e9450084b50de6417413f86a509f21e42082c9c50f4a280452b89fd0e3a032c08289f9232226c47b988a3102e08444c1912713ee0f54275912c820b295c4fe871d019617943d28a010422260c89389f711c2271478786130c221fe44d8810513ce24cc61b47f987aa3dcc451884b102e2a5c0f087f894af1e94500912713ee181c78789c490e3162421447a58422260c89389f704521ac403e89c507aa295c38c80cb10e227e46ce912d12661e92438d12713ee387c24a83d511c24bc432289e718fe13e43048e1d10e212e43fb86a9199a2d7c1f68d4a94af08444c189c50d6201f489389f717863d9c4fc8935a5e2279a108ca57136208440158a008423271436c8a571362449c4fb88e114fe27f47ce91910196418c4fc8f0f25a6184c108883d107620e46288af9157e40c449a882504821bfc32884e284233c3c30992d3037a0f541608c1515962a8c26084b9019a035425283430d9e138c1be86510422419c37f4aa39026205c55f88a30ffa209432886fe94ff449c4fb83d50c0e32a47d44a6ba3ba27f252cc0d7023a0c741af8cf911462ecc3558eba94af035c89389f70d6227144378acd1076295c5008cd500f9295e40b88a314ae3dcc99880ca94af449c4fb8aaf13f91d8e3218f8a813f13e43b18051013e03da3c8ce1313cd078e0f1834281832054060870e8e8b0e1c3888483102a1d140d4879094a744ec5dd4a51812e024c2b6437782fe0ddc17f43d18b4e1e6c109417987a205e243dc87b1611292627a83e10ec628f62c28a3b822e3f7247fc08d11fe4162228c71d1526114423a90ea92d325a421043e194760f8451e4a3b947a161c7fe4a27812e199471a497580ea43324b8c1f31fad01161c3804514ed25b604684cc92d70f444f74771a3c21dc212fc56d04be004a4b4c8010cb9126e1568d7f2056126a21ac3e30869259e94786bc92cb09d43e54961836a213a4aecb27133925561888717062e0cc42e782268c5b3f7c4d845b392aa004a21ac62d0b650efe2e683bf1e15007600e858f0869007621a801d02ba25660498955870a082a4a8cb2d0993024436d415382ba024c79383510416054c1bc443582ba10d493483851e4d10d621a81ab0352478c2648e7e886b025452c81ab23c639fc21a807302ba0d5c07481d51af2057489b84d1035206ac4a882f9062925460ae9137099613440d481ab1cae04e418a44c982ba0d44793842b0992054c03b494d8b0e160c07449498b0a161c5cc422d86260c44104822c928b192479a494182be147249ec9f1244214ec01989fe9273043c2774935a56e1d741a140798fc22be436d86df0a121414307860d02d20ecc232806300f124c65b789f88a87213c2a1472d8e5a1e32496c35d205924ae4d784a9136108b61bd822c92531b3c1a1470589c6) (q (ReplayFast.packedGroup 6 0xf9416d82dd03b607a417282e30266082446085bf0b760fc4328872911ce1ed40d8837f059a0e82099c339061e09441bd8132824b2744020819b04aa01f42708a0d024a43ec09d4125866a274402089e30336095403e84a309c2423c5068a2d142e20d4410883b10aa251c4f98125232e0c9410485bf07da13cc29c850f985215e2092c255008213840ed812488a33f6c2c9432194de278a12ac041214a00ba09dca2513c604ec22841c1833601043ec89e3005e01f42518ee68083066c51681c1214a0104214905d046b05b400e858f150e420432d85911a6209943c84207885e004a020c5c9131e1384506819b008227cc27a8c291f72269c19389d1040e011c104825510b6217459887a9025a0c8411a80c9066a2fba12ac5c9131e13d40cd8fb9134e274402390a5142e138450685bf07da287c27880fb0a221e0458391bb0641081e02089f309ea066c7dc89a70b92263c4e88047040e14e47858a9501f619ec3c0823307da274485289a709ea17244c78e81143e0f149808a2e840f172402089f3033630a45168cbf0e02287c27a90a50b920dec7828591145e163c7fe4041a14a285c270819b145a151426a911d0b92013c0e0898f11f206f428789a70bca081c10480411cba216a103c33909aa04a412b8255040e2a6c782837b1b61143e0de85450f4e308a231c46309c64af20e0c575038213d448b81c1144a13844d384f50b92263c506819b13a21c8c2878b470bdd07062ba8671134e17740cd81c08ce3066c8b78a250b9213844308a0c8aeb285c270819b0aea188e27a86230bd63202311c4f51f7117566f28a310a720fb467845c98b92224c27d906b060a287a2e4c5c9067613ec2ea8de51462044c6ed847f062606ac5ab45d58336418c03e8a17145a27cc03d84a91db627422e4cdb51126066c2ec8722815f02bc1f545758f322892228d0db18ad0e9e8ab8fdc8337066c99883a7033620548148450874f0e9c4f98033020a12a4772819b0e3a176450b911d199e190c3a28a928a23011c33d43a7833640a40cd871d0be21442175c71d1601066e2e489d10aea33f401981051852066c4f984a90c45066e0198575074e0bac2e485b5144a27444c78cfd0ce2066c2ea86868337066c8c742eb93c60bac5d090f88ce3019c0cdc4f5033619c42298a2f099e1a8e2c88bd68ce300cc806824c8cd700cc1c482691722180c22485348c473b9452989f28b93429450b45bd8ce237bc34f85c91e150c864d389bd0bde0c8411a4575944a2744019810511f2429450b857513c6128c31185bd141a43e45da8e1f159a182441d89208c47429450b89d1144a00cc082857513c631244f984a319fa027c4e88a0d21f2423c5da8e1f1032182466d8e031c3915d650f85750b7a05142c7859101c516f604f857593a228948528a170066041463489f2874f0e9c4d3898f0b0227445128b8d142d0e9e2f183a719ae263c2ba89e3006604141a989bd1e5a2b3441d933105d50e9e01983a7020915d601981051c0a0e9e4f984a91dca27442c091f9175a20f481d8033020a1c747bd8a2484bf294438b41eb8aea0eaa052c7a50b06188c49980a50cd6097c38e896b0596041436985391b522a2c3038d950db622944548cdb0e86303c68886430e2e0dec2ba8163074d03d60b9903c814b188c0528da90b061e92052c79f0e1e08a431181050da6097c499871d0db203d43c98d950c0e29041af88a3114a2274590884b18a2336c2cc8b1f16fe02940f085410b4e19743de81eb0e1e0f442df41eb8da60eb439482dd0fbd058e1ac80ff88aa0e1c53b86a3161103d631181050a760b843cf870f0b2a08a431181050da6097c499871d0db214e44f785410a7a1b2c30380ff1146229444e884b18a2336c3ee89450b4e1e5c3f787b703d600246318a690c8603d42de84d702c51ede65588888f3f16243d246238066097c36c87230a6e1e9400e8539259e196c2c8862304ca163c3c8c60302be10bc238cbed0025097e29c825f0f4a1e7c49984710a6d1e1e2c2815f25cd1c3e3c889ea8cd71e444cc425f84be00cc06591690f4a160c8b687870b1245aa12fc53912661c4c387838b04be19ac3d2c9ed0f23151429d80cb00660412238c01d259e164432d862304ca163c3018b9908e24cba191cc0f17d22652130c52b1a56148c84d908d04c10a2619182888e7f10143db46cb93e627a44f78e9d002e217a353c7750b4d0a260f38ade84af09541448256857b14fc29c89371cf2275a13fc36116c2227a108c1050d6627fa088c5511ba904164fd807d057a280438c84e5020a449c2c48211224e01f415e8a010e32162413f810505c221d43538e710a72350c08846a78bd6367a352c7e30dd90af64fd827f13fa04144cd912705960af44c186a51772226c76489b106b20dec1a8834f1a9a32ec1818bd726051a9613f89fd020a266c165912713ee181c3eb8cdb17ce271215ec2bd04fe27f489389f70c0e01f408288a31ec21b844d8835906820bf42abccbb14a90af64fd827f13fa449c4fb8607020a266c4258f210b3626c40ed834106021644365427f93f632cc03e40c18e3a1d1406041b385fe0bf465d8355013a4c0c0b880190036038203ec1051336449c4fb86b1002a275c0d9906300fa00ac4d881e710e209fc06785eb112506ce4fd86b1036601f415e80cb002a) (ReplayFast.packedGroup 6 0x29e441583af00aa1e0c3b44137802a00cc0828123014a02c436c82e10f260e1c09b831101f61b4c2518f59190a228c44e88a71096205c5d68c510fba32d439c84b914c24cac7fc85050a1229e441583af13d627a40c3932910f104de19d83390275048e00a80c1002a05a409b81230066041425184b502ee05ec092917d0f8905ee19c86cd002a00cc08284a302c63d644518817097603247eb8971047a2a6c7828117200e0e34201892e82ef05a409b81230bd62e2409d4169826e048c00a8033096a05a438e86c302ee04ec72181db02c646ec608413b802a00cc08284b5024a00540198105094612d43e2813b213220743038743232a1eaa0bbc015070e05a436180150e3a048c01981050da60c44187811909ce086c00990d7012213240338d8282d300540b488150be2345a0b4c123002a39c404881370066041436984a30db2019c09d85ab16ba12ec26489b70192228c45283350602212c66d81db17d2166c4e3413b802a00cc08286d3094612d43e2881711461b6a09bc01509f2044c19d84b5161603dc518873d1bc9048e04f8123002a12d41a983351f6228f2091c015006604143698583136e0f2c4c440b181820052055c4eb02f5005636c84b50fb2032c0e08105002a0cd4170853f00f61c040cb8555015620ec2bc8e23072a169c7ac876d00a902ae2518c2e80f722c445788b5102e32d439c817680ab128c451889d114e205c3ee8cb50976142460a8e170162036a00ac0cb0382041429f84a30db212d43ec801500aa364200ac0150196070408286d9096a1f6403d88d1136626d4055875d254e4adc1c980cb0a7e1b6425a87d9024605a432780408157228c40b8a6f135501ee06581c1020a1b6425a87d90155005606581c1020a14fc36c84b50fb216040b487010aaa0dec05585b501960704082853f0946005433f807b182a1f5441c407b8a7e128c4bd88bf1bb60c444d780fb00f638fa091c0cb0a7e1b6425a87d902d21bf2055c53f094601567b9835f114622746488817157e1f740cb85550a0a1424234865d164620040cd84bf075e1ffa00ac6d9096a1f6400a80a500aa00bc0828d43024602ac4578af90fc21b7c16a85088157005405280ab00aa12d406586d90fb21bf47238bb3096a00bc45188a7102e32d42b48c570c8a2722091c0cb0db212d43ec8015014a02ac02a837b231a00bc45888170ad222bc57c849d00af22d465a8c57138604dc4d540558246032c2eb8015014a12d436c80ab0a6e041402a8d430b6a1f643c980570b961bf40cb88a3113a229c3478bad196a250c62b863b11bd048e25a80150db21c8c68140ab802a1b6425a87d9015622c4457881715f21b7c1ac8455019214dc76e40ab802a12d436c80ab014a032c3ec86fd0b120fba055c4b5002a00bc6a180cb066a0b8405286d90fb204ec25a802f020a032c00a80a50db23a7436c856f00aa2e3c61b82de802b032c25a80ab05c20054122802f0db20cfa00ac0ab0db244cc00a833f096a1b6406587d90b12338c0c84015896a032c29f8537002902ae25a80ab1146229c40b8cb5024613ac29b81338362032a091c0ab113a2afc451881701961b6425a87d9005e04142b484a30a7e048c64f818e82471b640e140ab81561b64091813303871c8c585412381561b6425a87d90382048c0e185890991070e36c8904838312d429b413381961b6425a87d90dbe22ac13e84b5005e0414065813303862732055c0cb0db212d43ec81c111561b7c13e80ab02f600bc082853f038627244e689ab12fa191452f8f2c8387032c25a802f020a14fc25186d90fb2070c4788a131b2e15a44098acd102e2afc41d87571a1e065c16084e28387315c41e881716be063a055c6d9096a1f6406584eb021a13e46f9849d0156271c4418b5f1409070606584b5114e32d40e084eb021a13e46f980ab0ade11bc62b41c1914e32d44518817019612d40bd802f036304142b48b190a7e3cb44a9419b8162059c0a54055916222bc45a881715f232d45ae8c5700a906460338c75099105a636c84b50fb2032c4578af90dbe22ac13e88b5196a1f844588817094614fc2828509087a05a40cd8a6f002e27341af89ab21f606420cdc9c711ca315c30b41918db212d43ec80cb115e2be429f85030dbe0d6445a8cb51162205c53788d50ade27241af8c150fe626ac4be89c305f60d040d941778af206f4486413b8db2160c4638c45136d001e2518acd15f21f8448184b90dbe0f1c0b783dd06861c545ce800682671b4c09984a30a7e04ec4c389c9133e125462b8047107a20ec3fb8079083504ee29f86d3094619145af86fd12fa265445888af1166205c6288af90fc2336c25c84bb1d8a3b4c16380cd122104ce4748e5111a904964dc897b135626b412389b281af30f45c3407d82ee070a03dc821175a2b3445881910975014645787e11162205c25d81670a1101062aa81970cb900c6018833b00fa014402084f90226376c5188de5062616b48204041943e0954270804113c62744506819b145a27cc03d8c370b12285a03eca1f0336095403e89d1008213845068589142e04ec018825513a201044f184e1141a066c86d8c3705f627ca018ca1f0082278c0cd825500fa128c270908f13a2283451688f9131e013c09289bd0c6600c406b84bd1026206440e8a9914e61d0c2c48a170382))) (q (q (ReplayFast.packedGroup 6 0xd645fa838713fa12542bb857f0a720e7c6a88e8e809304144ff831f0d6e22443a1888f196a22341198b0719b627ec5008a0305920704030848f08862d6c6698577083a10540da83f708d6156c419883710221d3409080491fa60afc1d18231054a079c6ea8614859304144ff831f0d6e22443a1888f196a24b40dd837b14ce2a444fe41c1820a27fc4fd8a01140623840e082c913fa08f632c871b047a1c42164c31f0d6e22443a1888d19b6125407582c910c9070608289ff063e1adc4488743111a336c4fd8a01140623844eb84e50e3627f424a81c10593022c16482770316192432382508383125435b88910e86223c65a888d1502336c202839310c6070430d85651d66317a366c105196227fa35dc09704d20e241a786031942304a341c10513fe16d418f88e10a721a7c4f389311d5a0fdc35684ad0b7e0bbc7ea827b125119ee16e871481d70f543598065110e07a40f080ea8ce3191c418466d8b22163c300847b08f231541aa466ba24a260a203c40718b118ee526870b0d3e09a43358b91158918ce52a8a6904d21a7a313c59113f5098629682608be305cc00c45ef834a244a2ebc71b1601172e0ca81991c31108e1048f8c80b3108c02c45c9808e037a2d6c36f0662352431389fa8b57038c04683448aeb0484765432f938a04144ff8ead11c227e44988d3707ee1e8c25680fb0b7e082419783150662266a270c333162a4c0c7e644bd8f82038a25bc66101eb03d41ab449d895a203a22ac2b9088f06ac2418012888b489418b42e387de0b8a201c61107250fbe08289ff07de0ca44cd43ef87de11144fb81fd020a27fc20189d722ae33ac06483590d662bf444386a914c5111608289ff0806275c36c83ef063223843598887110a223c59b8acd15f22e9465a832b1e76260c22286070c2227f422386df20c60e1c9188693062214e474989e6888f0c641ac8363073a111c03183d5101a08ea222c6b3110e2be45668c8f17fe3d4c1ac81db0889111e25c84c101924c2425b440387de04144ff89c506321b647fb89f70d66221c4468af9150227ec2c489f90656260c79c8d0d06b2076c04383c5223e279c1fb86df0b7e2c3483143f1a06224521f7c10513fe0c7c4d843e589b230021e5c69713050f1e1a7835706e640f21ddc2b3056e2fb41a780f5062d0e8607a834e871f041456c89fe86a71a2c344827b08820e4a1a0c49513890c968028a89200d088e1c386651b863bfc0d2822285e70b0c12842e3820a1adc4ff42d5943200cc4fc42c7a3321b5a160c6b7110a1b443478f750e090a3e4f18cb113c1095673d828f06a909460429120848f16fc09883d0829b13d45178ff1099d047e36a8bb317020d7c0a682f70d5a0b6c28485051922059c234811e848b0f8c223423d87160e2400986650c3e2a2423d8603068e1bb2111c2850ec20c5a103cb23033503961b78ea301ca46f40ba81d1105908064cd80331351079636d86df0eba09f4221861683871ad44488743111a2a044438b3f05de0b6c98982130b750706341855103170e8c0c583aa836326b434989d4835f19b434f418f8b0e2264100894912e906262c8809a830f223c65a8885157e3d120bdc08b1f862ffa0b4c17b02d204120bdc6d123f605ec017c02f081213ec19d8dd282f71b441af9159190905de06586d90da20b84380837b01fd05a606586d106be001c4768123026e04ee0dd8c84826f1b44020876b1ee6229c65a88a30f7e0d7c08f800505b60bc460a80dc8247343c508411f9ee622743ee86d10e020dfc0cb835f0082169c59187bd0a12066c08f40ff9862133407f84ce823f0eec086c2dd029503fe229853502ea29f2058c2070c0501e62a78a99174a1f743d392b125b61aec28283f912d100de2c6858b01c2302a00ac4211f3d001e00a8387000e01e400a833b1e220c44111803680f3001c00a8079222a0054003870900f102a6054801280f30054019810500f23d641ac80ff002a001c03c80b1006604147ac86d90f26005c2c09194816300cc08286d30db618141c74079896a02944538cb5000e005403c813b0bb213f442b4079914e32d4052907b0aee15e44518495023e25f2003c123000e12d427e80b0800f005400380790066058c1af89aa80f3048c00389c31392047405280150066041436984a3096a3d6464288a3113a205c5d68a4b0fba12e470c83fb1cb2141421d8189020607943b940078246029400a8033020a12d40bb800700f204dc82a882115f205a203cc2f318ad001e09180a5002a00cc08286d3094612d4060810d18ae20f441d8817175a31445258af90e721b6c03c827d1d22001c77189ea82ef0054019810514de205c4518017018204320b4c0331eb2041209bc33b021a1c7470d40b1826e048c0588359002a029401981050da6128c0bd883b02d2204c3ee817682f70d6401981050da61f840bbc509029229da0b4c359014a04ec62b835f138630040648455135504de05880150246029401981050da6128c25a8f59114622744538817175a1f7465a85090276315c09b87df017a05a44d58335149632140648c15035e45144be41698b2a029416d89c316223024715882b10e504de09180a50162005401981051eb2229c65a8137027730546cb4137802a00cc0828123014a04dc36984a31eb222743ee8505114e32d445188170972) (ReplayFast.packedGroup 6 0x9041bd83d1062e0c3c1148fd883c70c7c843817b03d20b7437d80870e520eb42dc41b386fa09042bc8e230736138c0f18230812b16242c6858b01d2045c86e8316810304144ff808113060cac5568081130606f408289ff0656002c4708abf03660df404a8a010d6e221c447889115f232d43a1827f034307f42bc4095957e06cc1bd8081162a0254008837b162a0b84316836f0102068418b83311ab60abc11382751e1a4c0a13acfcd0b0232ea04ac1b306f62c54170862d06de02040d08331012a09d47e6409586de4c0c79880951af204642798f0d027d09d68938cba83430bfc188930303423cc20d9c00b048202044c187010dfe2c9413a81b3140109d60de810513fe0cac00588e10d6e2bfc5a5888f11220d8465a874307520a740fec7fd16b622aa0d9c1bd020a27fc19582e10db21adc4478891166232d43a183a9074a0a7448c82750f661f24404836900be05bc2bf8685129e125a040c10513fe02045008333036630ec21b859503fa266c194800b11c2332471e86b713ce221c44288910d262be455f874306f61d741b387010ffa3d6c30b4081866606cc61d807503fa0dbc15f808105fd06ce0fe8333057a0dbc05d81b2857b07f44cd810513fe27dc66f888715f20ccc17082e501de189c45641fd86660474170800b020a27fc31281fd13ee19cc50083ef0d6e221c446888515f22a0455f8ba504820b9425a82bd0e020dec3498d41065e279a172c2e5140119ce31281fd13ee0ccc1b782ff017603244eb8211110e2b347034625866618944518b2b05c628041b78cea8c4b189417e42e585ca1b7a312c35906de1b7c500461b9c4237ec81f45cb86663884428410f821e2cea1d3c5870b0219cc9418333074d002e00585c9a24e27da269c209073f0c5c2c29224857f0dbc33983028017002c08289ff073e260c626888f196a221c57c832b0b2a280c5008c9d182a13244fe85390d31002e00589b106de04144ff839f130631344478cb514060afc3028bf5153d0afe15f89d7020a27fc1cf8983189a223c59881bd0656002c4d885c903b60c0c064812701f62edc6a18c330a72134a2e4c10517fe27fa2cfc333070e37ec53b903d06210e7e15f89d7020a27fc1cf86b3110e2cdc5df89c4873f280c15f839f1a86002c4d883870d250e7e2cf82bf020a27fc4eb86b311221d0c4428ba5111a2a044438acd073e002c4d88a03011704144ff8d9911c2067419989f90b92279c737869304120dec8038877074a0e8c045845b036a06ec14e87048b9306744fc810513fe36644708aa10b5a17241bd8311061e03ec1048e190ec621da2e4c3a301163e141a184e31fa60a7443b45ad836a172c1d2459f857e04144ff89d70d6622345408887159a002c4d88a030652266c0ce89f90b3e2ddc25c459f9a8639bc08982090436446c2adca3309e50e7e08289ff057e275c00589b106b20e7c194899b19d60ec60ed806513890e7e15f89d7020a27fc35b8887166e002c1728a0106b2280c1d8839f138a2efc302860917ea27f21d8c887159a275c0b78e06873f0afc4eb810513fe1adc443800b023a23845bb80db959a2cdc25c84c1094e036c3b7841904f209f42cf42e5823a04144ff89d711c20fbc35b836106c6221c5668af90db618441ee876d16ee12e46b684c084732a5c11d804b073e08e215fc10513fe165400589b1057e28041f7862705ca1ad44438b37076203bc2ad83590606076c101859d12ea2f6a2adc10513fe0afc50083ef15fd0ec608289ff057e28044c18afd057e280408289ff07de0b944cd800b096a23841b186b511221d0c0de827f111e32d45988c9d0cea4ae42bf83dd00c611843b6880d0b92125a172c2bf14020fbc25a810513fe002c4d888e1033a27e41718887111a223c57c8a81166232d464e86db0dbe3cec308835906c60f741a180630eda219c40682c9130606f461980df0afe08ec2308413026219542dc42c981de468a15fc5951406002c4d880a1833a18c41b78a5514ee0afc65d8fcd1e62028412942bf8b5a07da0e0c82b07b1002e005874080931bc41ac91348017280c1c38a03020a27fc3668a0113f608f44fe8049063e1ad44468cdb128a223c65a8a81110e2cdc470855b1a9a0b240e0835b06ba0afc31289f70b32166c64382e5101e0ec400585478b1e02b2005c59b03c2166448d88290d9e002c32e878f0686151c41541c1859204144ff823d13fa0c7c35a888d19b625144488743110a2e9447081c10d5a0b6c16e8a690c6614e44f384db09be1d540da819507490706164810513fe0c7c35a8887166e186c0e089d68c3704144ff831f0aca39dc89a89f7078a166230ac6f10acb0d3c1328d2a8ab7280c08289ff0d9a28044fd823d13fa012418f86b5111a336c4a288910e86238484d84370ab6190c15586870d120614246884f04a224b22adc10513fe16441ac8a03047a27f418f86b5111a336c4a288910e86223c65a8b311502221c59b87110dce160c2c7871713ee02b429c85990b36321c1e2841d13ae44d426882e901c6260c0de8d87024e0654128441d9c2e20a2024c6cd009227120e0c10513fe0d3c134831f03810b2605082aa857f0d6408289ff0de20c7c35a8887159a0d3c13482651a56275c59c81c1946a1c5c34f89e680931814500810513fe0c7c50186b7111a223c66d8cb50092)) (q (ReplayFast.packedGroup 6 0x128c36a893313da007c58e8001116222bc0288817175a1f845ae8057181229bc28483cf1b4626aa15fc1b506fe0e9211bc025004e0bda108c0cf00ce45d437841af877a132c80e84d0833b15cc0628933019e10a43588105033a47ec45787e10ad614cc373852b04c2164c1e083c3035e0ac42d9849f090906be0058149120d06762b9819d1a5614b413083710dda164c1438355013a006a0cec573018a24cc06784290d6204148fd86eb0c0a0672062c0cf0e3203120d1c0dd05e906764598cdb00ce4a220c5c8b319b60c8a082c0cb145500d625e84cc8017002c0728b7d006a160c4fb4035806a2712024c31f1eed00e649686f91c2d00d600580e514062df401a8a01007226c41c788910e86223c65a8887159a04144ff831f0d56238453889d709ca1c9433f861f03160f141e980491a560674137813c833b002c0728b7d020a27fc01c89b1006a28041c78887159a29c44eb86ab063e1394392861f03160f140248d2b04ca1b9c5ff8f7103b6266c169829483170394082800b16fa00d450088e113fe00e44d8838f110e2cdc566888d0466280c53889d709ca1c9433f88910e86223c65a831f0b3a16640f4813d091e334c4758577082a260c4f383ed09ee352a09ec8690c3224b40dd886306fe0df456580848223079c7b8828905de05bc48440e58de600d4500800b13f608f43d889fd0e820d0401c89b1071e223c65a888d150203942bb857f058606d432e85511f69039601c89b1071e223c65a888d19b61a34338868a81170b2c98983ab031606ec398811081030d6484d83ab086e06ec1a14039833a266c01c89fd059604144ff83290d6e2234583813d010200d4500808b13ee0dbc7e6838714ee17d40ed84d3046100e609e8039006a280438d86e901ca429a045c08b1306165408289ff033a266c19486b711221d0c09e8081006a28046eb83590aae3f32045c10513fe06744cd813d0072275c19486b711221d0c4428ba5111a2a044438acd0102002c354833323420bfc0ed835901162ffa0cec10513fe00e44eb808122ae27dc1d88fd6827b002c354810513fe00e44eb80351402280c040836f05fe0c6435b8887159a12e44488743111e32d45db82e111c20cc4199899b130606f406a8c330afe1be421f8ec912ca0e92050c31318ee3f72040c0c9020a27fc01c89d700161aa426c84ba807300d4500813d03fe028401c8035140204f4695800b16fa157c1328ee8807300d4500813d1a5609bc2958e2103fe27dc296800b0d5204144ff88e1033a280c5be80391f9a16bc1b582650e4a0bfc0ed81f90346006c18c899b0cb6162435a908313f2221c4468885111e10cc59b8b0715022e9465a866d0b36236c4f389330101067601a8a01027a07fc050413d806a2804005813d01e20dbc6208b7d15d6028209ec035140213441e2813d170a27dc3028a75042104f6268823707c616c495f4035833a27e400586d920c6247c1f786a9020a27fc47080350c86196415589fd0e4e0e2c35a8713110e2234442888f112214e40d78d7915f2336c5408ba5196a1d0c4f383590dc222249898080806b002c01a89b10db2418c48f810513fe04f41c5851b0a7230cc1e5413d80161b648318105027a1c9c657413d801600d44d886d920c6247c08289ff027a275c15f895b07121c5c29c856d186618ec33542bf80161b648318097057e14e434f89e7001606741718885174a1aa449842e587262ef209ec13d05ca004a09ec3ef020a27fc35b888f196a221c57c8acd00161aa45db80350db2418c48f88e10712160c38b859113ee163c29c8f3b1b3202b470b8c33027a0f72172c00b0d5204144ff83ef0d6e221c56684b9111e32d44428ba515f22edc33f819d13f21b64831845b05ca279c53485390aee2eec4158e2b17963cec1ed42e580161b64831856714d1028e34f8a68806b002c36c90630146206c05182e1020a27fc1f7800b0d6e221c57c8f610c0a00d44e2835f167e223c65a8885174a223454086d920c6377c70b87410d0629a215fc00b0db207f6534906281470d7c00583ef020a27fc57486b7110e2be47b0827b11221d0c4478cb5111a2a0436c9063123e1b4447086430cd2196415589f913fa06143069313014642f427184dd06861f341c0892c810315dc26d845f123900d600586d920c61aec48f400b820a27fc04089b1001632c4500400b820a27fc04089b1063e002c1c78887110a2cdc59f8abf048206744fc8d0f253e19743d685c913f607f42c8803505b607843ac908704b900d6005810513fe02044d8838f110a07f44708abf048206744fc929f063e34544fd8d0f0cba223454082bf0fbe0b7401a89c4857f23841da85470e5109d63aa82dd093907f608289ff033a27e42e4800b010226c41c78885157e090494f8d0f0b4e1dd44478cb5174a221c59f8b370db2238413a87010dfa32342db82bd03fa0f444f387a71cb50af618f82db03c2318c8438e17010e0a76221886884eb04144ff819d13f21724005808113620e3c4428abf04824a7c687865d110e0c7c2a28275000a002467a82bb096509d600586f3126604144ff819d13f2172404089b1071e221455f8241253e343c2d3879b0cba22443a1888d1502221c59f8b37063e23840f181fd125a1bfc39b821283fb082404089b1071e221455f8105001606744fc929f1a1e) (ReplayFast.packedGroup 6 0x27c000858f0db2032c00586d50c0a18846988d57113a2afc08f8b870499047e2c780cb014a1644380815506f617dc1ab40f9813e00042c780570b22408c8dd81451e2e15ac2068fc901f200fc2ff865b084e045624c848481f32c2407bc349018d027e2c180570002027c065800b0a7e1b643918db5118e0b4445a409f8196002c29f85df00ae1b54000809f1fee0ce457b8d9117660d7c44e8c85157e467c1cc8168813f032c00580010bbe224c02b86d5013e13d40a68b891de203ec07b88b1115e1dfc57c8bb3132625ec28889aa81ef177c5c480cb001614fc000889302ee364204fc0cb001614fc00085df1126015c36a809f066a161c7ee80fb11fe004417f836d1f9218bc1f184d1089e02ac37e87010c860dec350887b054e082a055c8b1116a02865d68cb51ff241ea04fc0570196002c29f80010bbe224c36a84e91b22326c0b440578b02162400580cb000e015c36c8d57114e32d444e88a30f7e000404f85d91126306c05080a50fba2afc2748dc106be08dc08f917b140d028600085d9112613d407f85d900022bdc1c28383060e101c007409f8196002c36a85890a7e064202bc6d9000243ec391821d0c95014600586d51142007c4f4899913862f544f740078b120242000c53700a200c4003809f019602ac07c8001022a26b2000c0f901ee015c2c88001066a02842c190c6822b00c400389db036e236409b800a81f3162402b40f780ae162419d80570b2200047ee80c18b1e4a0a055c0510062027c06580570002001c4cb88d90a6e002c80980ab135a0c6c7b9889d157e1f7408f908b0b062762055c051013e015c0008537015643ec98040ab867e00c204fc0510062001c29b800b0da600041c3808f13be030445487430156135404f89ad0362058c3ed409f800e265c545835f13b2027c90b40ab8a6e014401880ab0183001c00586d317661b7c0b189ac81570144018800713aa14dc04789df0016229c65a8f7b1381023e1c382eb0181015e0288031000e2772028c08f13ba02ac04780f7019e019c214802b0a6e002c02880c5019624cc37e8a1113da3eac02b4051811e02ac29b858d00a21c641c38711108217bc6e1405180a2032a07bc5371a8600ac06789df1b2e26e44b5902e811f02ac2c185890b2203e401580cf000214dc005811506f60e1c09280cb126603dc298808f01f6458c7ee864506760a7a08ac0cf000200ac29b800b1a8e032c49980f7022a04d4187833b0266437a09ac0010a6e0824113809704d212dc188833b02f204ce322829e822b002c07b86d5003e03ec18883170676082486f8bdf053d03e629b80ab0b2216242c180010c860454113812501f20c5a092c0cf000214dc6a1800b06f60e1c06589330e0603dc45888b3011e2eb466d916320aa484c7d5842c822b0e0c1dd40f98bfa0f1a07bc9ef13d227540b589c2815703dc2c180aa81ef033c00080ab0b1203e42f581148157000407b802b019e14dc005842901560314065853f23f622c445a8817196a032c005853f026637f2055c537015503e6015800101ee14dc2c482f50b22163c02186c3022e1bb46e58373151a03e4063834906960c5c7f18602822b033c29b8605024a045437180210d4a3a8c2fb8f28822b045446785890d860bd208ac537026a02ae08a80ab019504d606780670852000429b800b05c6032c29f91fb0316286a092c0cf000214dc36486e5024a051c0218d3d207a0d5415890fe824b1c6406585370b1202ae02889dc808716442c78a3a800314dc19c8ea5024a033c01581fb01560b8c00088cf06461afc09a828d19ae013c1168c410de201c4021895e845b0dc456a895e826b04940fd80ab05c614dc4998001119e0c8c35f822d019600ac0678ea5067213f409a858305f504d609a90d9061a42d416b8a4f12bd0c8e09281fb01560b8c11685370002032c01580cf0672363417a893305f603ec067800b171e0c8c1bd830f04120cbc0bc89ee865f1b545af8645003e270a191c6d5231a14c438342fb80161b5419c8c05062208241bd918d1162205c2b48c21171d0bd62c8858f022e48ac8ff42e38e32233c062422d8156276c092802b135a033c4ef81fb067214dc00580cb0daa404c32286fd116222cc45b8c5119b61d0c4e085bb045a2fa458782090c0a275418786f102260dec1ac8b4c81570ce429b800b0b1202ac10f904515e23c441bd80fb019614c402889d4824b0ce409282e305ea43ec2c5870c85eb00c400382e30a6e04944ec88d900161b4c19c80c113b6032c809813705ea4a9c36f8f3b06c60e4c17b88b1116a2eb465a8579037a25fc17d8d4324250bde779804085eb228c44e88a7175a2afc65a87010af20dec0de831112fe03ec61581b0826f1b4c1af8bb31922321444e864f03762afc09b83990e010b8e0188007024a27644ef86070a6e002c36983390db6228c5d68c5105c61c8c7d981f085c700c40038339070e0c4407d904513b63c441048ea50a6e002c2dd864314d21a7c7fc89d4824b00c40038d448003002c06586d5019e00ac0008595051a24cc8fd89dd1162205c00586d500ae15a2000c9dd0196002c29f80cf00ce00ac36a8a110dfa22c445a8817196a15a4000813309f21752028c4b5000e00c42c080cf0056002c00084eb024a262429f8fc7001500060038031019e019c01586b10016))))) (q (q (q (ReplayFast.packedGroup 6 0x7e0078573006200cc21480cb233e22742644019801e15cc01880330196000400e83390bfe00641bd801f11262bdc027802f15e2467c44e805721024224927405780320dec0008339001e007c57b8033019600742ff8893009e00bc578919f108e30140eb857300623cbc0ab815f069216140d7809119d6076c2cd8a06805f0c34008825724f9007e2f185e50bba058200ccea50672003c2b98031000200748228ca30622082c0af8585078233748e7802f0021003e00f8387001e0ce47528f9106220064105903d005701c40b98b528033002c00c8031003e0e1c0078339062203ec7c8858f013e489494180a514ee0d6436986df114602844534019803e0e1c007904500021c6427280c4801f007c1c380010056006402b87191a8e210469584e5090617bc1b8887d001d015e00c802b003e0e1c4ba80570302019c7828b09207a0d5c15782270b12082a02bc38714aa29dc0ba903d062e0abc113858904d90066015801f011e000413089750b22163402b806714ee094c0ba801880cf06041bc4057803e0e1c7828051161100ae02b85910002007c02b858f00560e1c08a85890b0646ec6188d1909a22a3c80682271942011202bc01f070e000402b80670156045c1de8fa0815702ac9128011077a4402055c3571e4e082c696825e80cf007c000802b070e2c24188833b186203fc68c84d10d860ef443a871101d2370a02bc01f011e0e1c2c68057062e08846ad902702e6094c00c4057803e00ac0478387000201447888f05067630c402b8d190235015e7a581a914d101460ea80f51ab500ae1c380010e32351c42082e309ca16f43378dc31dfe34fc142401f8016000406586d500ae00c4067802b015603e402885890b16019c0798c8313da039c08a801f01f6047c73d81331e461bc2099c0f900ae00c4015800100a2320c07380ab0b16002c067858900ce032c07989ed022a13a458e88b70e860d64536411f8002133426880c7001a16a436186f106920c4208ac4fb1115039e02b8031000214b40798933019e01442c480670156162c00580cb0daa27b42548b1d115e1f84284814912b206fc073833b2506038c27d814081cf015c01880cf00560004028858900ce03cc4f68d2b04de032c00584e901cd03ce00080ab00a2162c2c484f5022e2a5427882851d05039e29f84a90daa2c7445a87bb0a0a142465a88b10efe007c72985790aee05946d0843916520d0a028c0f90156015c01880cf0016032c36a800101e613d427d8933022a139402886e71a56099485a835506f605248c688af116a1f8465a8509095241ea028c00100ae00c405580f901e613d408a858f00a2310437880e70b521342028c00101e613d402b8031015603e408a858f081a139435f86c309f6013c2b58933019e032c84d811f1fba03ec008803f241a01445f6801309a2190c213844d0909047e01580cf1d4a08b208ac0010056033c2c9819d035e0dcc8a640f381f2015c018800101560454079811f0b260674886411f8002045402b8031015603e400580cb0daa163c09984cd01c6047a099c52b201a063208fc0010b1e3a94079802b019e133426580e7241a310494c8c0506b20dec1a38209231a444c45888b50c86314465a85bb159227ac6e38986822b015c01880ab01f2000401580cf0016032c36a82050bd6224c274811f0b1e045417a8d2b099a032473d80e7241a2fb4620929906b20dec8c688b1116a22dc3df8cb50e862b243d58c2d1332371c4bc411f800200ac2c983bd145e0674265411586e218a413282950ee20b6207cc0570062033c00080ab0b06160400580cb0daa292449980f923f6357411740f980ae16042c1800b01961b544998031019e019c06780cb23f622cc66d8adb143502ae2c6800100ae00c4067800b01961b5405580f3126604544588c510b2200c40678067084902ae065800b0a7e075c02b80310196002c36a80cf022a02ac2c8811f01f22682055c8b319b61644055411f86e60d2481e8316822b16448fd40f98b22015c018802b019e002c06586d523f622cc45b8cdb0e8602ac1ac81d906ae0dec4db8d87063637746cb40ab80020984108409f8b1e47f202bc0570db2002c06586d50002027c055846f0e4636d42bd81bd01f217042bc883d107620e45d68af9157e30ac5d9918d01f62e7c60640f98002015c04f86d90c4602ae04f80cb0016000405584090a7e002c04890cf10762f22055c09f00ae1b64000858f01f216440558ca1022a3b042268ffd0ad6103408f834f06a209a49129298823f0e141c18132822b02ac00080f90db216442c78057022a1df426580ff145e113c2248385070615ac2068132822b1b6407c80ab1942000408f85910b1e027c02b84f509f615ac206804f026a134473d8c3117da0d541c280130c0217f408a4135800213ec27a80750b1e113c22484c5026a031c09b83390d8a1b0c15641379fba0c4469485e512be0d3434a8602826b004401f8bed0267196c092c485002502ae00080f90db2047c2c8858f0196015c00586d5024a029409988fb026a13ec027813709a214d40ba8181018e0d4407d837b01561c0209bc0010b1e039c90680771fba099416985e504aa096209ac00111f6163c19c86c50d8635fc24d828b12ea09941aa80c309a104ce2c7809f07cd0496000858f00ae1b647fe824c823f) (q (ReplayFast.packedGroup 6 0x1441888331062e0864074823f01120364142869f0446046c2b640e99e6e35bc70640d9870e0c4418b821f0632014401980e514d203640488d5711462cac35b80a481b3036450b4069870e0c5c028803301d218e407a81d500d20d5c0d28a690d2221d207ac05101d218e479b8605070e0c4418b803301ca1bcc022820b044e35bc0a4865f069e29a47b183590a721a7c17c8fc920ea38cc4ee8509105e1eec40b88a70dba43e2074c387062e075c11385c70b16173c0748a69210a11d405586410d4101461c38051062e03fc6ad8a55055e03d40288387062e03fc6ad8a55055e35bc1368281023e29dc18883190412046208fc387062e03d40448585129a004c3328a69023711d435040ff80020e1c1ac805106220c6407f8a1e8233087c12980ab0026190c241848109e6000450e86b7111a2a048b38a10822b294453440f58b02089a028c3870066014407a834e80a301441c3803300e20acc53487c714a103fe50e804515fd01c6105826d00e240f2028c387006603e4133805081f3451c03440f394ee4c0c2fa40518002287c0798a6910ea014408c8a4300250146019838700a23c4418c80a50d6e22145d289ed01f600cc7fc80e481e70004019838700a23c4418c80fb01ca011429c81a90d3e046c19980f313e226ec5d988a3175a24fa079c03301ca011435b8885174a24fc65889ae80d30d3c2f88356808b01145e0803322f101160349063008a0aac1c585910b1e056463940d98002190c5148311062e0c645d340458b1e000402280d90a7201a400586d30b2228a483186a91f5e1a7c4f986b3110a2e9426f80fb018e0e1c53b831105f21b02022c00101b214e4034800b0da6011451490630d520524079869f04d2180c20f86b32246141a079c00100d2002c3698a2901b227cc07985390d523fca079c0d9034a15b42c8806901f603640229063012e11ec23a85890c060d34388800106220c5c1138089047e1a8439340d980d207f2022c06920c6011430e80d8808b01a4831804501b30e1c055c001240d011600086211a6201a400586d30c0a16445149063070e29a42c48045018a405405586b3066e22141888ba501f60362022c001145204bc7e48a7714aa18cc0b8826905fe089c199804481cf1954090886c81b33fe44f9406980d2163c07c40b180023b1a034c58f00d20d441aa826b04ca29ec06780b101e5033e0d581a70a3e092406340b1800200cc034835504ca09ac53d908106a20ac435486d1020a2e2c06c89e5141e19fc3598ccb110e223c1ea83d7159a2be465a84bb1e76032406381a70026116c21791e7179501a600080e7006602c436880691f9210ac2c889410042113c39080d90b12174a034c591019e026c0348bed002606ac0d48152819f02c436880e7019e0d643558067004203fc13280c90c06031c217914708e1033e01980b10da2041490d8001006602c4368810501ce140c7e4842b0b220ca41958941040226442279283019e0362058c001145202c4195831f131e26f42c881150b4502c60008a290d5202c47e4842b20ca16444f1851f01e62edc0d48f788163039c5f68591022a031c0be86c11ec60d1c1c280b0822b164401f80f281cf17ec07340ff8066041473289be81cf147c000803301fe190c3548539090616444a0908108aa0d5c1a8826906b217343e88eff018e032407386d113ca36145ba8bb681ff3c9c15c84470a3d03ce2c780f301f316440af40f38b2200042c78a2908e210bc582851f0a7230cc4c782cf01c6039e00089e3145227cc06483e481a70c7c73240cf8002418c2ed858f018e1c840bf8d310d39032e0008a2913e645bc40f84da818b09a41c191e881570004514898f00663b9461940a580022872050d11f08a63f24164408f86220c5c18c82091a29015e01780c702be05640098383062e08942b88f8e806328b44c884f71bce31c4089847f078200bc07180c71d5205642b8402f83ae427c18b401f87ee12a45b5401d8066039200cc1bb12c100464ce89850a22271a007c1d11a250006000800f0066007406580110b1e05b42c485910b06148c2909081046a057c01882650e463c9c5f686d106aa36d41bd801306b23f2438f8b05181a371c74e4011801e00042b9801f066a0cec02b8c3100223c9c84091308023003c2b98031000200bc00f833b066a015c6188145014a00cc00c84290196004418b81d702be162c1de8227099e0aa415b86c30d8a2f4c0c84057803e0cd40078573006200bc19d8429000200cc065837b0706023c73d814500ad023e2b98031085200cc06583bf00af029402b402f803e0cd40078573006210a40008033019616041f0802f06f6467c4db889d176500be2c2858702be082c5288786803f00640078001003e13d457b8af320d63e8426788e3210200bc04783c10b8a04fc23f8a3b02c238dc4b18e56811f0004007801d239e3c2c1c191e2805f161c2c08a48803f00040078019003e161c2c08585028e374c906802f0d92023c26191c2811f003c00085870b0a057c00c857300661344290852521020dac391862f1a3649840c7402f8b0200cc2b980310196177c0698daa803f003c2b98031014a10a401980cb003e16342c5815f005e0dec02bce6d099100be91e820a803f006400785730062000400e8147003e0dec18781d70b264164449840902c1) (ReplayFast.packedGroup 6 0xa446541af804e23120d4c07506d50676014887283270ccc30d4191a16202920c7c36f00890636374804483170c7c0b941898a2e002a0b9c9ab02e626bc0c4818a82e724ec0b9832b12f641fc49d820906320cac4bd811315e230d41bd818d07da2aea0c6c93b0436044c279911b0b9a1acc90d8ac1001505ce49d832b02e625ea0c5c31909aa36540c589b516d2135449d8319157e2e940c68f5f09bd063649d83190d5224ac019921b175e1c020c5c4d50d6634dc44280fb157e2e9418a8bbb06f61aa44958b711cc1062649d8209043e30d44d583f7157505fe28f800a82f31acc1fb8885174a291c72d864f0ca21a9a0bbc8270b020f04386417589e611cc205417382260cdc18941718b0a161c08b416d808a2894563811e82d706f4195857d11a60eaa000c0010b5505a6000828e82cb000449e416380024b620b0c00124a9054e0008ce4829b00048ef4147800246020a2c001202105060008344827700044d24137800223d209ac0010e4904ce0008a22825f0004390411f800228a208dc0010e4d046600089ce81f3000427f40e5800227c206dc00113c1036600089ba819f00044c6409b80022852044c0010bcd01ee0008a0a80cf00042f64055800201140218a2900aa01ec082853f001614e40678591013622f4397809b117a40cc0338088819f06242c89033117a147c21592bb1f92022658282b115ce033c009407b8002278402181050cfe01ec12086fd0e02065c1bd8089010a02dc32e87af10d6194c06c8061086e097406d835924aa4ab434985830016331425180fe81b7000447a86df190a228c44e88a7037a205c65a898d105641fc34984b9134a26ec936875081b30004380837b022a23d41a183610dbe321445188a7037a0e643c48cb5131a044c83f8693062e26944dd8209036502260008d0f0b12285203dc00113c2045447a867f115e22d457c8cb517661b6c36f8c150aee0d84220861701b616542b14055800228a44f08043020a23d4022867f13e224f4250811500aa002c044836100f610dc1a18589142a392405b88b1115e1fcc40b8af903ca302205bc241032e138a044c4a10dbe3214451889d037a06d440b8bad157e1a3c25d84df1cb2065c1f5407b800223d492a836125760dec3808ed9116222d440b8cb5181220ac2bb840f08be0b9202ac4a10086041433f807b04821c0402a87d5113a20e463686de80ab0004021810500f6128447a82990b06282a021c583047a162402180b701b21bcc7198033008a039433f80f900aa022207cc02911b2208c46e405580aa364c4ea811913b1015602a8da90a7a296c3598afd1996221c447836306c20f5c4868cb501bf0b946694055996230cc486883b110e15e42bb86b7073a1b7c451889d00aa205c3ee8769225a14145ce882b075e2d6206cc001141628544f8893d13c230dc4e740c38a0a14340c99042816f163c05b40898112285a05bc001016e00cc0728583047a162402180c3008a036451489f124aa1b7c4518bad00da273a06cc6b3110a2e9405b803301ca160c11e85890086030c0228089196226bc03689aa816f00cc0728583047a162402180c3008a19fc05b80f901b20b241ac8afd0113447404440d98066039411e858300861624061867f016e03e417084b5008a036408d88dd13d22604359832b037a30cc57e888d111e4ae42a0853d06c60d845408b31196a0f741a1857f0eda138c17280df082604c208dc4a90a7630cc464898502331acc07f88870cc6433a07cc001008a28a44f8893d01f226340de8591190a02341988c4a81f3000416489cf06b2358c03640b7800200cc07280c3096a011405b8a29141627c449e89a5000223d407c8591015903e625480ff01ea04541a18b2901f20fe40358821175a1f8441e85092632052a07cc3dd0fce12a43ca8715041a0b141ec80f90b3a40042a6411586c604ea07fc611219e23dc41d8e6881f31e541ee82e50fce15dc1ec81d3107903d679d8a371ce503a649f84a90172393435787bb0a1101a61fc8069150902de3598887166e2e544478cb5110a2e944468a81160e1f8401980e5018601140748a0d13e63b944d38579095201ac5508ff9263215dc19481bb0a0a14241fc80b708721d7a074c04515fa0d642c8808d0aae0c0a050c08d0141030e0008045142a23a450b8a0513d614ec6588c33136a261c061899f0652337c64986110cc5030e0008a15187e0b22050c96d1d4e133a021c0430cb229a4062869e80870004050823d0b06011432c803301ca010c04b859101d21c5c29c8269069e180c1ac858f083e10cc7d7807519420524061820306020c64285882f0f762cac45386b50dbe28a2074c38d0087196434f87170086401c00085890142160c32c847908e617b430186a10502289a021c69f0cb21c5c2c484f30612010a06ccee52401028669885910b1e17dc0aa91c8811327cc40f806a80e30284892406982621952028c001006603944f884a9127a0114282402b80a20e1c019802b012601a418b8221055e08941a783570b2605cc00d40698056025c02883870066011425b82af05663c4453483190a7201a408980a512a24802034c02b0066025c1c384b705660452015c033070e00ac03481d901f101a61058071074100ae028838700660c5c034821f0432082c04482530b2600ac00d4089870e))) (q (ReplayFast.packedGroup 6 0x1bc42d4832309a1011e1b780468147028c13340898de2310431480f106060bfc1989344808f029402780470266046405d80cf0c6a163c0448d2b2096162409d8b8d013502263788c41170e03c42684047823202ec06786310c3e041437881bd045e34ac36a853f209615e409d883d1072011c3bf8abf025a1c04064837b0b5d01ce2c790230605013e18c804f011214ac192928f00e6069c0948219011901ce18c804f064a4a3c03988f30433163c0c84073870e01ca0fbc65b210501ce0278325251e0224295807306de07dc0fcc31f0ddd069e07c84cc82ef0ca44d44089809e0c6471080bb05fe0bf4078807703f24a3a027c1770632092c067832702760c64044804f01f60c4c10c83068113091406783271fee04ea027c119061a00743188133065e04ec8a98d2b009e03bc894803709a2039404d83c509523a7a027c30d065e04ec3188319009e069c88b830101124c6c18341a7865e04ec00e811901ca12a40d382091ffe05120d3c3190252454c6958313061e069c82c80f912d904a610c8128865f0c9c067832581de0c02186c30d045e0dbc18c82ff0dde1bc4191c0f1063f2cd409a430d86320c0407880ef019e0c9c09d91531a560dbc0fb890b05fa31041718f230126006a183c08d0b1e0292180c31904950bee3238ab483330664493413d93961bcc47681350cfe04f217cc6eb21261bb2149ca1b0d7a1b1c447418f845e1bcc09a86ef06b20a4c29c87010d56063c0c5800d119e3fa2149c6eb0dde0a4c0c48249151a442a17bc22503110bd62f0867885d7029c08f42e3a152023216cc5910b1e248a16bc58f0b22057a169d2a7146e3d0a168cebf042100f637e803d0aed0b3e02180a4859319146df42b982ae002a15bc18b01490ad618e80ce8567057c12442ad866630ea000c00124750aa608b887f0d3e13ca00fc1650232007c07242a78a0a3a342bc429f98e248a46f3428f8b0e0a3c158825924de255c0bf429ba12e1bb4116909a851b18d41b782ff05fa4c0c1464245848a172a111c71b064a088c6574299957e1a3c05b42958d5a1aac29f8e5f0df90a3e2c2815e851b0d54158800e8127024c007809c84db0dbc7ef8b1526060bfc1818331197509661158221002507ce04a858d21ee162c110815f0b6505de1b780ba829b06ec0da870481fb28c408985d08153036418c831b02ee04ea03ac0a9002205cc00e80a5143627b4254853b029a07cc4468885111e01d45408ba5166232d418c83311ff201ac7298a070c1618241369159142226240ca8d2507f203f20f9c0a503221af20a6c0a506661acc03ac01d110a2e9439a8ff8802305340b98011071a01d40f982b31fbd07ce03a80a3071a435438b853904ba029494786bd111e32d45e440a3871a16442c78117062e0abc7ef4011829a02a40b9801100eb463c08d8e7080231a7c302801d04ce029405186430cee120423b847d051a0a3c27684f301f6004469592bf0de211641ac83df098e164c4b8896711221d0c12c401193960294302807506ea4afc0f984c512ce0c0c443888d111e076c59b8b0715022cc465a85010b7200448ac859d081e15fa147c0a50d66221c4478acd196a27744e58a6f0cfa2d72146c481022613ca0f9c3310de233ac17f837703e607e4695845084db262459789a084cf1a7c2c78591022e0e1c4aa414d808609ac13340a9870e1624052826d02e616242c0814d0152439400e803711760c644f686bd111e32d429d8bc8829b175c05490e50b6a16343798e33003a2774359888f196a22145d288870fc22b340a684bb019222b4199828d13da14ec532893f00d63dec5bd90371c5606d4081428d93de29944c540378b1a162c199928315e200da136c5890b02099a054d1151e061c5c82b80a884cf024450f410388be12a41ff87ed0fe220043bc81031c9a36dc2834173936e16244db80d902e61ad44428ba5136a00744d5806d135e027c4db8043137236444d980d902e61ad44428ba5003a26d44d5806d135e221c5668a6f135a2344446823319b6223c65a80190c92191c24a826d07da124420d82670a7213bc27b8ac884cf12543bd8267188606d45f3860b004507062a887e503821664340857685170ff43f687f10e524c540904281837a0faa136c4f3167614e44d58bfb12f505ce0b980d884d71c6c3dc8324803312546ea868b058609ac1fa82670a82169c3a5857f003206f4758863e84d7125413b8dd5083610547588df084cf12542be8ddf0031042e085801284bf010c4db40378b0200da12ece6f056a1a4a100c5450401016e02e805a80a71b4c02941e58a7607920ebc04503ad000e16d800284b3064453640c38d5a030a12bc585074d0956281853484a7140c2b8401b8a06006a126c5030ad5002e28e800a84931464005415f82be002a11ec521001508de292800a846b14a4005415782ae002a0aec15d001508be291800a845b149c005422b8ac2002a112c42f001508862ae800a843b10c400542178856002a108c6d9008a35aa106c6d9008a3272102c6d9008a2eca101c0250f850806322885283fb1b4c331405b80b608aa0fdc009053507963698ad283af2aa408f40038006085a061c6ab0185010636a8040804f009c1a941d58b42246a0e9c6d505ed05a6022816883a3011444a40338066167a0dfc6d50aa906de01483cc8367) (q (ReplayFast.packedGroup 6 0xd629f801b01b2046427281350daa1354067831d037a162404f858f0b22026c0568859197e06f429f861f09ca1b5400d81970e021bf40df85a706f6190c3ba8615062e0c44084909b0dce0504121823f0d42121c226857d09a220f40648d548043007c00686d50006006c0c5802109ee14bc27286b5110a2afc2c88701006a0dec37385648043006c0c5801f09ca04d430f800d0daa000c35b8885111e2afc65a80210e020dec04f831706220504121823f0079007e052801b03162b84001801f09ee008400686d50e020dec6f38a3101fa44fa00fc0210036062c00686d500061adc4428abf0e020dec00f80751cf60694129845b1396006c0c586b7111e2cc472986d5110a2afc0cb8cb51bbe26dc02b86d50036062c35b8885157e1c041bd84cd009e139c1888317043e050203ac35703b20a14105809704a5007e001801b001a008436a818b0d6e221455f870106f6223c5988e53032e32d404a89b70246272c6ef801f009e015e695857904de0532027c6d50036062c35b8885157e281c8fd88910e86223c65a8887166e1b647b584d1078a035c043401f9cf6007c1ab81d9041500be04a858b07060e1408b90e309e5008629f800c803f39ec04b8383056243dc09f83731dd613ca006c003003608bc00f822b04b200845108003003608bc00f822b04b2008400680a4804308bc2728269026a07dc30f82172139003600d8003045e007c29c800d0d66223c65a857922b23aac07680c900ea0d64069400d8036000c117801f0442008426684d109ce3b0400682b9026a2cd479e80568043000c11780211bc203b403a909b07be038c2c6829e8043006c117801f0a72062c35b8885157e1c041bd8259044239ec050800b0996139c0f99109005e0f0c000401f834e09240c484f71cf6098a001c01b003e08bc0018021137e04144e989f515b222145d280f8804334ac11786d50042046407284a90b1242d404d837b176100861178d2b06e2006c0c58ae115da0dec2b240039442029400f822f0daa34ac1b8826f003612d40c586b715c2221c447897315da2cfc3f08cb50df60dec010811d06a20524284850b0d5a12c425484af08d22aac4d789c313d201046ef80030e5100860c58ae115da0dec36a89730df61adc4478cb5110e1f8404484a90125007e010801b009e187c378835921360dcc09c807d0232041406c80e500f61b5408580c909a20f142c4809b00da007c41082e915ad042e07284a90daa059400d80d90232162404d806d17623924162801f10420dfc1be81cb07a22cfc18d8c2c80fb04e4126818b0d6e22145d2807d13a627d407cc06d12ed01f60c586b7110a2afc09c86d515da25cc1bd86430b22163c03e84cd09a203e4760844d22261624134834b081a031c242810a80fb164407180f900fa39ec61e8eeb099606b4760844d22261624134840d024904e610b82d70015013e0528a21003600847b586d9009e13441e285a90de2426c21b8156809f006c027813901da01d41ac811d0192062c35b8885157e2bb436a89730df617e40be41398036062c35b8885157e013c576837b11221d0c4478cb5174a221c59b80211ed61b6407c8e7b09960f141a8909b06e610dc72b8eeb041647cc09c815281af16640f4813c809f00840278b3500ea426c06b84cd09a203e476080a11e7a11340c4834902ba057c5288dc30b1a063c32080670d41063e19b8ca281af013c03a909b086e0d640108f6b00361b6406b83c502af062c35b88910e86223c65a8887166e281c09cc59d0b3209ec09e89b681af035c08e80c903161adc4468a81110a132c88081390bf2467c1bd83150412055c0bec6b7110a2afc06989ed1a66272c0bc8a1082af45ac37d85ba81af03e473d80a10995013e0ab80a109a2132c07680f8804304d4150801b05f21394052818b0d6e013c442822f1a56008455f8aed050e1caa027c135001a134406486ef06b2139402782a10036062c35b80d3110a2afc06b89730bf246d206bc01b03161adc4428abf026a0034268804f099604e488082a1109a063a027c0d70a5634ac07c81350036426c17c8287009e39ec1aa40d781f204d400d84cd09961bac06b8a4502fa0fca0d7c09b0353162405240d38d56034c4db41a79d86062206bcd3d01ad04b60e481ae8147122c29e857c80370dbc00d40a18016382c124409d89521b54576854f1f29024e7c98508811304a483d407580ea04d43774075966a1bc2023c1f91709006e05d8047003602242c881ff0146163c07c80a0808f02ec00d8fc1011204d4695804700ea0c0c141809d0cc219b40fb407583fe14ac07c804fa01a133a023c6a30037011c04481ff003618c469582e100ea412c10c401b817602240ff852b201a013c044804703fe34ac35e8885157e14b4117801b099e0c0c07c81f50352024c096830303ea06a42d780930b1648941bd838321c613cc29c8aed1c11006e044822f034e1314296822f04c2157c04682fd078213b427882850612006c1a841a7809e011c35e888f196a2f24094c53b0a7e27d2044c1291cee02220a9c9c713d201b45024129808e013c09486310c6a1bc405d86bd111e32d40a985a909a2406c3028539034e08664e585131435069e06486bd111e2cc405d833119d60b8c0ed83c117fe13cc4c28db92569054e2d48152825b006c2c941298dde) (ReplayFast.packedGroup 6 0x223c5988885157e22345408cdb165627644ed89ad01c2383c994887716f20fb40118b3d261e1c0c355837f024a00f2011c5390a92152c27980fb022625fc0de8bd10256213c011837d0751011e35a8887166e2e544488743111e32d44428abf111a2a0459f89df1412284c4dc8877008e135401c8b3d1c2e4c3c15e86ab178a421c20288690f3a3dc41094039957a2cfc5668b370a9205143558bc514e200e4843839310d21fb41398598828b2af459f8acd166e0aec37f929f0eb61d440f1932b1b321d4a023c9df0d6a221455f888d150225ac4f7930f25b6011a09fc0030542006409480eb03161ad44438b37172a221455f81351cd6391c09f8645140a043c36a8122827f0a8409480031cd6006409a8a0914261f3c091c8cf046a08b484d8d7280df1944327854b0dea1bec15d892d02f61cca023c7cf0d6a223c65a8885174a2afc4438b3f159a2cdc4b589ef230a2eec70b8d9900de1aac84382e5008d01be120806e81d704a400c81350542000c07581231cd62b42091c18d0d6622144478abf196a388c09141298b120062049c7031296385c1bf837d091a024a084c019026a0a843598ad1165603ac0c581290d66223466d8e0f110e2b34084888f196a04fc3818e1706fe0df4049413f8d66223466d8e0f110e2b3408488910e86223c65a854b1b2a04f608780390df2213c99041298a920496246894a82471acc44387e1031a03ac120853f014e3bb4103804082132c4446e40eb9ed208d41168e211ae5038646c89d50d6615144778887111a223c4488b2b0dfa1c0c59b8cdb196a1d0c4a5818d06fa383c246818b135a197499480390725011e0a6857c803302943598885157e011c1508019026a042c36a846c808f1acc150801901c246d44468a81142216ec1048047031639bc0c8404782121aac35482a1003246d44438b37172a286c07084d5110a2afc07c8a07111a336c5088a810b76016c55e8b3f159a2cac02389b71c2a03ac45c87ed02460dfc1be86f90e62252a091cb6504e612e2023c13506de4184637804708ae01dc5db80c9121d04261508019110e2cdc5ca8a1b01c2221455f80f9140e49fc056818b021e26da070c2a10032286c4438b37172a223c65a8b2b01f227b45038a110a8a385c10040198b0204d41508003003241840c589dd136e281c35b8885157e221c5668a1b11da048a00cc0030c0a34f4092836f0212115c03b890f0b1a00642c580e0824b27740c586b7140e062c15089b7110a2afc4438acd166e286c2d08123821e044653889ca821f2cdc9948acd1eb609047bf82bb0cba1ccc3a8932a8217425c14d8235160504261b7804681fb128c99540f980062772006c4a30daa1adc2a78c8d110e221452e87e1157e18f46998f5b001903b636a855308ca1412073c3a916360e92037c65d1002169c2508b3719ea203c13a80d7079e01bc1db40e386fa0b0c9898f891d0a1f2a069c443181101fe0e58212807b1ad44438b3f166e138c08883d118c600f47ea400d8242003403f40ad8006006e1bd801a812b2cdc566880f119a2a5a049c4e3011f213c48486888117128c6cc401b8d2609b200cc15b26063c8a001c0030b06029400185831396006c0c5808b01261adc4468cdb111e32d4119801d1422023c3b2801918be190c40d408fa12a286a045c003250e006c001818b0d6e221455f85830116034c29f86d50036000c0c5809301c613543808241032e343c1bd89cb0b4e1acc3ba85870b0a05c444780ad053e2cc465a810922b22624095857d0826023a045c0d30a7e1b5400d80030316024c045809501c618ac4e486b7110a223c4488abf196a1d0c38082410dfa065c6ef837b0c86160c2c281710622048c14f83170282261c12181b902d60d6c6f640e38b061adc4428ba5025228444f68ce71395035e16d867a81a70254001808b0c56024c00d818b045e1bc41ac909b07c613440648a8303b616142c384350bc2000204ac00300363642049c5810005022e00181350c6d01f60ea865c806b1ca4367808b03d9007e00c8649092a00d417d80a28007000c00f807d0b22445c04984f7012a034c5cb83b90ace24e2069c3bd021d028e0a6857e812b13dc18240938006007c03e801b012901f6052807d003e024c04bc29f078231c2049c0030036007c0498095870e164404f858f06220c5c0a0821b05521a7c6828a688127000c84a801b03160a4a03ec003222e007a03ac1e1010d015e2bc857714f2124c0a6404f8d6e22145d284db07f222443a1888f196a221c59b81c1033206d4559403d86ba242200fc003212a007400f811901ca04cc63481ae806305cc18c831b028a3c4200fc01f0036062c00190950062007c00d818b0006425490186b5110e223c65a8885174a22345408b37212a007425a806b1ff203ec01e8cc1139616244e483f9070e0c5c54783110b22082411385bb066e0704151897c807b286c2c49162806b18245f04031938e3304504402f83762dea00fc01b0316000c84a86b5111e32d4446823319b6007429c896b0a7623744e1801f13d632ac00c401f803a14ec865400d87661412001c00300361b64006801f137e041401882a113a62d3c0de867f111a223c5408cb5014628842c4809f143230cc29c854109e60fb42dc813101cd00862c6802e803f0034001801f004200d42c4858f053d)))) (q (q (ReplayFast.packedGroup 6 0x1adc4438acd01fa2cdc67a841705ba06cc02c409396ba0072040c061003a1adc4438acd217612e441f8b3280c31bcc88b8e328067000c185401b80862772007c01b0b06006c00c800306de0e1c0198a5514ee03cc14684e1001e0abc1cf4041897212ec29d806b1ff240dc5328e2b1e02040a00dc01900060dbc1c3803304d9006600180190036028c056804101b601842c1807a80c3041406c81370cfe02fc36a853f00c222bc45a80930045018625186d50a7e06fc0cb870100461f4c41d8e230af215dc05b839b08c6018404588130a2a0e640404023959a298401140bf8daa14fc537881310322b3455f8a731076065c71185791bbe05340f48a96808302b4051801b000601042c1818b01d5008e56684a309720f3c67a872d0045010600180ad014600640c586b7110a2afc36a853f15da223c65a88870fc22cfc33f81bf017e26b47118c330af201040dd839516461dac07686ad016a0bc2076c509021a105a056c0a3000602b406d84a3020a14fc1b78515102620e425d8c150192372406740ad8146006c00180ad13ca128c2c18a0f14b6274a075c9e509461adc4438acd2159038629f84a30daa221c442888f030e2b343f08abf0faa32d434d84b90a0a065c77983af12d102b607080a3003219fc00180eb0a7e128c36a80ad116222bc45a88170fc232d434d84bb0972141477682910aee0ebc22e819a815b14fc25186d5037e2bb40cb86fd015a0e642ba8469054d02fe29f84a30daa22140c38abf017d03ae07586b281c3028c00c867f00061adc4428abf037e03ac25180e081d7221455f88870fc21b54170853f15da0dec58a814918661fec0d8897e81c314fc05fc0ad0fa902f60a8856c8147006c16b80a3045a04e2051cbed21360d441aa838504ca004c03b8225046a0ae2032c1fb03be019200dc01b0149024e65a8290803728840498019003618ac07c84a30146284405688b1102e2cac25c86b719be0f140c582f5134102b629f86d515da074c0df8b23004620ec4438cc70af1008e2518acd0045028e2c0801a8127006c05185810125028e00189dd1442006400d862b13da16042a28a110146062c8b28a5c81472e141168c33055a2622049c5870b0a05c40af8093056609641c1910e8127042c373828e8037029400d8a2080df021412e82588073129c252888d1502221c59b83430f2a1fac3a78a9703f5006e00d86b280471f8425d819b1dd9006e5038885157e008c0df801b003219fc00189dd09461f3c3ea40238d66281c00189dd110e2b34088806f09aa221455f801b0072000c4ee8a11261e23b44478cb51c2e22345408891110e1c041209031015a13742d3818b136e1e343bb80230576053c0838733017e07a438a83cf010d01be4428abf003600e400180190cfe2774508930f11da223c65a8e17174a221c59f8acd166e1b644f692d509420fec1f48d9900b61aac03789b7009221a456e8101083901be00180190cfe006c01c8887110a2afc4478cb513ba28449878ba525aa27b425083fb07d22b346cc805b01f6385c4488743111a2a0403787030b760dec104826d06660c52037c2e11422006436c86f700de0c64194819121822684116819280df0fec476817b15ba1f2c2d6405b8482203c23180b9050215f201cca070d6603e401c802104b20e0c87b4039803622144438acd0b6a006433f89ed02222afc37e8197048218f42ba40239eae223a00dca070006006433f80230036062c4ee86b711221d0c4478cb5110a2afc4468a81110e151436c805b11da26dc01c8a1080b7062c35b88910e86221c47689b700de284200dca070046000c29c915b13ba1b6400c867f00b6006c17088ed14221acc55e888d110a223c44883ed15022afc598874309e6021437f80fb032226248ac8bc5024e05ec1d280d50f95016e2a585490a72281c37d8a110ca21acc4468a81010a064402d40859cde044c104855a80b71acc448874302f6223c65a8887159a0484406898922b24ae41d2823b15ba05bc4374023a2b614e40104019854204d401181330252026c00c810b0daa14fc5af81188033008c094809b010a000c06d8133026e0a8403d809300321b5425186fd059222c445788b3052a02f4425881718a2235c3f08cdb11822de425f85051c1e016c0e580ed02ce0ecc4804093854214fc00cc019026a048a042c023026600641508645008f162404d402794de0462011c0190b0604a400c81350542000c36c80eb03161ad4443888d110a2cac59b8acd167e336c55f8b95027e011c0118093140a26cc07180a3167a1c0c4a5930f0d560dfc070848d0cba02143988dd9109e009c3ce835b0385028e35a8887159a2cfc07188910e86223466d85490a96042435486ab0df23f1405182c3128a3a1443240a381463ac425c41098a9615244438acd167e038c4488743110a2afc4468cdb0dfe4a7c07080a281c7403c99540e189263e02051caa7109e09dc1ad81ea81271b6400182a1003204a4075818b026a04fc02380230d6a221c59b8b95111e32d44428abf111a336c5958e0f0212135404986b5111a336c7078887166e2e544488743111e32d44428abf0a92152c09e854b0a921ad44468cdb1c1e221c59b8b9511221d0c4478cb5150226d443b8b7900b6038c09080a30fe2125413984d71995008e0c586b5110e2cdc5ca88910e86) (q (ReplayFast.packedGroup 6 0x3fb41bf92ab0e7e039a051c01b012b050c03e40818036184c36e82790b35012600188f905b607841b2804905de166c2ce816f053901d600d860d1925001e00d808100ea001c6ac409380363562045c091219d021e00d8ba5157e12a42a78b1d0d1e250c0cb8574808b006c64940418006006c020807b023e011409980db18ce0462020c01b0006011402089ad13b2278c89589de8083000c00d80610316022c0228041010d022e0c5801b000601140588885157e221c51288f9010e022c00e810f0541022e00d82bb166e128c85d8ccb124a20fc5f840878006006c4de8ced137102062c489b680fb006c1f840458006011402a80a4808b000c0228169135901160c5800300360114030c24f14190116030804100061adc4468233110e2cfc5668b3711f2274484780e30e8e0112020c6b7110e2cdc5bf804080eb162401140618006006c12f89bd11a226fc4d586b71c7a0f54443888d110a223c0c380910c262bfc5668a81157e32d42608e2302de24542c489b48083006c0204059803619449644057803615641cb81951a6d013603183430fd21b3c1ec8074808b006c04a40418d72221c15d801b0d66221c57c8f07166e2bec94a83430e9e105c16e81b31086021a013c0270d6500d6043859904f604b2019c01b0d6e22145d28abf12860b02013c90d110d008e0018a1e8037000c022401984b2005617b824902ba004a007c4a31aed000e00a8583014a000c00c804304d6088a001c0150b060064007817303161adc4438acd003a000c25184b9217603444478cb505223cb459f8023155622145d2888d15022c1c00a8595143629e400d804122e227b40898387062e41fc10489a10b7e309c1d684110515006e00d8a108047003c00c817303161adc4488743111e32d44468a81110e2cfc566801b002a007437982db0006038c85d8a9d05220b9c0138a7900460b0c7e983a3054a16ec1384027802a160c50d4003802a000c6a240238e660944828401b8b02005600a8019059e005403d8019003a000c06d84a3001e05cc099804d00361fd441d8119092a008c2bf401b802a0064007817300360c7406783190006007403d813301b6128c59b8acd265203f453084b9036602940e2838701820c4200dc003003200740078173002a01ec00d813301b61bcc01387a10fa6208441d8855052229e40198035037624b41ae82f3075500d6099801d052200d404d404d8c120f5c67f808a806b007453c81370de600d453485390d3e15dc14b849304a2150c02b40358c8616ec1048f8d05560292019c01d14f20a4409b80e502ca307477a8ff9206e033c07d8493070e0c4418b884f066e082409d81e70461009e00c8003003a003c0b9801500f604cc06d84a3026e2cdc5668b3f265203f40458a6109720f743c283cf0366035c05282ef038a0d641c38a7714aa096c0e6858f0412111200dc019002a000c00d8019002a0b3a00dc01d01b6006c41d9117026603947bd811880470f547ae84951c3e199a00dc01d00f62b3401340158032003c0c58033003605cc00a80230086281a011c01d0d6e221c5668f2d130a128c25c8e25111e32d414890bb140a2a744488743110a2e944468a81160e336c59f8a0900461aac1c3804113d2044c83f8317133a48441048dd90b7e08c41d681dd05da00d2020ca79094612e429d8ff9177638ac34d83eb262a0672011c88d003a221c502888f196a0a447128a0914f222443a18a81004600745668f2d130a128c379880f16724c4c1c3825120fe2572011c887159a128c25c80fd111e32d44428ba50fc227a429d87fb1c561a6c4028504802b006c007818b006600640b9801d0db21adc4438acd011603f454e84a3111e32d44468a81167e42ec1488a6f1c4a12e43c283cf002a01245ff886914f221e44e44015959a128c25c83cf011603f454e87e10d56035c011878b100614f400a401b8006003c0c580330d6e22443a1888f196a2cc44468a810466336c4438b3f166e00640b9801d0de623644ec89db00361ab4719804904d6277c00f804d008224b41ae8a7926260942026c291003901060018019001e05cc3798e3313ba2cfc35680490006006413589df11b2003c03083930099006e00180190036000c01989db001e062c35b88910e86223c65a888d150200640b9801d0de6277c02081bb125a0d742bc8a79262615041284041800600640078173031600cc35b8887111a336c5408885174a223c65a89df13b2007459b823311b2276c994801f008227544ee8b3100b201841c9804d030a0aac53485910c661a7c1ac8ae90b1e422c08b887e80c310dc707909b0c8618ca026c3870e9215442dd82091e220c5c07d811312fe05040de812b0452013202cc887111e32d44ef89d9003a2cdc46c89db2652203c16e8291110e33d44478cb5111a336c59b80590c1212244a2807c80b3223454088870fc20d0c1c98b290d9e15440a585b907661432020c9d913b6007429d8ff9009e03ec2dd8209187100ce007818b0032007400185b500c200cc02c86b7110e22144478acd0fc22e9465a82910082445c4f440598066000c00c800f0db2016438d865f195d0166030818b02e602043348173003a062c35b8887159a03f40458a9d111e32d43f08b370de6024c994834308322ca45ce805921760a4425c8a7903360f3c40d82c680b3) (ReplayFast.packedGroup 6 0x1ec30381651561036e04c8e70800b036c00e800501fa039404d800b026631a408c40fd800a002c06d8099008339c4052400581b6062c020800481b7002c06b80b7023d0316233808281530dec0c94081975201d438240418b0600aa005c00b002a062c05486570149002e00a800b00860ada005c01501ae036415a80d7016e047407e80d702ca039404d810501b204dc0568015008201ec25a811907ee0b4c05283c90c860c6c0b0813b03ca0454062800b116222bc42587bf175a314457c8081177616fc20c83430d5a12b446181c70ede068a005c0db0b220dec00540578246017403f805f00ae05e207ec0fd021b035c05b40fd81ae036400a8041056a0c646f38c7108fe03f412981ab1bb503f66f3831904b20c6c5fb813a81af062c00a40bd808600aa016c3850059008612c802080930154052401b82de2b3402e81230272043c1f4869b0035005600a8049016f160c052405b910e2be40fe8d5680a308dc03b4049802a364400a812f008f160c0114015800a01ec00a8049008212d405280990266011c00e80ad002e229c65a889d0fba229466d88a318a2212c3038599190e39c40b2805118ae10ec1d78da51e29012600282cf002b001402481a9023d002e06582d7027e3c9c1a8807703020054005821d044a02f2024c0b5000a02b40b0810501b201ec09b804902ca03940d780b7116222bc45b8c5115f21d0c96d805b057e19741be86511fa641a205bc16f02d6050405b85a702a63d8478d88a303c2314412383f90eaa035c256810c8093001405a81a9000a01ec020809b014a02b40b080d901fa012445740fd8cfe0414056816f02d603f40a98f611e3604ec45188a903d231443a1805909c61ecc1668c8b1f5a06f41bd907f019d03f608280ad026e02dc29c853f01960b5c124817f046e089403b81631e4d02de30886130c0a05ac0b7930f01ba02dc0a6865d0c860d0c02d82d11152121c3a1819e80b703f495382110725006e00d805a832f006c14c400380060baa0cac00304a905b6001816c8327006c1cb40558006015205bc01b016d045600d811481ff006c07f40e9803603a2028c00300a100ae001802a8157000c055418f8006143a0c6c01b08c5061e00d818680f3006c03c418980060c820c2c01b04fd05f600d8c8482f7006c26441738036080a0b8c01b1f0505be00d8d0e82d7006c120416980364a7a0b3c0030801057600d8afc82b7006c699415780363d6a0a9c01b147d0546001871e829f000c0eb414b800630a20a4c01b1dc5051e00181d0828b006c20b4143800615ba0a0c01b032d04fe00186c0827b000c84741398006470209ac0031d3904be00d8cb0825b000c6c5412b80064a8a094c00303e1049e00d8bb0824b006c9554123800645ba058c0030161047e00181468237000c8c7411780363e7a088c01b1efd043e0019008821b006c7a3410b803628d2084c01b0eb9041e00d873a8207006c347410180362bfa07ec01b1e0d03ee00d880e81f3006c72440f380361f7a076c01b16e103ae00d8b4081cf006c56140e3800623e206ec01b0df9036e00d8700816b000c09740ad8006047a04cc00302350256001898e8127000c4f1408b8006289203fc003142d01860018a2c80bf000c4e8405d800627ca027c0031419013600d86da807b006c36e401f8006269a003c61308050016001801b00c2000c00d8007000a007c50b820d1426010c4a8401f8006006c0028173003a001c02084b5007a1ad4443888d110a223c59b8af919b608cc5408ba5196a2e5402e8a252652008c08d801f1ce21b2c017806b095214ec1fc880f009e0b74707804c80bb00f435a8887166e2e54002801d0116006c00e86b5110e2be44468a8101a2355c00b86df03fa0d644f786330c860aac21185ba807b000c0028043003a1ad4443808b143d00160018007000a303401e8a171426181c049403d8036000c00380050d6a221c59b8b9511221d0c4428abf111a2a0466d8c0d0542010481880590482138c2d3879b00ba4a8c5128b3d1c1e16ec047853922de00f41ae8de700fe375c38f405d80362be47838211122900160038005136a2b8c0018a1700932be410240058006010435a8887166e2be45ca8005145a08144df40058006006c35a8885157e2234540888715f22cdc00289bd0102090404a40058036000c35a8885157e2234540805920622e944438b3f166e19fc06d82410cba017400289f3015a12ac25680490e51017600d86b5110a2afc4468a8100b240c412084e30f66197440888910e86221c59b805d00be0d740dd8c8b0c322f92002c01b0d6a221455f888d1502016481882410cba1dac4488743110e2cfc59b84b5000a07a4843809919320b7475b8b60800b006c35a8885157e223454080592062090432e876b110e2cfc25a8393257202d400280dd06c902d6001801b131e1ad44428abf111a2a0402c90310cba1dac2d3888f110e12d407186ad016a0a24743824681c7006c1c98b37101e0b7406b81d5036e31c421e83ed0ecd036e06d86b5110e2be410840db80361ad44438af9166e02044428abf111a2a04120807c81a3006c3088c92819708f409c40c184b202fe112817e815b006c4078cf505ba000c00d8a2d11f227cc06589430ea9028e00d86b5110a2afc4468a8100b2221c9548b3715f2020444887430146))) (q (q (ReplayFast.packedGroup 6 0x2234540804d02ba33ec069827d02b6040c4128033006a19346c740098016004c3598887166e2e54114867f002a00b400286b3110e2cdc5ca888d15021f8457c8acd110a003c2f98f59004e00c4084836109720134066844302e6018c20c8009029203ec403878d010611ac01f402d8452002c00280130d66221c59b8b950cfe00544478cb5110a2e944468a8115f22b3405f8e33141e28644c889f516a23e1c79d8d9914b62a8406f4013800a015c0a686b5110e2cdc5ca8885157e22345408af9159a0544005812900de00b45fb801308b600ec2518f59009a3abc7c3827d19f6110c0df8343006a055c2714015800a00544bf4057807619fc0058229000a01bc3598887166e2b3457c8b95006200542f98f5901920d64057401593ca276400a89da807f1084061403b85ae0096037802d17da0304009400b801600ac005804300de16441c3858f062202ac01f82aa8017002c012800b000a00ec0a6804480a701bc0cc403b801a002c4d1402580de054c503400b8016181c502802513d21acc446888515022afc01d804b8cfe01bc788838704122f8c055403b8c0e281433f82de80170244005801d008623c45048611002227bc02d86b2806f010c06d40158656028a005c0150122001400580210232184419588c9130207f4359400b802a1ad444280250016009e4f580871431002e00a86b5111a2a044428ba5004a221c59b8b950fc22be425a8229000a009c4fa8a0f132212a4309861100a6153415180f310d601a4092800707ba002c32e87e707b20fdc09840278452028c4f484a90a9e1692012c091004301bc2c8809f0b1e0664188818101ed00560488229000a00345098a0919f6053447880a2801b00140b180cb05ae03c403b835101da08dc0c14005802a00ec0028027001a0204030802100ba153c0128093010a064c086837b1b662d0a012c00500ae008a010c005004e003404080610076022c0878ddb06f60084042810d01ce009403f4021804e020401d80d102fe00dc0e780ee801b0014027800d004e022c08e801d00c2008402e805f027202c444688850206336c5838a81157e008c0ab815b0b4e1d2c3cd8097021a007c09682cb02560854792804a812f08a42c4800d000a009c0b3807f0b762ffc0e3821280bf007400280a0804300740138005011600840b38d6500bd003600a8027000a022c071811b009e015c04980970102128c0308085021a007c35a8ba9059622144488abf0e86055c0df84e312123e2452d837b001a05e402e4085800a009c04080610126029c02e854f010a05b2053c005004e0204030804f1f4e05840a14097800a009c08d80570126025c09c813d1995025e00e803b000a009c0108ddb00fe0dec0a740578076009c0688081006e16440774037800a018408e8071006e015a042c0a902810206015838702ee0aac05540359412284c3098914800b00142c08005004a009c04c803505421acc4438af91156162408d40258076009c0878ddb022600b46ba837b070e13cc09f82a0800b00140138099006a00540124035870e21d465781771b85009601382a1000a332409a4005802a009c04c8097000a0094738802a804b009c08e82a1025214fc05386b30326045406b815d030e268c012837d0722183c0404005804e007404b81290d6622345408189025e096409d80850009002e005803480e701cc002419985b200120c5d1250009062612e80048023002c0084181a0460012046c08d000905fe75e800482f31a4c00241778d2e00120b7d2570009058e8d9800482bf39140024147a23e00120a0d0e50009043e737800481e33f2400240ef915a0012076c0f10009034607780048177002c0f740af85fe0012037c331000900ee1998004804f02f400a803b004e013c08686b5110e22344428acd150202ec02f818900c22afc0b5809300be2e9408e806f004204e402e8123021e170c0818141015d0086002825d004101be0028061023a01ba05dc027014300ec00280ef021a1ad44428abf00c20ccc75e88ad039e39bc02e8ce901d901f64ed81bf00f9009e08e80270cfe00ec05d86b3110e2cdc57c888d160e223c65a816f023a283c4d48177014102ee01d800501de0ccc05d88ad06b216440488c8e8143034447e89e5028e3cec0808109000e0d0c3a4880b0472165c0ef874f199501f61b1807c807700140af806101420cf408e803b06f63504349805682bf028408e8027806e058c013815f13c9058e00281630175009e25180268143028400286b3111a2a04030811d006e01be02b806f00fd00de01b80048143001405086b3110e22345668a8102de3b54440806f05a905be06c80bf85ae2fb40b180be82bf1acc4438b37172a221455f888d15022be44ec89c113b64adc9538c8902d6016448a87fd0229028600280ef017625c47e480cb047a134405083df02bd02fe16b835106f60e140c980130a7202fa0b1c35902b9009e6658029004d05862518a5a82a70014647896f17fd05361958150827f14e40c9413b8d66221c59b8a1318b62812097c14313a504661958984821b0ca400f407180e2001207ec9a9065a264206ccbf902f500ce250803281af23c401389de8063009c4bf401584ae0012005c2e1000b002c00285b501ae02b406c81610266005418c831b063a04ec0678fa700623504082837b021a) (ReplayFast.packedGroup 5 0x40038093000a0254626806101c20b5c004858900fd00260008061000e024c0028095189a223c65a8885157e052c075816b01c222443a18ba5111a2a044438acd166e0cac02780e300b2006c27181210cba13543f88025003e01943a891511b320d0c5b08896800f000401185890002013c0038009003a01fc0458005012a0cac35a888f196a22145d2888d15022c1c4438b3701c64ae400680370096017400f84a900d600bc7fc82a30a9a0fe40a280b90ebd00360008022801301fc0458005012a0cac35a8885157e2234540806102ce039c46080dd06f608240118123013e0c5a003c0010046001c000804300c2001404a832b0d6a223c65a853f031d0006359888715f205ec2c48000800f003400a4001800200ac0038001003a0024002800f251e1ad44438af91aae004c629400f80020024359888715f2003c01e83590aae01ca007c009000a4a3c3598887166e2e544488743110a2e944468a81160e001c000801d0022003c4c2899d140a28244f49211020e01d4151854d1e3a2a9c1ee9315041e1e5c05d844a801f000400886b3110e2cdc5ca8007003a1844303805b13dd001e05e8001800202440048005251e0112000c001001200143598887166e2e544488743111e32d44428abf15f24a3c0028151054206f40c281a102d2055c5094001801200140008019004e003c00386b30026221c44288d912fe27644ed899713aa4aa403c4007800a00244f289a9141e23f450c899101fa27d45728c170d6a0f5c1e780d5019a221c44688850f2a2cdc5838a81174a166c46d85e90a9a001c32e40278012001494786b5110e2cdc5ca888f196a22145d2888d15022c1c57c8acd0002006405f89e51352283c50c899113ea457c60b810907f64c6495c810b079e02cc3af401980020024002928f0d6a221c4468885166e2a0455f8b9500320114080827d0026279403e89d880330024002928f0d6a221c59b8b95111e32d457c84d5000219fc05f89e51352283c50c899101ea19d40de92b9021200e42bf8a5b08c20b92000c001001200540048005251e1ad44438b37172a223c65a8885157e1f84022810101120d6404e8a0f0c2207f200ac0cb05ae03c41aa8cbb00e5000600480b50016164404f858f0002031c0aa81591a62196c033869d02ea11d4129400b81960b5c07882b106aa00641328050801300240158009003a002c009c4a30d660574665888706c60d840148acd15f21f842f9804d0886018c20c88070f1a045c1d780c48017002c0048043000a25fc4ef89d906560832004c0d9001600140098009026a053409486b3110e2be4566817109422cdc5ca8885157e)) (q (ReplayFast.packedGroup 4 0x246438ff9263203a408e83ea801b001400080990082047a005c005000204ca002c001035200041678004801300040b28c15019d001600080a50b060004004800b0136000403d8001020a19fc0008003000a03942a784a901fe03e408a800d06fa19449878849024e22d41b082e51c51003600184a901f2153c07f800d219e208441d88af00da4c640c688ea801b000c0028613123a0d0c0cb883880170004024800100160054052400b800e032c0788052801300040018009020a14fc0038055001a002c06781bd016a027c2c78591011a031c0ac865b00ce05f45e9835902de39d2006c001000e008402a400b80020024003805501a2062c0a3807108a603c40ca909102bd002600080490002002c052400780020292002c001026d000e05680018002000c01540018002011c0038001000a160c0c840078002160400380031441001e0018a11000a1ad44478b311ca622443a18cb5110a2afc4438af9131205a40de81850341000e2c180018002008c0028001012a001c04986b3111e32d44428ba50012007401b800314ca0172004c0010046000403080070126001404a8c4d110a2afc004808b02ae223c65a888d1502336c4438acd009e05ac08884e302421fc42c4808b00c2038c03f816d02ce2de4707808f22a2335426b40098cfe) (ReplayFast.packedGroup 1 0xe162400080b7000a000c000800b023e007404d807b0c0e005c45188a5114e2eb46288cdb196a251400680e502ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h53 h58 h59 h64 h91 h93 h96 h100 h105 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z4138,Z892,Z892⟩,Z1772,(R u113 Z2745 113)⟩,⟨⟨(R u7 Z294 7),Z3840,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1086 70),(R u71 Z2003 71),Z2862⟩,⟨⟨Z487,Z3939,Z487,Z487⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2275 u100 100) u112 112),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4022,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1560 u27 27) u29 29),(R u121 (R u113 Z2516 113) 121),Z3436⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u91 Z935 91),(R Z4161 u53 53),(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R Z1875 u5 5) u53 53),Z2782⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3875,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),(R u57 Z2067 57),Z2908⟩,⟨⟨Z533,Z3961,Z533,Z533⟩,Z1389,Z2360,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z723 71),(R Z4043 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1608 32),(R (R Z2567 u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z984,(R u6 Z1921 6),Z2805⟩,⟨⟨(R u65 Z396 65),Z3899,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3096⟩,⟨⟨Z576,Z3979,Z576,Z576⟩,Z1417,(R u48 Z2386 48),Z3337⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4102 u100 100),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u113 (R u65 Z1682 65) 113),(R (R Z2619 u52 52) u59 59),Z3568⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3811,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u93 Z1035 93),(R u7 Z1967 7),Z2838⟩,⟨⟨Z450,Z3921,Z450,Z450⟩,Z1269,(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4003,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1496 32),Z2421,Z3386⟩,⟨⟨Z854,Z4120,Z854,Z854⟩,Z1727,Z2686,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4149,Z898,Z898⟩,(R Z1794 u100 100),Z2765⟩,⟨⟨(R u71 Z302 71),Z3860,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R u48 Z2013 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z500 u27 27),Z3943,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1354 91),(R Z2299 u46 46),Z3246⟩,⟨⟨(R u7 Z691 7),(R Z4027 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u93 Z1575 93),(R u121 (R u113 Z2525 113) 121),Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3724,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4165,Z951,Z951⟩,Z1883,Z2788⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3879,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨(R Z551 u44 44),Z3967,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1393 32),Z2365,Z3317⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1612 32) u64 64),(R u113 Z2573 113),Z3515⟩⟩,⟨⟨⟨Z162,Z3776,Z162,Z162⟩,Z990,(R u70 Z1940 70),Z2813⟩,⟨⟨Z421,Z3903,Z421,Z421⟩,(R u32 Z1178 32),Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z580,Z3983,Z580,Z580⟩,(R u93 Z1457 93),(R u48 Z2390 48),Z3352⟩,⟨⟨(R u1 Z800 1),(R Z4107 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1696,Z2626,Z3598⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3823,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u93 Z1045 93),(R u7 Z1974 7),Z2843⟩,⟨⟨Z457,Z3927,Z457,Z457⟩,Z1277,Z2205,Z3204⟩,⟨⟨(R u6 Z641 6),Z4007,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1506 u29 29),Z2427,Z3412⟩,⟨⟨Z863,Z4125,Z863,Z863⟩,(R Z1743 u100 100),Z2695,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,(R Z4153 u53 53),Z911,Z911⟩,Z1803,Z2770⟩,⟨⟨(R u71 Z310 71),Z3864,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),Z2023,Z2887⟩,⟨⟨(R u91 Z506 91),Z3947,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2306,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4031,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1588 32),(R u121 (R u113 Z2532 113) 121),Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3739,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z973 u52 52),Z1895,Z2793⟩,⟨⟨(R u1 Z373 1),Z3883,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u57 Z2083 57),Z3052⟩,⟨⟨Z557,Z3971,Z557,Z557⟩,(R u91 Z1403 91),(R Z2377 u112 112),Z3321⟩,⟨⟨(R u32 Z745 32),Z4054,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1649 1),Z2586,Z3530⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3783,(R Z190 u100 100),(R Z190 u100 100)⟩,Z998,(R u70 Z1947 70),Z2824⟩,⟨⟨Z431,Z3907,Z431,Z431⟩,Z1196,(R (R Z2168 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,(R (R u93 (R Z1477 u89 89) 93) u125 125),Z2395,Z3373⟩,⟨⟨(R u65 Z824 65),(R Z4111 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1704,(R u113 Z2636 113),Z3613⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3827,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),(R u71 Z1988 71),Z2850⟩,⟨⟨Z466,Z3931,Z466,Z466⟩,(R Z1292 u58 58),(R (R Z2220 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4011,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u93 Z1516 93),(R Z2432 u112 112),Z3422⟩,⟨⟨Z872,Z4129,Z872,Z872⟩,Z1749,(R u113 Z2727 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z926 91),Z4157,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R Z1823 u44 44) u52 52),(R Z2777 u53 53)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3868,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z2040,Z2902⟩,⟨⟨(R u91 Z519 91),Z3957,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1375,(R (R Z2325 u105 105) u125 125),Z3291⟩,⟨⟨(R u7 Z706 7),Z4038,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1593 32),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z977 u52 52),(R u6 Z1909 6),Z2800⟩,⟨⟨(R u1 Z382 1),Z3895,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1156 71),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z569,Z3975,Z569,Z569⟩,(R u91 Z1410 91),Z2382,Z3328⟩,⟨⟨(R u48 Z752 48),Z4059,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u65 Z1670 65),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3559⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3789,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1003,Z1952,Z2834⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,(R Z1214 u96 96),Z2188,Z3158⟩,⟨⟨(R u93 Z618 93),Z3997,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1481,Z2401,Z3380⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4116,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1715,Z2678,Z3618⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3831,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),(R u71 Z1997 71),Z2856⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,Z1307,Z2259,Z3227⟩,⟨⟨(R u70 Z673 70),Z4015,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1533 u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3430⟩,⟨⟨Z882,Z4134,Z882,Z882⟩,Z1760,Z2736,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z4139,Z894,Z894⟩,Z1783,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u71 Z2004 71),Z2863⟩,⟨⟨(R Z495 u27 27),Z3940,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R Z1320 u89 89) u122 122),Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,(R u93 (R u91 Z1571 91) 93),(R u121 (R u113 Z2519 113) 121),Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3719,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z939 91),Z4162,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R Z1876 u5 5) u53 53),Z2783⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3876,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),(R u57 Z2070 57),Z2909⟩,⟨⟨Z539,Z3962,Z539,Z539⟩,Z1390,Z2361,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1609 32) u64 64),(R u113 Z2568 113),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,(R u6 Z1924 6),Z2806⟩,⟨⟨(R u65 Z399 65),Z3900,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1172 32),Z2154,Z3097⟩,⟨⟨Z577,Z3980,Z577,Z577⟩,Z1421,(R u48 Z2387 48),Z3339⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4103 u100 100),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u113 (R u65 Z1685 65) 113),(R u113 Z2621 113),Z3569⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3816,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,(R u7 Z1968 7),Z2839⟩,⟨⟨Z451,Z3922,Z451,Z451⟩,Z1271,(R (R Z2195 u44 44) u59 59),Z3198⟩,⟨⟨Z633,Z4004,Z633,Z633⟩,(R u32 Z1497 32),Z2422,Z3388⟩,⟨⟨Z856,Z4121,Z856,Z856⟩,Z1736,Z2688,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z899,Z4150,Z899,Z899⟩,(R Z1795 u100 100),Z2766⟩,⟨⟨(R u71 Z303 71),Z3861,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R u48 Z2016 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z501,Z3944,Z501,Z501⟩,(R u91 Z1356 91),(R Z2300 u46 46),Z3247⟩,⟨⟨(R u7 Z694 7),Z4028,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u93 Z1576 93),(R u121 (R u113 Z2528 113) 121),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4166,Z952,Z952⟩,Z1886,Z2790⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3880,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),(R u57 Z2078 57),(R u57 Z2925 57)⟩,⟨⟨(R Z552 u44 44),Z3968,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1394 32),Z2372,Z3318⟩,⟨⟨(R u71 Z732 71),(R Z4051 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1613 32) u64 64),(R u113 Z2577 113),Z3517⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,Z992,(R u70 Z1941 70),Z2814⟩,⟨⟨Z424,Z3904,Z424,Z424⟩,(R u32 Z1181 32),(R (R Z2164 u105 105) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3984,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1462 93),(R u48 Z2392 48),Z3353⟩,⟨⟨(R u1 Z806 1),(R (R Z4108 u53 53) u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1698,Z2630,Z3602⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3824,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u93 Z1048 93),(R u7 Z1976 7),Z2846⟩,⟨⟨Z459,Z3928,Z459,Z459⟩,Z1283,Z2214,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4008,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u93 Z1512 93),(R Z2429 u112 112),Z3413⟩,⟨⟨Z866,Z4126,Z866,Z866⟩,Z1744,(R Z2696 u100 100),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z919 u27 27),Z4154,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1806,Z2771⟩,⟨⟨(R u71 Z311 71),Z3865,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R u48 Z2025 48),Z2890⟩,⟨⟨(R u91 Z510 91),Z3948,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2311,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4032,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1589 32),(R u113 Z2537 113),Z3486⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,(R Z974 u52 52),(R Z1900 u69 69),Z2794⟩,⟨⟨(R u1 Z376 1),Z3884,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),Z2086,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z560,Z3972,Z560,Z560⟩,(R u91 Z1404 91),(R Z2378 u112 112),Z3323⟩,⟨⟨(R u48 Z746 48),Z4056,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u1 Z1653 1),(R Z2593 u122 122),Z3545⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1000,(R u70 Z1949 70),(R Z2829 u53 53)⟩,⟨⟨Z433,Z3908,Z433,Z433⟩,Z1202,(R Z2169 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z610,Z3994,Z610,Z610⟩,(R (R u93 Z1478 93) u125 125),Z2396,Z3375⟩,⟨⟨(R u113 (R u65 Z828 65) 113),(R Z4112 u100 100),(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1705,Z2639,Z3615⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3828,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u71 Z1991 71),Z2853⟩,⟨⟨Z468,Z3932,Z468,Z468⟩,(R Z1293 u58 58),(R (R Z2222 u105 105) u123 123),Z3211⟩,⟨⟨(R u70 Z667 70),Z4012,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u93 Z1517 93),(R Z2433 u112 112),Z3424⟩,⟨⟨Z873,Z4130,Z873,Z873⟩,Z1751,Z2730,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z929 91),(R Z4158 u53 53),(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R Z1824 u44 44) u52 52),(R Z2778 u53 53)⟩,⟨⟨Z315,Z3870,Z315,Z315⟩,(R u7 Z1118 7),(R (R Z2059 u100 100) u112 112),Z2903⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,(R u32 Z1386 32),(R Z2326 u125 125),Z3292⟩,⟨⟨(R u71 Z717 71),Z4039,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1595 32),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z978,(R u6 Z1912 6),Z2801⟩,⟨⟨(R u1 Z383 1),Z3896,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z572,Z3976,Z572,Z572⟩,(R u91 Z1411 91),(R u48 Z2383 48),Z3331⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4060,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u65 Z1673 65),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3560⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3791,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1004,Z1958,Z2835⟩,⟨⟨Z442,Z3918,Z442,Z442⟩,(R u57 Z1225 57),(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z619,Z3998,Z619,Z619⟩,(R u32 Z1492 32),Z2408,Z3382⟩,⟨⟨Z845,Z4117,Z845,Z845⟩,Z1716,Z2680,Z3619⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3833,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),(R u71 Z1999 71),Z2857⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,Z1312,Z2265,Z3231⟩,⟨⟨(R u70 Z674 70),Z4016,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1534,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3432⟩,⟨⟨Z884,(R Z4135 u53 53),Z884,Z884⟩,Z1763,(R u113 Z2738 113),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z4147,Z895,Z895⟩,Z1786,Z2753⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z2005,Z2869⟩,⟨⟨(R Z498 u27 27),Z3941,(R Z498 u27 27),(R Z498 u27 27)⟩,(R Z1321 u122 122),(R Z2297 u46 46),(R Z3237 u59 59)⟩,⟨⟨Z686,Z4025,Z686,Z686⟩,(R u93 (R u91 Z1572 91) 93),(R u121 (R u113 Z2522 113) 121),Z3439⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3721,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z942 91),Z4163,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1880,Z2784⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3877,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),(R u57 Z2072 57),Z2910⟩,⟨⟨Z548,Z3965,Z548,Z548⟩,Z1391,Z2362,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u71 Z727 71),Z4045,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1610 32) u64 64),(R u113 Z2570 113),Z3512⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,Z987,(R u70 Z1935 70),Z2811⟩,⟨⟨(R u65 Z405 65),Z3901,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1174 32),Z2156,Z3098⟩,⟨⟨Z578,Z3981,Z578,Z578⟩,(R Z1427 u96 96),(R u48 Z2388 48),Z3341⟩,⟨⟨Z792,(R Z4104 u100 100),Z792,Z792⟩,Z1693,(R u113 Z2623 113),Z3570⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3817,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u93 Z1039 93),(R u7 Z1971 7),Z2840⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,Z1274,Z2201,Z3199⟩,⟨⟨(R u6 Z635 6),(R Z4005 u53 53),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1499,Z2424,Z3390⟩,⟨⟨Z858,Z4122,Z858,Z858⟩,(R Z1741 u100 100),Z2691,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4151,Z902,Z902⟩,(R Z1796 u100 100),Z2767⟩,⟨⟨(R u71 Z308 71),Z3862,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),(R u48 Z2019 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u91 Z503 91),Z3945,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1365 91),(R Z2301 u46 46),Z3257⟩,⟨⟨(R u7 Z695 7),Z4029,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1578 91),(R u121 (R u113 Z2529 113) 121),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z4167,Z957,Z957⟩,Z1889,Z2791⟩,⟨⟨Z368,Z3881,Z368,Z368⟩,(R u71 Z1146 71),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R Z553 u44 44),(R Z3969 u53 53),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,Z2374,Z3319⟩,⟨⟨Z735,Z4052,Z735,Z735⟩,(R u1 Z1644 1),Z2579,Z3519⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,Z993,(R u70 Z1944 70),Z2815⟩,⟨⟨Z425,Z3905,Z425,Z425⟩,Z1186,(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),(R Z3991 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u93 Z1468 93),Z2393,Z3359⟩,⟨⟨(R Z814 u49 49),(R Z4109 u100 100),(R Z814 u49 49),(R Z814 u49 49)⟩,Z1699,(R u113 Z2632 113),Z3610⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3825,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1053 u69 69),(R u7 Z1977 7),Z2847⟩,⟨⟨Z460,(R Z3929 u53 53),Z460,Z460⟩,Z1286,(R (R Z2217 u105 105) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4009,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u93 Z1513 93),(R Z2430 u112 112),Z3415⟩,⟨⟨Z868,(R Z4127 u53 53),Z868,Z868⟩,Z1746,(R Z2697 u100 100),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z924 u27 27),Z4155,(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R Z1820 u44 44) u52 52),(R Z2775 u53 53)⟩,⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R u48 Z2028 48),Z2894⟩,⟨⟨(R u91 Z512 91),(R Z3955 u100 100),(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 Z1373 91) u123 123),Z2317,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z703 7),(R Z4036 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1590 32),Z2541,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z975 u52 52),(R Z1901 u69 69),Z2796⟩,⟨⟨(R u1 Z377 1),Z3885,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1153 71),Z2117,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z562,Z3973,Z562,Z562⟩,(R u91 Z1405 91),(R Z2379 u112 112),Z3325⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4057,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1655 1),Z2594,Z3546⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3786,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1001,(R u70 Z1950 70),(R Z2830 u53 53)⟩,⟨⟨Z434,(R Z3915 u100 100),Z434,Z434⟩,(R Z1210 u96 96),Z2170,(R u57 Z3117 57)⟩,⟨⟨(R u93 Z612 93),Z3995,(R u93 Z612 93),(R u93 Z612 93)⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2398,Z3376⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1707,(R Z2645 u123 123),Z3616⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3829,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u71 Z1993 71),Z2854⟩,⟨⟨Z469,Z3933,Z469,Z469⟩,(R Z1294 u58 58),Z2252,Z3225⟩,⟨⟨(R u70 Z668 70),Z4013,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,(R u48 Z2444 48),Z3425⟩,⟨⟨Z876,Z4131,Z876,Z876⟩,Z1752,(R u113 Z2732 113),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,(R Z4159 u53 53),Z931,Z931⟩,(R (R Z1825 u44 44) u52 52),Z2780⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3873,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R (R Z2062 u100 100) u112 112),Z2906⟩,⟨⟨Z527,Z3959,Z527,Z527⟩,(R u32 Z1387 32),(R (R Z2327 u105 105) u125 125),Z3295⟩,⟨⟨(R u71 Z720 71),Z4041,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1599 32),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z981,(R u6 Z1915 6),Z2802⟩,⟨⟨(R u1 Z385 1),Z3897,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1163,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z574,Z3977,Z574,Z574⟩,Z1415,(R u48 Z2384 48),Z3333⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4061,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u113 (R u65 Z1676 65) 113),(R (R Z2617 u49 49) u52 52),Z3564⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3792,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1028 u5 5) u29 29) u53 53),(R u7 Z1962 7),Z2836⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,(R u57 Z1226 57),(R Z2192 u44 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u93 Z622 93),Z4001,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u32 Z1493 32),Z2419,Z3384⟩,⟨⟨Z847,(R Z4118 u53 53),Z847,Z847⟩,Z1718,Z2682,Z3620⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3835,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),(R u71 Z2000 71),Z2858⟩,⟨⟨Z478,Z3937,Z478,Z478⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2271 u100 100) u112 112),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),(R Z4020 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1543 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3433⟩,⟨⟨Z886,Z4136,Z886,Z886⟩,Z1768,(R u113 Z2739 113),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,(R Z4148 u53 53),Z896,Z896⟩,Z1789,Z2764⟩,⟨⟨(R u71 Z301 71),Z3859,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),Z2011,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z499 u27 27),Z3942,(R Z499 u27 27),(R Z499 u27 27)⟩,(R u91 Z1353 91),(R Z2298 u46 46),Z3245⟩,⟨⟨(R u7 Z688 7),Z4026,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u93 (R u91 Z1573 91) 93),(R u121 (R u113 Z2523 113) 121),Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z4164,Z947,Z947⟩,Z1881,Z2787⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3878,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),(R u57 Z2074 57),Z2911⟩,⟨⟨(R Z550 u44 44),Z3966,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1392 32),Z2363,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1611 32) u64 64),(R u113 Z2571 113),Z3514⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,Z988,(R u70 Z1938 70),Z2812⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3902,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1176,Z2158,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z579,Z3982,Z579,Z579⟩,(R u93 Z1456 93),(R u48 Z2389 48),Z3351⟩,⟨⟨(R u1 Z795 1),(R Z4106 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1695,(R u113 Z2624 113),Z3581⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3818,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u93 Z1041 93),(R u7 Z1973 7),Z2841⟩,⟨⟨Z454,Z3926,Z454,Z454⟩,Z1275,Z2203,Z3200⟩,⟨⟨(R u6 Z638 6),(R Z4006 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1500,Z2425,Z3410⟩,⟨⟨Z860,Z4123,Z860,Z860⟩,(R Z1742 u100 100),(R Z2694 u100 100),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4152,Z905,Z905⟩,Z1800,Z2768⟩,⟨⟨(R u71 Z309 71),Z3863,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),(R u48 Z2022 48),Z2886⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2304,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4030,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1579 91),(R u121 (R u113 Z2531 113) 121),Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3737,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z972,Z1892,Z2792⟩,⟨⟨(R u1 Z370 1),Z3882,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u57 Z2081 57),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z556,(R Z3970 u53 53),Z556,Z556⟩,(R Z1399 u27 27),(R Z2376 u112 112),Z3320⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,(R u1 Z1647 1),Z2583,Z3524⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3782,(R Z189 u100 100),(R Z189 u100 100)⟩,Z995,(R u70 Z1946 70),Z2823⟩,⟨⟨Z428,Z3906,Z428,Z428⟩,Z1193,(R (R Z2167 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨(R (R Z604 u5 5) u29 29),(R Z3992 u100 100),(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R (R u93 (R Z1476 u89 89) 93) u125 125),Z2394,Z3372⟩,⟨⟨(R u65 Z821 65),(R Z4110 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1701,(R u113 Z2633 113),Z3611⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3826,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1057,(R u7 Z1978 7),Z2849⟩,⟨⟨Z463,(R Z3930 u53 53),Z463,Z463⟩,(R Z1291 u58 58),(R (R Z2219 u105 105) u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4010,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u93 Z1514 93),(R Z2431 u112 112),Z3417⟩,⟨⟨Z870,Z4128,Z870,Z870⟩,Z1748,(R Z2699 u100 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4156,Z925,Z925⟩,(R Z1821 u44 44),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z313 71),Z3867,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z2034,Z2896⟩,⟨⟨(R u91 Z516 91),(R Z3956 u100 100),(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2323 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4037,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1592 32),Z2560,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z976 u52 52),Z1905,Z2797⟩,⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),Z2126,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z563,Z3974,Z563,Z563⟩,(R u91 Z1409 91),(R Z2381 u112 112),Z3327⟩,⟨⟨(R u32 Z751 32),(R Z4058 u53 53),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1661 u49 49),Z2613,Z3550⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1002,(R u70 Z1951 70),Z2833⟩,⟨⟨Z437,(R Z3916 u100 100),Z437,Z437⟩,(R Z1213 u96 96),Z2181,(R (R Z3129 u29 29) u53 53)⟩,⟨⟨(R u93 Z616 93),Z3996,(R u93 Z616 93),(R u93 Z616 93)⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),Z2399,Z3378⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4114,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1710,Z2675,Z3617⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3830,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),(R u71 Z1994 71),Z2855⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R Z1295 u58 58),Z2253,Z3226⟩,⟨⟨(R u70 Z670 70),Z4014,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3427⟩,⟨⟨Z880,Z4133,Z880,Z880⟩,Z1754,(R u113 Z2733 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z933 91),(R Z4160 u53 53),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1852,Z2781⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3874,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1126 7),(R (R Z2063 u100 100) u112 112),Z2907⟩,⟨⟨Z528,Z3960,Z528,Z528⟩,(R u32 Z1388 32),(R (R Z2328 u105 105) u125 125),Z3301⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1601 32),(R (R Z2566 u49 49) u58 58),Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,(R u6 Z1918 6),Z2804⟩,⟨⟨Z391,Z3898,Z391,Z391⟩,(R u32 Z1168 32),(R (R Z2142 u46 46) u58 58),Z3095⟩,⟨⟨Z575,Z3978,Z575,Z575⟩,Z1416,(R u48 Z2385 48),Z3335⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4062,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u65 Z1679 65),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3566⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3810,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u93 Z1032 93),(R u7 Z1965 7),Z2837⟩,⟨⟨Z446,Z3920,Z446,Z446⟩,(R (R Z1237 u27 27) u29 29),(R (R Z2193 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u93 Z625 93),Z4002,(R u93 Z625 93),(R u93 Z625 93)⟩,(R u32 Z1494 32),Z2420,Z3385⟩,⟨⟨Z849,Z4119,Z849,Z849⟩,Z1724,Z2684,Z3623⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3837,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1079,(R u71 Z2002 71),Z2859⟩,⟨⟨Z481,Z3938,Z481,Z481⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2274 u100 100) u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4021,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1544 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3434⟩,⟨⟨Z889,Z4137,Z889,Z889⟩,Z1769,Z2742,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
