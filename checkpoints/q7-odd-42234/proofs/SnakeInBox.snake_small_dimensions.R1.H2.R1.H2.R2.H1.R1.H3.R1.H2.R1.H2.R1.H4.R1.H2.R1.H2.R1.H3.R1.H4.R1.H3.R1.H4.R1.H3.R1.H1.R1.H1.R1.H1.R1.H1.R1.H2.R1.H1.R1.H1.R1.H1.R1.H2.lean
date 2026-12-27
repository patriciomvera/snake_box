import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2039929) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 1135011022429847708) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 14430101703) (lf 123710025179297)) (node (node (lf 32437673615379) (lf 3424553) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840787) (lf 128658162139236) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 16712081641)) (node (node (lf 1297054836638056472) (lf 3277139) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11511308765289750265880) (lf 14497259668) (lf 139104127590573))) (node (node (node (lf 147339658756124) (lf 2072701) (lf 147339658756124) (lf 147339658756124)) (node (lf 10920724715757726105608) (lf 3359103) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 30238650327059) (lf 3326217) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218149) (lf 119859250413626) (lf 15906218149) (lf 15906218149)) (lf 15638143173) (lf 811075)) (node (node (lf 981871590655615122) (lf 3391797) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661834773) (lf 7449862223) (lf 13355938164705535279146)) (node (node (lf 6644129827) (lf 3490139) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 999917878962077846) (lf 69826572574767))) (node (node (node (lf 3422724115) (lf 210015244632158) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3195157) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819243183) (lf 2064508) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 1603340847750348836)) (node (node (lf 10805813403) (lf 3522875) (lf 10805813403) (lf 10805813403)) (lf 846777897163456660) (lf 1513262256791076940) (lf 1941613)) (node (node (lf 55528357404707) (lf 3457381) (lf 55528357404707) (lf 55528357404707)) (lf 105016045559963) (lf 136904298930389) (lf 1144046262788374734))) (node (node (node (lf 29138736029715) (lf 141304359002337) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082665643) (lf 131952670539816) (lf 102816082665643) (lf 102816082665643)) (lf 14295802051) (lf 9371954918371161194702)) (node (node (lf 101715094462601) (lf 3178785) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (lf 129207314768067) (lf 7449894983)) (node (node (lf 6375596055) (lf 3162439) (lf 6375596055) (lf 6375596055)) (lf 855785096552530086) (lf 5839151123) (lf 110016824881924623630434348)) (node (node (lf 125906229469349) (lf 3211631) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860077) (lf 12765570287955625001034) (lf 132507057856721)))) (node (node (node (node (lf 1335443) (lf 25233924152) (lf 1335443) (lf 1335443)) (node (lf 95668787273890) (lf 3473785) (lf 95668787273890) (lf 95668787273890)) (lf 34638576148511) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 3326211) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009381) (lf 117659958689846) (lf 4094009381) (lf 4094009381)) (lf 14564253893) (lf 1153045214564909264)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 1117024664621449384)) (node (node (lf 88521290514584) (lf 3473749) (lf 88521290514584) (lf 88521290514584)) (lf 101717107875993) (lf 1761367) (lf 9298240007368015970476))) (node (node (node (lf 13691617436) (lf 208915598639164) (lf 13691617436) (lf 13691617436)) (node (lf 101716168335525) (lf 3473791) (lf 101716168335525) (lf 101716168335525)) (lf 1144019321196298414) (lf 53332690001951)) (node (node (lf 10256632915856673923090) (lf 3260685) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 14564335753) (lf 15772459235)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (lf 11363446580124630417428) (lf 14966989007) (lf 130307900334283)) (node (node (lf 12013838499) (lf 3211615) (lf 12013838499) (lf 12013838499)) (lf 33539064487979) (lf 122060220711062) (lf 69826438324303))) (node (node (node (lf 5570224147) (lf 1720444884026638398) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 123710025162959)) (node (node (lf 963870386419859607) (lf 3211543) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 130307497681093)) (node (node (lf 12684894365) (lf 3309885) (lf 12684894365) (lf 12684894365)) (lf 34638307680295) (lf 16174948559) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3408231) (lf 55528894308389) (lf 55528894308389)) (lf 105015911276715) (lf 136903762026649) (lf 1144045712696787118))) (node (node (node (lf 46732801122323) (lf 141304224751857) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 9371954918370892693662)) (node (node (lf 101715094446217) (lf 3391779) (lf 101715094446217) (lf 101715094446217)) (node (lf 131953275027628) (lf 125358956118106) (lf 131953275027628) (lf 131953275027628)) (lf 1679437) (lf 196819964149830)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (lf 855784546461073558) (lf 1744981) (lf 132507057873069)) (node (node (lf 1026919682362613922) (lf 3408241) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11658617006051033448476) (lf 12765570287405265141786) (lf 9445818464107210014928)))) (node (node (node (node (lf 1122313) (lf 141303956054201) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 68725987057693)) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 15638077639) (lf 9445746397715736690848)) (node (node (lf 102814874558611) (lf 3326251) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 139653681234026) (lf 12282388627) (lf 12282388627)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 1335331) (lf 3408215) (lf 1335331) (lf 1335331)) (lf 136901614280873) (lf 1540282755446358086) (lf 7584211051))) (node (node (node (lf 148439304618014) (lf 141304224653501) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104984289447) (lf 98966247473176) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 69825364451415)) (node (node (lf 100615582834835) (lf 3211535) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 1736788) (lf 3154468903) (lf 3154468903)) (lf 972891882010476680) (lf 15772442787)) (node (node (lf 6241361947) (lf 3473719) (lf 6241361947) (lf 6241361947)) (lf 103916265447589) (lf 16040714443) (lf 131407411962027)) (node (node (lf 15235080355) (lf 3375457) (lf 15235080355) (lf 15235080355)) (lf 94902964506261946789871642) (lf 119311441764505) (lf 110621361578709332567638062))) (node (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 32438747488291) (lf 102265856147496) (lf 32438747488291) (lf 32438747488291)) (lf 1017924579749298371) (lf 140202833862815)) (node (node (lf 10330428900450345598996) (lf 3424537) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715651750) (lf 136353669906516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 2214846491) (lf 3309887) (lf 2214846491) (lf 2214846491)) (lf 11437260579666835947542) (lf 16175079633) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 3359083) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221082) (lf 16711884953) (lf 1657386792662171728))) (node (node (node (lf 46732801187861) (lf 1157564759124410608) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3195173) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (lf 7315497035) (lf 196819963920422)) (node (node (lf 14966579355) (lf 3293515) (lf 14966579355) (lf 14966579355)) (lf 66524279136309) (lf 51132995510293) (lf 139104127639757)) (node (node (lf 2751782947) (lf 3506545) (lf 2751782947) (lf 2751782947)) (lf 139100906021045) (lf 122060489179290) (lf 9445818464106941382832)))) (node (node (node (node (lf 11275534473) (lf 140754200232120) (lf 11275534473) (lf 11275534473)) (node (lf 31339370061863) (lf 3441021) (lf 31339370061863) (lf 31339370061863)) (lf 105015911309487) (lf 105181121531399715726917660)) (node (node (lf 47830433718291) (lf 3178761) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 15637995657) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 61030076801099)) (node (node (lf 6644080675) (lf 3539287) (lf 6644080675) (lf 6644080675)) (lf 1116994424628740264) (lf 12617996332616565440534) (lf 8523751535))) (node (node (node (lf 13825851550) (lf 16980476092) (lf 13825851550) (lf 13825851550)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 118209782161559) (lf 3326223) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 1867876) (lf 7449468967) (lf 7449468967)) (lf 1044953874766004360) (lf 59930162520101)) (node (node (lf 4093878293) (lf 3359035) (lf 4093878293) (lf 4093878293)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 11584825526706189451290) (lf 16711885015) (lf 140203907735759))) (node (node (node (lf 12013723795) (lf 1153061708313116862) (lf 12013723795) (lf 12013723795)) (node (lf 10994520702001000833058) (lf 119858042454056) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 88520954929301) (lf 3195163) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 1062977070778040484)) (node (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (lf 101717107957911) (lf 5704933443) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 3178861) (lf 125905692565667) (lf 125905692565667)) (lf 1548349) (lf 52233044189211) (lf 1657386792527724592))) (node (node (node (lf 99516071190675) (lf 1157563659344281824) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (lf 5839118407) (lf 12986944728738600452128)) (node (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 131956428636256) (lf 3959873587) (lf 3959873587)) (lf 6241755205) (lf 132506789388457)) (node (node (lf 8191210140627843104918) (lf 3211601) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339638497305) (lf 12544200348022960848916) (lf 132507057823917)) (node (node (lf 3154436131) (lf 3473779) (lf 3154436131) (lf 3154436131)) (lf 139100905971869) (lf 53332555817037) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 3080313) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 3408249) (lf 100616656707747) (lf 100616656707747)) (lf 1135011022027194524) (lf 51133398294557)) (node (node (lf 99516339658901) (lf 3227907) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 141302345490641)) (node (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (node (lf 92484965266054652776169490) (lf 131956697071716) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15906480331) (lf 136905372803241)) (node (node (lf 88521357631641) (lf 3375445) (lf 88521357631641) (lf 88521357631641)) (lf 101717107974313) (lf 118761551593620) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 68726792364093) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145800) (lf 3383707) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 47830836371475) (lf 3178765) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 123157785346106) (lf 15906349229) (lf 15906349229)) (lf 14564237449) (lf 811043)) (node (node (lf 981886983952629915) (lf 3424565) (lf 981886983952629915) (lf 981886983952629915)) (lf 29140480991253) (lf 100949364644900102929465414) (lf 13355929156955920744490)) (node (node (lf 87650737709102135901454371) (lf 3277149) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638710399027) (lf 122060287959190) (lf 8523735147))) (node (node (node (lf 5570207763) (lf 210015244632126) (lf 5570207763) (lf 5570207763)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 123710025195727)) (node (node (lf 819742003801809042) (lf 3227925) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040468655) (lf 2080894) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 130307766132963)) (node (node (lf 10537361557) (lf 3178813) (lf 10537361557) (lf 10537361557)) (lf 1499191) (lf 1513271052884099148) (lf 62129722712165)) (node (node (lf 55528894275619) (lf 3506533) (lf 55528894275619) (lf 55528894275619)) (lf 103916399648939) (lf 123709622493337) (lf 1144046262788374702))) (node (node (node (lf 46730922074131) (lf 141304358969585) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 15369543875) (lf 8265145767599913156766)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 7449894951)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (lf 855785096552530070) (lf 6107586627) (lf 132507057873125)) (node (node (lf 125906229502117) (lf 3285391) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860061) (lf 12765570287955625000986) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 25233924152) (lf 1597587) (lf 1597587)) (node (lf 100066833784994) (lf 3506553) (lf 100066833784994) (lf 100066833784994)) (lf 69823216705591) (lf 68725987057749)) (node (node (lf 810733705035423890) (lf 3350935) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315234853) (lf 119858981978166) (lf 7315234853) (lf 7315234853)) (lf 15637995717) (lf 1013431976446263456)) (node (node (lf 10404369013426501156891) (lf 3244331) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (lf 1062963875027697860) (lf 1925227)) (node (node (lf 123156108132508) (lf 3490133) (lf 123156108132508) (lf 123156108132508)) (lf 136901614297257) (lf 52232641470535) (lf 9298226494919463764140))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 3506559) (lf 92919941079177) (lf 92919941079177)) (lf 1144019321196298398) (lf 69825498701903)) (node (node (lf 10256777031044749778962) (lf 3293453) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (lf 15638077577) (lf 15369789635)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (lf 11363464594523139899412) (lf 16040730831) (lf 130307900334251)) (node (node (lf 15235063971) (lf 3277151) (lf 15235063971) (lf 15235063971)) (lf 33539064487963) (lf 123709622509781) (lf 69826438324271))) (node (node (node (lf 3422773267) (lf 141304358887647) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 140202833862871)) (node (node (lf 963870386419851410) (lf 3227927) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 130307497681061)) (node (node (lf 12684861589) (lf 3162431) (lf 12684861589) (lf 12684861589)) (lf 34638307680279) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3424615) (lf 55528894341157) (lf 55528894341157)) (lf 105015911276699) (lf 16711950553) (lf 1974385))) (node (node (node (lf 29139004497941) (lf 141304224751841) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 14295867589) (lf 1843297)) (node (node (lf 119309428007061) (lf 3457315) (lf 119309428007061) (lf 119309428007061)) (node (lf 131953275027624) (lf 128657491050586) (lf 131953275027624) (lf 131953275027624)) (lf 5436448843) (lf 196819964149798)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 1515577) (lf 51132995625029) (lf 139104127639781)) (node (node (lf 1026919682631049378) (lf 3441009) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11658900734477227884572) (lf 122610245001371) (lf 9445818464107210014896)))) (node (node (node (node (lf 17716936713) (lf 136904835801273) (lf 17716936713) (lf 17716936713)) (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 68725718556749)) (node (node (lf 954862087519273109) (lf 3514795) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 14027382921) (lf 1153045214162190496)) (node (node (lf 120407060603027) (lf 3522861) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 136355548954736) (lf 12550824099) (lf 12550824099)) (lf 6376005711) (lf 59930565173323)) (node (node (lf 2617548835) (lf 3424599) (lf 2617548835) (lf 2617548835)) (lf 136901614280857) (lf 1540282755446358038) (lf 69826572574827))) (node (node (node (lf 1433759) (lf 17181941996) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3244303) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 1753174) (lf 4228243499) (lf 4228243499)) (lf 1044949476048404616) (lf 1053967672365564066)) (node (node (lf 2214830101) (lf 3506487) (lf 2214830101) (lf 2214830101)) (lf 103916265447573) (lf 14966972615) (lf 131407411765419)) (node (node (lf 12013887651) (lf 3408225) (lf 12013887651) (lf 12013887651)) (lf 11584834534455804051498) (lf 15101272279) (lf 140203907735787))) (node (node (node (lf 10403094675) (lf 140754603065566) (lf 10403094675) (lf 10403094675)) (node (lf 58827026554915) (lf 1376296) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 122610245099727)) (node (node (lf 10330428896601853558792) (lf 3490073) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (lf 11437233557518980268054) (lf 1080987069898670284) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 3391851) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844155546) (lf 9150593986187843240088) (lf 1657386792662171696))) (node (node (node (lf 10182836931263069331474) (lf 1157564759124410592) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 837765199746654370) (lf 119858847760436) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026937276964839618) (lf 53332555735073)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 1612349146315407398)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (lf 31339772715033) (lf 1531274456545771588) (lf 139104127639725)) (node (node (lf 30239724216359) (lf 3359091) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021037) (lf 14698496154) (lf 9445818463007429755056)))) (node (node (node (node (lf 368669) (lf 136904768684216) (lf 368669) (lf 368669)) (node (lf 31339370061861) (lf 3473789) (lf 31339370061861) (lf 31339370061861)) (lf 105015911309471) (lf 1826911)) (node (node (lf 30238650343447) (lf 3211529) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 1523770) (lf 12685025453) (lf 12685025453)) (lf 14564335813) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3326257) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (lf 7449731147) (lf 61030076801067)) (node (node (lf 2886000675) (lf 3359067) (lf 2886000675) (lf 2886000675)) (lf 1116994424628740248) (lf 122610110881943) (lf 7584211023))) (node (node (node (lf 1204243) (lf 140754468831420) (lf 1204243) (lf 1204243)) (node (lf 128105521225897) (lf 117657945423896) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 100615985488019) (lf 3391763) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 1917034) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 1603340847750594628)) (node (node (lf 6241361941) (lf 3391803) (lf 6241361941) (lf 6241361941)) (lf 846777897163571348) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 29139809902627) (lf 3375461) (lf 29139809902627) (lf 29139809902627)) (lf 11584834533905444192282) (lf 14564384921) (lf 140203907735727))) (node (node (node (lf 12013756563) (lf 140203706269886) (lf 12013756563) (lf 12013756563)) (node (lf 10994736874783114616866) (lf 123156577386536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1459212463857246274) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 3244315) (lf 101715094462613) (lf 101715094462613)) (node (lf 1369121227842879528) (lf 125358687682646) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 120410416439491) (lf 1044961022799544484)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (lf 105015777091735) (lf 5704933395) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 3309933) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504365) (lf 51133398278219) (lf 141303419363565))) (node (node (node (lf 117108257235091) (lf 3162371) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703019) (lf 131953475846196) (lf 3288703019) (lf 3288703019)) (lf 1468220762757849154) (lf 1585320401457250336)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 136354475212896) (lf 3691405347) (lf 3691405347)) (lf 7315497029) (lf 16712016101)) (node (node (lf 1318945) (lf 3244369) (lf 1318945) (lf 1318945)) (lf 66524279119913) (lf 1531274456545656852) (lf 139104396091597)) (node (node (lf 3691307043) (lf 3506547) (lf 3691307043) (lf 3691307043)) (lf 851282596235411612) (lf 68725987057755) (lf 203416228479026))))) (node (node (node (node (node (lf 548899) (lf 25233924152) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 3424633) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 68725718605901)) (node (node (lf 117108525703317) (lf 3260675) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094042157) (lf 1490998) (lf 4094042157) (lf 4094042157)) (lf 117661570228418) (lf 141302345490593)) (node (node (lf 50031738707987) (lf 3522857) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282405043) (lf 136354743648356) (lf 12282405043) (lf 12282405043)) (lf 14027432133) (lf 16175145129)) (node (node (lf 123705863954585) (lf 3391829) (lf 123705863954585) (lf 123705863954585)) (lf 101717107974297) (lf 14295793812) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 208915598770268) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218129416) (lf 3408255) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551833759) (lf 53332690001999)) (node (node (lf 47832446984211) (lf 3195149) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637979273) (lf 7181459523)) (node (node (lf 981886983818403986) (lf 3473717) (lf 981886983818403986) (lf 981886983818403986)) (lf 11363464596172608782372) (lf 14027448523) (lf 13355938164155175485482)) (node (node (lf 11208532131) (lf 3342685) (lf 11208532131) (lf 11208532131)) (lf 34638710399019) (lf 118761685827734) (lf 7449960527))) (node (node (node (lf 1812127763) (lf 210015244501054) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 963857191877664914) (lf 3277077) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 128108474425541)) (node (node (lf 12684861595) (lf 3195197) (lf 12684861595) (lf 12684861595)) (lf 31339772796951) (lf 14027448525) (lf 68727060930667)) (node (node (lf 29140078370853) (lf 3539301) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648923) (lf 16711885013) (lf 1080995317913600174))) (node (node (node (lf 29139004465171) (lf 141304358969569) (lf 29139004465171) (lf 29139004465171)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 9371954918371161194654)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (lf 1053955576194228418) (lf 6644359207)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (lf 828762948696850582) (lf 6107586579) (lf 139104396091627)) (node (node (lf 810742502202319010) (lf 3342703) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 12765570287955624935450) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 141303956185305) (lf 1597603) (lf 1597603)) (node (lf 100067236446375) (lf 3539321) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705583) (lf 53332555767837)) (node (node (lf 954848893111279762) (lf 3416479) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315365933) (lf 123157516910646) (lf 7315365933) (lf 7315365933)) (lf 13356277897) (lf 1153045214564909216)) (node (node (lf 87421711769747) (lf 3260715) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550856883) (lf 136355146301546) (lf 12550856883) (lf 12550856883)) (lf 1695823) (lf 61030211084387)) (node (node (lf 123156108132504) (lf 3539285) (lf 123156108132504) (lf 123156108132504)) (lf 136901614297241) (lf 47834326425623) (lf 9298240007367613317292))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 3539327) (lf 128104447402149) (lf 128104447402149)) (lf 1144019321196232862) (lf 69825498701855)) (node (node (lf 10256777044239291965458) (lf 3326221) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4228259887) (lf 138550948364346) (lf 4228259887) (lf 4228259887)) (lf 15638143113) (lf 15369789603)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (lf 11363464596172608667668) (lf 13893198023) (lf 130307900137643)) (node (node (lf 11476983971) (lf 3318163) (lf 11476983971) (lf 11476983971)) (lf 34638576115755) (lf 14564384981) (lf 8523735119))) (node (node (node (lf 5570256915) (lf 141304358887615) (lf 5570256915) (lf 5570256915)) (node (lf 58827026571307) (lf 98967321215016) (lf 58827026571307) (lf 58827026571307)) (lf 15235342531) (lf 123710025162911)) (node (node (lf 1253401) (lf 3277079) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 125909316706469)) (node (node (lf 846764701413228692) (lf 3211583) (lf 846764701413228692) (lf 846764701413228692)) (lf 30239992635415) (lf 15101206733) (lf 68726792478797)) (node (node (lf 10773132750418941878306) (lf 3457383) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105015911211163) (lf 15101272217) (lf 62129856946257))) (node (node (node (lf 46731190542357) (lf 141304224686305) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361715875) (lf 1474612) (lf 129204361715875) (lf 129204361715875)) (lf 15369609413) (lf 53332690051153)) (node (node (lf 101715631349897) (lf 3522851) (lf 101715631349897) (lf 101715631349897)) (node (lf 131953275011240) (lf 131956025983066) (lf 131953275011240) (lf 131953275011240)) (lf 5167996997) (lf 1612349146315407398)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (lf 31339772813353) (lf 51132995624981) (lf 130307900350669)) (node (node (lf 1026919682631073957) (lf 3457393) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 103916399665325) (lf 14899962058) (lf 8892402629997261095088)))) (node (node (node (node (lf 17717067785) (lf 140754200363224) (lf 17717067785) (lf 17717067785)) (node (lf 31338833174565) (lf 3391869) (lf 31338833174565) (lf 31338833174565)) (lf 11732412989545260630046) (lf 68725718556701)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 15638143175) (lf 1859683)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 138554572243056) (lf 12550824083) (lf 12550824083)) (lf 7449747535) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3473751) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 1540278906820018198) (lf 62129856929871))) (node (node (node (lf 1695903) (lf 140754468831420) (lf 1695903) (lf 1695903)) (node (lf 101716705222821) (lf 102264782405656) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 100615985504407) (lf 3260687) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 1785946) (lf 7449468971) (lf 7449468971)) (lf 1044953874094915720) (lf 1876069)) (node (node (lf 4093911069) (lf 3522871) (lf 4093911069) (lf 4093911069)) (lf 101716973625493) (lf 16040714439) (lf 129207851638955)) (node (node (lf 15235113123) (lf 3440993) (lf 15235113123) (lf 15235113123)) (lf 11584834534455804051482) (lf 136904298930391) (lf 132507192090831))) (node (node (node (lf 12013707411) (lf 140754603065534) (lf 12013707411) (lf 12013707411)) (node (lf 58827831894059) (lf 116559507521576) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 140202699612375)) (node (node (lf 10330428900450345598984) (lf 3522841) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 26941189365801) (lf 139652204838996) (lf 26941189365801) (lf 26941189365801)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 4228128799) (lf 3547567) (lf 4228128799) (lf 4228128799)) (lf 11437260579666835849238) (lf 5839167571) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 3441003) (lf 125905424130211) (lf 125905424130211)) (lf 846779546229620890) (lf 1794139) (lf 13577312605488510795824))) (node (node (node (lf 10182981046451145187346) (lf 1157564759124345056) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053937981860438178) (lf 123157382692916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 14966579351) (lf 3457359) (lf 14966579351) (lf 14966579351)) (lf 66524279136297) (lf 1531274456545771540) (lf 139104396091621)) (node (node (lf 3154452519) (lf 3391859) (lf 3154452519) (lf 3154452519)) (lf 139100906021021) (lf 122060489179290) (lf 811091)))) (node (node (node (node (lf 630813) (lf 1153058409375531192) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 3506557) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 53332690034775)) (node (node (lf 47830836387863) (lf 3227913) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (lf 15638077637) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3309875) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638579221) (lf 139654889193596) (lf 31339638579221) (lf 31339638579221)) (lf 6375989319) (lf 13355938164705535475786)) (node (node (lf 3422871587) (lf 3391835) (lf 3422871587) (lf 3422871587)) (lf 1116994424628641944) (lf 122609976533143) (lf 7584210991))) (node (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160329) (lf 119856968712216) (lf 128105521160329) (lf 128105521160329)) (lf 5570617411) (lf 105784551419033653416149022)) (node (node (lf 118208171532435) (lf 3522835) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 1966192) (lf 11879702699) (lf 11879702699)) (lf 50032947060803) (lf 1603340847750594596)) (node (node (lf 6241624093) (lf 3440955) (lf 6241624093) (lf 6241624093)) (lf 828761849185206420) (lf 62128917192783) (lf 1062978719843958954)) (node (node (lf 55528088969251) (lf 3391845) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559987) (lf 136903762043033) (lf 140203773485263))) (node (node (node (lf 801725406134829203) (lf 141304359002361) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 10994736881380318609451) (lf 125355600674856) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1459221259950268482) (lf 140202699579599)) (node (node (lf 119307280507029) (lf 3277083) (lf 119307280507029) (lf 119307280507029)) (node (lf 1369155862660497452) (lf 128657222615126) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 129206509461699) (lf 1062975421309026468)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (lf 105015642841239) (lf 6107619411) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 3342701) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 51133398278171) (lf 141303419363561))) (node (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 13893165251) (lf 1585320401323032608)) (node (node (lf 32437539397651) (lf 3309863) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 53328528793625) (lf 3342673) (lf 53328528793625) (lf 53328528793625)) (lf 66524279119897) (lf 14497259716) (lf 139104396091565)) (node (node (lf 3691372583) (lf 3539315) (lf 3691372583) (lf 3691372583)) (lf 1135011022429913260) (lf 53332555816989) (lf 1859763))))) (node (node (node (node (node (lf 141841429446674) (lf 25233924152) (lf 141841429446674) (lf 141841429446674)) (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 68725718605853)) (node (node (lf 117110136316053) (lf 3293443) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315267629) (lf 116560447045686) (lf 7315267629) (lf 7315267629)) (lf 14027382981) (lf 141302345375905)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 16712016041)) (node (node (lf 123705863938201) (lf 3424597) (lf 123705863938201) (lf 123705863938201)) (lf 136901614297269) (lf 118761551593620) (lf 8855504637150434525356))) (node (node (node (lf 1679533) (lf 208915598770236) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3441023) (lf 97318121824421) (lf 97318121824421)) (lf 860289795624386718) (lf 69825498701911)) (node (node (lf 47832447049751) (lf 3244301) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 15638143185) (lf 7181459491)) (node (node (lf 981886983952621714) (lf 3506485) (lf 981886983952621714) (lf 981886983952621714)) (lf 11363464596172608782356) (lf 14027448519) (lf 131407546245323)) (node (node (lf 11476967587) (lf 3162463) (lf 11476967587) (lf 11476967587)) (lf 34638710399003) (lf 999917878962077846) (lf 7449960495))) (node (node (node (lf 3422740499) (lf 1720444884026638398) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 963870386017198226) (lf 3162391) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 128108474425509)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (lf 34638441930791) (lf 15101206735) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3359079) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 14564368537) (lf 1144046262788145326))) (node (node (node (lf 46731190509587) (lf 141304358904033) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204227498147) (lf 139649252048936) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 9371954918371161129118)) (node (node (lf 101715631349909) (lf 3359011) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318457409704) (lf 123159932829786) (lf 97318457409704) (lf 97318457409704)) (lf 1053962173398221003) (lf 7449665575)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (lf 855785096552431766) (lf 102157552558725185994768402) (lf 132507057873101)) (node (node (lf 1026915284316102818) (lf 3375473) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 12765561280206010400794) (lf 141303419314353)))) (node (node (node (node (lf 13020446866) (lf 141303956185273) (lf 13020446866) (lf 13020446866)) (node (lf 100067236438178) (lf 3187075) (lf 100067236438178) (lf 100067236438178)) (lf 69823216705567) (lf 68725987057741)) (node (node (lf 954862087250813074) (lf 3449251) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 90673421238059478307651620) (lf 125356540198966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564335815) (lf 1153045214564843680)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 138554169589866) (lf 12282388643) (lf 12282388643)) (lf 5436465227) (lf 61030211084363)) (node (node (lf 123156108116120) (lf 3359063) (lf 123156108116120) (lf 123156108116120)) (lf 101716973658265) (lf 52232641372183) (lf 1957999))) (node (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 1144019320927797406) (lf 52232909938767)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (lf 1044953874766020804) (lf 15772442819)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (lf 101716973740197) (lf 14966972619) (lf 131407411962059)) (node (node (lf 12013854883) (lf 3342687) (lf 12013854883) (lf 12013854883)) (lf 34638576115739) (lf 136903762043093) (lf 8523735087))) (node (node (node (lf 82814444134824463330082835) (lf 141304358756543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831877675) (lf 100066832859176) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 18143619768341) (lf 3326231) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (lf 11437260579666835947558) (lf 16174948557) (lf 68726792478765)) (node (node (lf 10773348923201055662114) (lf 3539303) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 855787295844221098) (lf 136904298930329) (lf 62129856946225))) (node (node (node (lf 46732801155093) (lf 141303956250849) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (lf 15369674949) (lf 53332690051105)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (lf 6241755211) (lf 196819158614054)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (lf 31339772813337) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 14899962010) (lf 9445818464107209818288)))) (node (node (node (node (lf 11342651529) (lf 140754200363192) (lf 11342651529) (lf 11342651529)) (node (lf 22542605918217) (lf 3416479) (lf 22542605918217) (lf 22542605918217)) (lf 11732696719070832476190) (lf 105180088500219139439820828)) (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 14564253833) (lf 827491)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 139654083887216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5302214727) (lf 59930564976683)) (node (node (lf 3422855203) (lf 3490135) (lf 3422855203) (lf 3422855203)) (lf 833265998702641304) (lf 1540282755446259734) (lf 62129856929839))) (node (node (node (lf 1695919) (lf 17181941948) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 1245208) (lf 101716168319113) (lf 101716168319113)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 118208171548823) (lf 3293455) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 1835104) (lf 4228243495) (lf 4228243495)) (lf 1044953874766020744) (lf 59930162520133)) (node (node (lf 6241394717) (lf 3227961) (lf 6241394717) (lf 6241394717)) (lf 103915996881045) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 8338730055520019054755) (lf 3490145) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11584834534455803985946) (lf 123709622509721) (lf 132507192090799))) (node (node (node (lf 10403111059) (lf 140754602934462) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 117659019165736) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 122610245099679)) (node (node (lf 10330428900450345582600) (lf 3162395) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (lf 129206375243971) (lf 1062977070778040516)) (node (node (lf 6375612447) (lf 3490115) (lf 6375612447) (lf 6375612447)) (lf 11437260579116744491030) (lf 6107603027) (lf 68727060930637)) (node (node (lf 99517413499043) (lf 3457387) (lf 99517413499043) (lf 99517413499043)) (lf 855786745484361882) (lf 52233044189259) (lf 1657386792661942320))) (node (node (node (lf 86321931657363) (lf 1157564758855909600) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944578930204834) (lf 125356405981236) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5839052867) (lf 1585320401457348640)) (node (node (lf 7969822190145161576584) (lf 3326245) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 128657893703776) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 16175145189)) (node (node (lf 14966841503) (lf 3178833) (lf 14966841503) (lf 14966841503)) (lf 66524279136281) (lf 1531270608053633044) (lf 132507057823949)) (node (node (lf 3691323431) (lf 3424627) (lf 3691323431) (lf 3691323431)) (lf 139100905971885) (lf 53332555817045) (lf 811059)))) (node (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 10920724719606218145828) (lf 3539325) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 47832447000599) (lf 3293449) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 117660227125306) (lf 12684992677) (lf 12684992677)) (lf 14027366537) (lf 876643)) (node (node (lf 837756402579759250) (lf 3375413) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538661834789) (lf 7449731143) (lf 13355938164705535475754)) (node (node (lf 3422904355) (lf 3440987) (lf 3422904355) (lf 3422904355)) (lf 1116994424494424216) (lf 122060287959238) (lf 69826572574799))) (node (node (node (lf 1812111379) (lf 69826438225983) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 123155503644696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 105785658228184424664121374)) (node (node (lf 118209782145171) (lf 3178773) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702695) (lf 2031736) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 1603336999258325028)) (node (node (lf 85837127663781805736280084) (lf 3506491) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 846776247694688404) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 29140078338083) (lf 3424613) (lf 29140078338083) (lf 29140078338083)) (lf 105016045559979) (lf 15101272277) (lf 140203773485231))) (node (node (node (lf 1220629) (lf 141304359002353) (lf 1220629) (lf 1220629)) (node (lf 96218878664867) (lf 128654135607336) (lf 96218878664867) (lf 96218878664867)) (lf 13758931139) (lf 140202699579551)) (node (node (lf 101715631349911) (lf 3490077) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (lf 100617327796375) (lf 5839151171) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 3162479) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860085) (lf 50033349713947) (lf 141303419347177))) (node (node (node (lf 117108525670547) (lf 3195139) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 14430036163) (lf 141302345490649)) (node (node (lf 50031738724379) (lf 3408169) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 139653010145376) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 15638241449)) (node (node (lf 53328528777241) (lf 3162451) (lf 53328528777241) (lf 53328528777241)) (lf 66524279021593) (lf 118761551593620) (lf 139104127590605)) (node (node (lf 10846928735012546469922) (lf 3252619) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1135011022429913244) (lf 51133398294605) (lf 1851570))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af2697c7a30dd134b63c98d289a57286444789bf0d7934a631388409a4f15543058575190620b2692c2f916e5348e5998d0a9a43084c3e94b33966626fa68fc387060a0ce268ec7a30dd5346e30d85ec9a3321b44194d178c16209268ac86d1075344e3a088389a2307dc3774d0f8ab2156c5ab4b5190122d441a84d0d8d321d2422c86ba9a171d1c4134d0990d220ca683c2f90ff534161ec83389a071a645b0c7430d7521fe508887e92232d84018488b9222132444589729a030bc41a84cff8e4a1c7c27884c899fb01ac1934c3780de30da5a5cb4b138d33ee0f786ea99f3228c0104cf7801a139267ac3d919e722344144b359852201a502cb35140933c62aa8cef80de15d2676c37d100d33ae17b887a97fb1554037887d97fa1aea43dc87d10f533a63a3882499cf200c0378ce594162ffc2ba4ce380de0c9a670c6bb166a26fa66fc825111b223450a4cdd849e095c2f185e101fe041466dc4c709822d5a4b4ca0f12d10ffe223850108e50ff61ff802307f933664148a13112e288459f4cd780b2030a247c5a3091e16a266ac5b10b49334e042858699a32e344014ccf8fe60b0c3f44ccd84020912665c577130b2614446c88d1993280c4014cc798b2200a662c7410dad330e30e8676998311bc2c34cbf881631da65ecbf5140532ee1c988189973209465bcbe9142530463cc8c10996b1ecc5d04cb3944626ea658cbd10b21264e5038992995f288c4c74cad96d22102655cbbb137532a60188415129f22d44f1894e994f078437c86d8928b28444a24c9f87f20fdc64f4ca58d521ffa651c1e10df21aa43b186d89943231c50788e08a2b144c28a4c9f8ef600a24d3ca0f134d32764d788b98062222c45c4c9b87be0ed264cc55d0c3a178a64bc7f90aed3256178832899270e1c40d4c91823a0f5a482c7770051225644a89049203281c4804c8f97d226ea646c7ad1081322e0bb82cb085932266428828990f11bc36b4c618ef63182642cb331245320e599898699031e6463fc6970dd131f634b86ee98f71a5c3cc86ea98f30c3420e83d098ef189c4224c75908631ce5a58a2098e32fa44d84c6f859600e25b4cb69144131b61c388189127224c505880698d718ac634c67b0a2b1454420494392860faa490ca171241319e602884098cb19042d14c63942e26f2630c77d0051234e4dc88d298bf1c0440a4c5d8f461bca62dc46b0af931664478a0491af283c46b4c578f32210a62ac88f140a2012629c70717e531460bb842e989f0f6441b4c4d860e0f42625c031021222c446cca1111b131263a88bb8988f225c5108c458f322102621c80717d62112620c5910a3e210261fc3f107a130f619b86dc9877288444b89e70fa530e65048b830dd530de2aa857692070c141c38362912322444814c358ca630ce26f85f4986311942be4c2f8f0200a2616c89714422102615c809105230a65018c27942e2852612c5af1035308e2d78818984316e440a4c1f969e247a60ec88d1391306e31088449833186c2d14c178b56192c2d14c158cae16a2609cbc50649304644b8a211085303e45887af006130361948929912a24a2605c7bb007130264c2888d180f280c4034c0597d6201a601c8091406285c490832898030c141c1836497ff224c4c54bfd8aee27064e089ef13112fee1948bf993162fde4dc892697eb285c4c24bf38722206a5f8cb7712492fbe3d6884297db1e64405884317d728045f4ca2314412f9e4058be58dd22eec5004be3940a281c4f54be18caa16a25efc5fb10512f7634b86be91f727fc47d4bdb876624e644b893897b3225c500880897af1dac41a4bd58b8a20525e9c4790b2214843744bd193262f3e5038a26979b22cc4b2c9ff12c92f2e34f87fa8c5f157431784790b212f2623a86e8978f16b42d24bc590122e2e5c5892097870c141c38364978321bc40a490d91ba278c4864bbf85e60f7c1924bbd85e20db40fb83290dde247c5ddca23138d2ee634b86bc976f21942e78818976b02042c04bb38b5e168a5d8c2a904b12ebe36d86d90a121de40144bad8a6a2e8a5d5c2710e7d2ea634c87430e3d2e9e34c87470e392e9650989d1944627425d1c2cf00712e864318852973f1a643924b9d8a060a5c0144b9b8a0617ca5ccc50310652e5e1e285ee972b10845c9c41f00712e4635687fe971f1ee442f8852971b26f45c5ca1714052e2605380a516752e1e51f806f14e92e164988b8393de27325c0c05f0ae92dfe210865f10b52df61e88b7b82ee17ba5bcc11d0bdd2dde44889c096eb027c1a84b7383ee0d3a5b8c5930aea2dbe5b4898e96db196c5b5c65900712da644b898296ab001c0e58b5496cf0fd45a24b658e721cfc1518b638a0600a25b0c8b116bf0084440c88111492d763c886ea90f721ec0034b5b8d5e138439e4b5980d201c45abc00716ab008443d8a0f11452d4e404834f16a328045a7ca2312552d1e5a388ae969b263c5a5c8971402200a5a4c969168f283c4bb4b458ee61dc40144b4389be2d0632c85ec967f102c4214b3d88fa136c2284b3b83f607f459cc007006221fc50888b0966f22c40184b35904a2cce4478a1896631fec40289f314462802597c449088e1cda596c38901ed2cae05c85a49653078436d4b2796462a14592837503c2294a592c36b06722c8e5428b2186e229b258fc1430051) (ReplayFast.packedGroup 6 0x137c39b4eed8fd614ac3f94eeb802e12da774c4df0a713b9e1b78b7493af27bc4eb4a15942a201a766c01701f1274e39685f29247281c49148b1942e274a452ced10f5200c44588a11114a3b343a7874d00413b9623686de9dc71db439b85010dad285650a8a029dc305c41e84edf8aba2b1276ec06101a13b6e3b3876900513b6613483ce9daf04ec41448af915e00c276ac29704e93b4e32588569da31844767c3e710513b36413882507ce0f9430780209d970aec15c834e9d93104c763c62d10893b1603583e7064d3b0e09d8326915700844d688aa9d8318c42ae85909d7f1fd435d4ebd8e821b7275dc745104d3ae62fd8ac69d6f11d42cf4eb58f322b3a759c43d0dd13ac634b8aca90ff21fc0034eaf8bf63732440c2db0042220448b49cd941227bc4e68a03142e27d434b86e90ff63ab621e847a9d57008422d88a712bb27fc4ae4ea984de0f3a4adca1112b53a9e3838ea58ba2207a751c707102d3a863a18acc9d3f014c0a180909d3b005c0774e9b835e06b41e74e99802e174407b4e978bf6209274acbd11abd3a4e1ec8a15942e28544134e918ba2206a4a7c1fb0d461baa20bc79b0f3a00c44a78416903b1c1c2dc881c9d1f188469e4e8d8a862d1e5a380309d1709c41e74d938c36364a744c47f0b493a1e18383ce9d0b118c36b4e8388fe167a740c65510b539fe16981ef047d39f6229853b096136f637e8816938f36f44e34e7b8e0e362a73cc707103539de34f8acc9ceb15745634e738fa6209c61389e896cb11b436b490587ae0f3c0a28b648f0b1de448247838f06009c3c24961941e2582738cdbf0dd539be17c840b076939b659f8a849cd7009401187869cd320dc733c5ef0bda0a8c732c145173200a2215c17302ee2eca214c42b006610a2702ca19136a184470288289cc7104c31d88449cc31fdc6eb88429cbf106c5d64e5d859209d272dc025004e0fea72bc38d0172395c07b8e598932169272bc147031605ac2d14e5582ee10b2729c33d067239460a5808c9a931c0c6a44e4f90c638e2726c3f9106d392e4fa87fa9c931bd455c4d0783aa1b624f9ca2313e6341a723c0391c8b05bc2f74e439c5239063dd841f10a938fe17187bb0fe138f632f8e3b8cba00e271cc5b918bd38de37a86de9c6b05140144e3385360fea718c423007138be17982f1150538b62d785809c5300e45ca8e289c5700e42128e298cbe215a712c1c91c4a32ca713c1730b5135a66838d691abd30763fd8c1d0dd122be50788ae9c4b2fc41924e23888e1392655c6e919561aea710c14b18c1387e3fd8d690b21387643c885293bf283c4ef4e1b806202a445a89e3119926f650b89bc9c330bcc19249c18ae6270435f4e1783722ee270ac7550d79384e0678d469c2321744294e0f90c62052706c30d06d1382e4128e09990615ca4c3ca07130d26fe50389be91a3281c4684dd79bae28a25dec1c91779381e39a85f49bdb1d446f64e05826a19da701c69f0f46361a700c92f06a124d64aa89349bff1cd41eb4dfd80b6047a6fdc30d0ffd37e63c787389bef10144214bd997b2271a6facbeb108137ce18b87fe979f1fec4208bcf13ed37c63108c44939721144e58a269bdf1d4466f4ded904a28644e5ca07139632026f5c307194937a66088a129bcf0d743ff4de588ea16426f1ca290fae27b64f789ec997b200c65e85729bc30c2c3ff4ddf8dee321a5fbc6211b25262e4c58bf7064d37763a18d3a9bb70d445c4834e916722cc0184be597ca200a6ecc591132a375e4f789cd0dd134e63ba8d389bab00c445a89e311ca06026e9c3050ffd31c663886769ba31e8c6c94dcf88160be44228d7f06a126de4dc89b69b9b1d144124ba5974a1c7a6e5c7510d75372604a85969b8f06e435e4dc58aba357a6e1c7410db137061ef8828940b20143a88a049a231a5c6884dbf9776284a6deca2313cd36ee65b88289b7320946dbccb7108136d650288049b67311c5094db18c3636be3cc8d929b5b19dc4148dab984e26ca6d4c38d01ed26f64de8bb89b4f1e4434f86e897571ac45d54da58e8220d26d1c40510a9366e02f8d9a9b43020419f4d9f817233526cec399010e0e726cdc4530b0536666b587fe996707245dc492b996624aa6cbc73107ad36562de8cba9b2731cc420488f9396223c6c8ca271081363e3e387369b1b1d0435d4bcd88f62f340184d8b8b72206a6c4c06f0651361e0fb86ea9b0b07dc6c1c7fb0dd6307660e89f4995b32b42ba4d81869e35fe513892f940e24ba6beca271af7281c4e54d7994562ffc2b94d7786e22012672cce5101135d605c80f69ae704cc33b4d71932e26e44994d6f81d6038c02e4d6d9a0e0d3c4fa8a171259225e44b89f30ff535ae004800b0d6535a64c88a1713e9359e1ec88289acb0dfc4044b718aaa2dc26b1ccaf140135866048d469abf027c2c948938b26224c4cb498f9306027c44b898f0b2535566aa83269abb0f641924d5b8aaa15ca6acc61d0ce9355e3c786e89aab32bc48f4d538f2621026a8c4750965353e3c788529a9b0e2c1b24d4b8c4e34f26a4c391102d351e2aa85749a8b05f433d48a3804213244b488a29a87334435e4d4190162e3435e4d3f8aaa2cc2510c8071402225c5108d3d8f46210269dc6990d7934e642f88349a6f217c4194d35978a0cb2699c6b30ffd34c651088971376)) (q (ReplayFast.packedGroup 6 0x145c7bb41f38aaa0bcc2fb8991136616442c986750cee14440a98fb3112e23a446f898311da15d42b985e100de01a421984f308ba25644638969115e21ec05484cb03e606ec12981a29f6717dc33a8511087e3ebc4c1891d0bc6178408284eb1eef1a8c34f8f769f5f10fc2ba857300d213cc7ce4fad956210147d68a5715ae29c456c855705e63e0e2fb8f83125a3ebc4c18fb18d2e225a7d7c57500de28ec2e8881906d60e345b98a889f5b2ad42028ab714da17dc2aa82f31f0e1a5c4aa88e91c3e24b44d98bff0cea14442aa85750ae601bc22b8a2f0ba220641b5838d1bb6293a7cfc9410bee15d42f085730cee04cc01e843b09da3e7c34b8a4d1f570bcc4aa4fa59f1e289a550c85715413e3648e89d119ba1c7a550cf531f1a2a8c54e8aaf154a29ac5508a9f0bee155c7d28bf5128215cc6a385e30bc2115c03880691f5223ac6578a2b13622114420867702aa146c15d8f5f9ebe041a7d4c5930d2e05644aa81071f4f0bd444188da9f4b2a745518aa10aae17dc4c889b3144a16442c986750cee2114420851102a60aec45c88a912fa23747d185e3133e261c2b984590f32150a7d1c153008a04ac0834fa1871a205a7c6cf8d14d93e7e63185170d2e255417f888312da229c265874b12e13e365588f8d15713e7622e89591f371a8c43d4f99881a3d827cbc8cb11653e3655a8f8d14a53e5618782089f273c5c7c8c95514493e367a98ab3156e3e1e2ab82f30bee3e1c4c889b30b2619d433b81531f1a0db41bc8ca10bc6267c7c7c69711cd32860a980ff020a060465080a89f1b1a5c0e4855705e6239c47487fb133e2ffc49485e30bc2351c70c80ff09d601bc1ed8f8b83023e2644488e49f0f155c7c1496b8302132c4b588e49f0b001c4b34f8385e63d9a7c0c2f317ea24844aa83291c321a6c34e807100d20f6c43d8cf91eff18247bec4590ae53dee34b8d849ef30dec2ae8f7185e63dc27bbc4cb1eeb220c4b64f719ee2201a7b9c8031ee33d9c5014f6f94ea3db6539861d14e13dae7ac88049ed32b24563861d15893d9e34b89549ecb28fc7b08a3c9ec723840c04f618aae17dc33a86770a2a22a44728181025604cc2f18575130e267a7afc8d9166d3d762ae85929eb719dc635860912213d66529837b14d93d5e4028f559eaa0dd41bd8a689eab29341b88a4e9ea73d4c7aa8ae70c622b627aac6210c4e2b5a7a9caff15ca18745794f5185f20d3a7a7c2630e753d3657d85fb15dd3d2e2948533096d3d26007844d0b493d1e13889049e8b14fc29e89109e87126c25087ec9e83027c2cb4f3f9e7e293c1bf8a329e7f0ddc1ba8a2e9e7b2a443a38a8e9e771e1401484710db93ce654a8aab1e2e2c6a79bc2711db61ce279acedb0e6d3cce01b852f1e631cfc4bf82729e5f05d40644f2d8a66121268ec69f1a393cae7938a9a9e53102c5424f279e2e2a1278ecf1d1e4b2c443a38b089e472c4458b8f218f221c7278fc171023d3c765888f1916113c6e34b87470d753c6634c86ba9dff3bfc585874716053c5e20588449a232c245338d1115313c5601987c69e2714dc3e38f11806619a2787c6b10ccb0c243ff46618cca00d43304f0d8fba1f7c39b4f0b8d5e1ffa784c175018935c66b883529e0f11842584f058f222bda781c3090ffe06ac19c4f0186760d0418481e69dff1d143a88b009dfb1aa423484e10b0a1cdc4bf85f30eda2c7a77dca8f13c629a277cc00d0366138c39f4ef58d5e392e358800e944711a40074a17817e0d8a508c2910e71283e223846513dd26e6004830b1371281e1ef875113c627fe642882693fb1a5c4fdc1f713f3255437789f78b1a0d4a4f7c73712fe1e324bac1a712e9278e0e48bbe937302044d6c33d06760a7c0f349a18b8e206c05c8e57178e03d42468582933b0c3c188800e9337138422849978b8a260637d881a92ff1cdc14b873e92eb0a4c0f24971838e2ee24a9c2bd1de900864a98020800f254c003491b92a6246a47bc95311ed233e4a988ce9143254c4504031935a00c2443c9ad110d25be4d68970913f26b444f48a993c622a2444c9e3111122164f1888492d7278c4b7488393fe220a49bc9ff126d23ce4ff88f2919727fc46548c393fe230a44ec9ff1139255e508896a9213284448448f1942223c2460ca11118122f650788bc9297283c4a54907941e241a463ca0f118d239e50388e692ab285c72548bb942e22ea027ca17009d250650b899c9277285c49d48b5944622d248eca2313350a3e4aa828e916f255445b48ad92aa22b2489c955128123564aa88d4888726e4221413f937204fa476c9b9134123ae4dc89968a4727bc29141a393de068a3fdc9fd0ff523a64fd87fa91cf27dc3fd48df93f21fea2b3c9810acd22f64bf85668a4725d4291444392ae110a181c91d06050a3e489828e834723ac0d148bb91d2068a45bc8ed034522d647381a2827f237c09f404f9176013a456c8bd009d00c645b8030915322d40184021915a0082453c8a7004122264548020800f22240034887910e001a442c885000d220e4418006882f1e6420b4cab8d2e32aa6ccc05b1b313b8e3548ee298bb1a7c62e4ea7872a3a9a74cc3951d3130fe1838c3e97631bec6c5427b84f62ec2711c5011c453bde37e881a9deb0a441744ef3804e100a778c4df0bd92f2e32985ec93eb285c4fa8bca9ddf) (ReplayFast.packedGroup 6 0xbcc1bc806f19de260c4c6891d1252178c1d3832697f707242dc881906d60b547da8f2a85ab01bc5fd8cee851f28ac4db8a251282289c4c382f31b4a2b4457785570bee18844738cef0bc6178407f810502064064582828f1fbe2c32147c441144a25045168cdd0d4e1304262871310fe21ec67c8b3707b6071416a828ea033110434c869d10fe001c4718973030219e4275850f099536968058da5156940562ac855b10f5369651389871b4a405455885570bee33bc80b85bd14863f7c52050179f6a3f867f08a84a02b0bcc5588557179d36966d2836b202716e440c4da58392289c4918e1907b21a5c51389bf1b4a1af20d1c1a3156d403e3d188428347068c53650098aca220a45ec40b1a49068e56181a303e622f4529900915720dec17988051406403c56050118d7e2cdc27d8b5ea01f07241bd900d9242313c192500995724024805c621156940265608abf0d2e072417985af10320dac5798a2515422aec7fbc765106522f645e8a52944320145f58f16917b2b0c0d181f305e622f4510861b0c422ba45778699039216bc2cf881908ea0dac57989c91a5d3e662d78814944328845128d3c94432ae40e4869918c61af43a486bf05e625542b487a31082289c6bd8d1d03e22ad421b856510f6256422d48bd85e615a42c4837b144218845748699039220145018c631242255435e86bf064a0ca402187490e9610dc1ee88bd19f1366e0e48af294430dec5104af398c6248435f8d9b0651068e7cc8ff715e62bfc57e8a5b15ce2bec53a8fdf06f618d431b81a315ed401e2d890058172168a579cff70c363e640f98af30c4229645398af115de0dec7ef8aeb0b5a1e8c34f880514122e0c75b86e895e73fdc7cc8b1b14ce2c745798a811fbe0dec30f86231622068e4028a0303462822801c6a52003158c4aa4fff830219f20d1cb8305e61a7c4aa85650ac63ff437587a71166220c12b81bb03453ff60fa81f116713fde5618f9915823fdc7fdca2718b23fe64018abe9fef21047fac7a31fbe2aea7f9c6db0dae0a840f24ff18eea1fa27bccf790b013fbe05c83629fdb0f6c0e283249f3307cc7cc8ac09fd72ad47f4c621156d3f9e2b2856302062ce27ccc5af102a15f436788329ef315f402f86cf064e20ee1ec883a95433f4c42041f383e62a847bc8ac09eef15545138a2b130e264c7bb88e69ef31ad47a98fe91f322c6c57f8a6715ca2b545798f7915013e667f48f531fce2b145708a5715ae29c456c85570bee0dec4038a031402282c5fa894117d226dc2ba85e3108a01bc0818f989fd33d4c7f48aff15ca2b545798a810bee155417986fb1fbe2c4434f8e1f12aa225c23a89911366260c2c986750cee15d42b9853b019e114c25785d114953fa67a98fe7158a2b5c538855705e63f7c5e78adc9fcf29b47ef8f531fce0bcc5638aeb0aaa2f3a7f3c2f31fbe3d4c2ae8fe5979e2aea7f1cbd110813ef603785f70ae92a860f98fbd15422b027f0cf1708160db40fb8fdc95432a845614fdf8ed620ca550caa114d93f766bf8f5095432a8455b4fdb8dea1b62550cf5315662a8455a4fd9821201d446188da9fab102c1a84aa19542294a5e7c69f0f462f3a7e7ca2510812a8655086951faa3f3a7ebcd5f15253f5634f8aa09f9f2aec23786fb0ed61b5a550c55d05e615a470f8955112e23a44c889b3144a247c4768593108a210455081b91f9e3f4e3cc8abc9f9f1dd42378e369f7b3ef45364fbf8f462fda7decac31566294c7a98fbf1f9e289c62c8fbc9fa311a42284fcf957e0dec42087f5100e280465786e10b213f362ae8fcb92aa33227e4c7a315d507ce0f98ab89f8f1a7c5804f718f462c020f9c66107423dc40f94fc58d7a2cdc3a48b5e9f7f3efc55a4fc3881e10344884fbf85e6157444b8a011f7e200c5314fc18ffa0d8a7dfc2f30aba225c5008fbd957e3eee1bd88049ee33d4c7b88ab29f73033c33b4f719ee22ad27dbc2f91f213ed640c838d146d3dc67b88ab69f5b1d0435e4fa98b923e7e1c688189ee33dc45364f83820a2d5a7b8ca531ee20bcc2ae869712aa28947c0c84515853dc60e482f30aba15a434b889711d2255470f89b1123e23ac4768a250b262a845614f6f9186229a550c15f081a210428f88a9115e23144728f6f0bc619dc07f8aa09edf0bcc2fe85f919f20f6c1958e19007a0de403a4aa1874e06041bc8e1883e72a840f98a9a84a725047d485e283e707cc7b48f831ee23dbc1298ae715ae15547c342538aae094c30e8ae11f02295a7c1caf515b618745744f719ede0bcc2028f7114ae2b5c56c85571f053dc655b861d156907ce0f98f7115962c1452e8af514ee2b6c5748f7986f60bcc2aa85f7100e280c5008a0b17ea25546578f77936e16447d786749ee33dc452a8ac7158a29bc7bc8ad09ee33dc45708a5715ae29c456c837b0392155c7bb4f718aaa094c7b88a7d14e6200c5018a0114162fd465789b70b223e7c2c94f718aaa3dc47c3ca5915de3e060e4837b1eef201c7c08a029ee30bcc2aa85f71f0e298c34b889711d226c450088eb11da19dc4028ced0b26178c1b88ca084a7296c57d8a7506f63dc20f9cfad1596297457a8a7715b62ba42fb82f30aaa07cc5fa894112aa15d42b985e1088201a427682530b2232bc4d886750a1e3dda7d9c45d000e257a129c5f70ae613b42ba80690882))) (q (q (ReplayFast.packedGroup 6 0x413c79450a1a142296c531860b111a3702850c40d081e17548508afb214f0dec40290a586f60bcc1ef8a031402309c490893b1b82209c7f88e191f0e0c9c27e81bb00d215b467c88a71106225c46b89070d4a0424851c25b07714286816909f8c16370450e89b714262fa450c8923130e103420782f307be38647c38fed064e06ec034845520cf18ac8334455915e115459b41a3834629b284ec69914f1426e3cc8a7aa13322bc59b901f211a33942b9845908ae33e4033887ea12f22bc59b901f212e4234672509780da018c22accf908aa21fa84ac69d0d3621fa849c6272085068e0d18ab6a1231e8c57b41a383462b02847d01f19de42362ac855b10fd422e02280aca113114c36d50778d521b627eec1f71fba210a7fac1ad04e530664968a2506a2211404a8c189d67201c50189211fda3e1c50589b714022fa40dd8c0f20ee103c206883f1eb5068e7598ff50345421e038806919f2229c43d889d210b07c400982209feb3fd456150838ba2415a840cb4f16e541f62aa8ae4a09b16f47cf4ff5a09a3fd483e8f5914c541fe6398844a0fb3fd4826902ca0d311d463f4f5ba0d206047ad421d85e6201c5018921065201bc0348fed1f0e282c4db8a0117d22824448893b10862114316862b055e41d44578b371132238448a8cf911b2407c0c081090cfa0eec29f819b00260b7410e42af855e0ae410f5079856a244283ac80714062fd483a4c0f900e28045f488450c5618b44218a0312423e1c49d8bf503760bcc83c81c5203e303a83cd06d20f215642b9907b8872255283cc885110623744598109056a0eea83bc807140624847c38a0117d22fd442088430c5a18ac2069075915e22cc59b8cf9203e11548368882a0e728dc838c0b920df16ec2d1506d8ab601a467244558ab211542b9506b98b224f27cbc3511d963e5c055506991c2238c457901f20cf145433a5061900e2afa826ca531fea0db41bc8a85146e17447da4ff594a641347fa82f320c2186c41f9053127a20dc1ec9065876a418e07d85eea0c3294c7fa883320a6289c83190611571418e41b83d914a61d041798e24a0c31dac3ba905f9576354c55e505d95721bd47e94ff583923fd455c505b95761e4c55e50599572415e37d8814a0ab289c829c92320a541460f78d1ca09b413430d8e66a09b294c4208a2712463fb48269053081e21040dd81c9144e248c7f68f8705e628ac4db8a2512762ae4419876b0eea20dc55d8abd07b2411c19383b500d2054444188a70c1214fc33c504d94a641342068841144e248c7c3905120a7313c70c5051945227b40e48ab910661d043ba8abd1e8a1f42827cab3146e16f47da504d8baa21045138a251276248c7c382f3106e0f6419383b500d201bc08488dd11ae23840c08a2b136e22243048676a09716e425c50498fa61f4416b8f44a08f156435288e6a08b1ac41338738a08715542c9503d813e28ba813c55511cd3e1e17983dd00e20c9a759c1a31f0e409c56049cd94ca2c644e686270c5618b430d837b100a28045a782f31d6620fc81e5041864e04b41da503d94ca2c641bd903d0f1e1e8c58786a90ffe0c3c188800f09c21e6439b8763162940f65b98a969d672b8c5328b1915a60dec4028a0312423fc45008be914122e0c49d85d505e6210c59f840d152e2cdc8038a49207a0c9419381bb00c201ac81b887f0d4a3acc4aa503d95c62b4c421840d166e299458c89211fe20f741d2903d16bd40fe3518954a07b2cfc54b903d161e1aa43ff830f0622003c270847f1fa140f6458869f20771c7c2788724939b189c315862d14ca2c641bd8805140624847f88c6305e62c1c81483dd202228045f48843081a22e44b389cca073323459b503791b2242412d83b9007e042281ac909166d40ce354876f0db9409e8138ab0a0631d4c29f87d0a023072434b8cb30f5e40427e2c6990f563f12817c1810cf1409e5299027205b0dec55f502b8ed6388a813ca530742409a814c1c9178a3862813c83710660a8c3a08abf07f6399c0a2814b0be6161429784531c46201c3b58a031572318c812c1c90d81408e62a8abe9f0f068c7c38ac0a0431e6458a4f879f0e2ac2625c2b51895399e41b8e6710653f2601f8fd89f0f0e847344f658a5e388a0f9c1f3076939a641b8833054639a45fd814b00522e642f980531e3d2fee2e28580834729b40d18ab6851f1a7c44b41f3922628b20d1cac3034607cc529828f06f62fec310862d0c562b1c5788f8715d2201c5018a091402282c5fa8921116222445f489b71eca2cdc45988af11c224547e48ff1203e33bc2b9857500e22d7c2798ffea03f18343048b5e9fe30dec7f6c2f31fd93f2644e8ac706f60bcc3fa85590ab6220c0dd83291c3201c4037856d07b606045af867d0a7613ac29f801315da0b7437b821d1fbe3fc40cd8aeb0f1e1c925fdca5306f62ac44038a0114162fa44db884117f63e1c5748af11fbe3f227c3c37b100e280c4908c6310020bcc0e48f87203b0ca47b0c7f50ade1afa5fdc845081a103c6d28f60851f2b04147900b17f5406e3cc8b3ea03316f440a88190dea0e3457690178f3239b27b2c40d10861eac7ef8aea9a1f06ec0e28d0e97f72ad455f8841108a103420782f307422ac42ab85f717f6369480b85bd14823d947ef89b51366290c47389410e3217826d2c5f70aae) (ReplayFast.packedGroup 6 0x268a611c13b0a472f1419344bf89fa185c4d290c1004110f67b085d5034612fc21e8a550a460dac6118845144e31644018a630b8a2062611c36b0c4e295c4668c2314c523367aa837d119a28ba291c2f307be41042918845144e28944918c27127638641938dc1076a0ecc13e8195007e183c45388ab111223cc48788dd039e0424685802b04b5148e82082f307be18b431585231432284c491893917d20c9c1da83b3108600fc62545238c4e295c315862d0c3641041ef8dc1104e183c291880714c616bc7cc857d20f3122c2cf452385e6280c500892112762fa470c83b310860a2c83c443d85e60f7c55890d306d60db41bd83790a4621145138a251246264c49d83b50766309c2ea82f307be370476888270c1e0a0455f8819087a422a291c6270a46422c40c4523952a148c52350d3a082434a85fd0bf20830bcc1ef9040a1a7175417983df21a62864509892312722fa419383b5108a00fc316810911b6230c85e8074a1a7175485fc2f307be3704413860f17b6413c4228a27144a28ac491893b136e38641da83b316be33e40dd90c312f2241c015802d02a2096c3a285430cf510f667c8889114e235c46290c900ea042419581590376165c2c9843d110541067688a191426248c49c90409d8b3b446428ec4a17b18ac31682f307be413c50c8a13124624e45f48327076a0ecc42180611895413e315862d05e60f7c6e088270c1e2f6c5af88ab166e276c8278843144e2894491893b21860ed2827c2f307be1eac15a87a107661d7c49e892313c52f6e1798bda9f170bcc1ef8a031402309c490893b17d2370476883b5108a183c31690c2897f12fc52946738b6219ca466c61b0c4e401c52b44bf9ec2068c25f88cd15620de477ecf291f6a172451b4cd5807a15842c94c6996be3e2c59b493f8d521b72493c05f0b0123463d18b0c919b068c7b0902d097d1bb60e2832a8ce702e41b18cd5061e0c442be8445001d148e30d8627200e2b8225fcefd0baa249c49f80ad87be0bcc491832700c23b1470c81bb1fda103420780ad1436284c50e89d712722fa44db84bf1082148c8618cf90772241c86b88ae8a472104206840f05e60f7c3079067166e1e8c81b44bf881a103c17983df0c5620fc4598b3711062d7c81b84bf0e9a1a9438e40ad87be0bcc491832700c23b144f18fed1c321034205840f1b82209c30790c319f222ac86688af13b618ac05683b9122628b442088a50f3e1d7a056c9231d8a183c67c88af0c56241c44488cd037635ec4688edd04b6239c45287170abe10f442080ad1452148c33980d5042e1bb249fc92307be0bcc19385d5127e28744db8c690c2204cc33b8627209d422e2d785c9147531a649f8a1d136e284c5f4893912463fb4206840f18d23e2e31590670a2a183c7c5867a98d30f7c4918e1903760bcc1938fed11522cdc462903700ea010c34f88e6927f0f7c4918e1903760bcc1938fed081a103c6e08ed1104e183c8618cf916be222448388e3118a060403a8043115e239c3158edd077224fc48989b7145a31a276ec71504b5249e2ea893d1432289c86d8925123e249c44888d3217a370430783df104e3b442ea8edd10821754371cc8d081a103c4548b3711ba1b8a76ec40d0816103c179862b0c4e19bc4548b3711ba23345af8281077204248458edca17b175486d89251122247c50c8dc10c1e0f7c4138ed1144e24f4206840f217e434c85e88410dc7370430783df104e3b4420782f316be071414082870772042402686e3112d436e50c90d09dfb3bf4811d0231431436623786dea1af1ea412d4efd9dfa248c62c82f307be0c9c02f89e3100e2b44582903988de161277ec5d521a224a45068a27127a0f7c4138dc10c1e3b44206840b081e201c5688a9521a621043c788a5161a40e43ae8b050d523bf486ac99d0ffd40e6513840d081e2d7c81c50d3881a103c17983df0c3618ac59b8b5f0502418c1dc50d1944e24f46e0860f1da2103420782f307be38647f690c303762d7c45583b9166e243c315825b114a2102863c40d081e431a867c46f0af9433670c8fed219706ec5ab50c98ac201142c950c7900e280c4908fed16be2cdc31590bca18b11a42be46e38dc6087a861c2f31fda0c9c444803f11ba04222b3c001000a159a85eca27136a238c85e8b36a1832f147f850bf944e26d446e88d71152238431590bd8a2a060433d4f619ec22b0a859c1550ced3d860d18f6121662ada38dc2f31432284c49188e712720ed41d981a10e36096c00d81c5021201a419550ad85e60f7c85c8bef144e28944918c2712763e1c7f68dc1076a184c85690bb91ae33e285cc2f307be22a445788dd2172370441386130c2a33e45edcfed05022f6c48f50b985e628645098923127242b41da50b7a15e2aca85ac71b04b542ce3058dc114262fa4422862b0c5a210c1ef82f312720ecc15a83b51432248c4c385d5214222a459b88dd021201c41958575032a4232858c071065542be2de9004a15b0bcc7c3832700d20422855c07121530cac2ba81bb211942862ad80690ae93d860d190a11ec22ada7d0cb8311bd310631c8c40996318e46588c8c9ec3294c3058dc1143a26dc5098be91432248c206840f05e60f7c84f83791e5228dc7d081c9065601a44df90671ec13e868268fa1156641746944f61966e42547b088e6a09f)) (q (ReplayFast.packedGroup 6 0x40ba10ec21d0efa0e9c422837b081a103c7dd8a031416316449089b7139a431c64688a911ca060421fc67b09ea19da1d3c37b108a1034676909f1406282c4908941136e33f4622843f156a32348118b5f0bf219d427585e10bca0e9c7f381bb1c3110fe4228ced06f6280c4908cfd18c6427c2078841087e32342d690cf201531ae188830f0f531384007443f99da282c4db8a01195e280c490837b108a21041798ab3087e147c3d48c6b0b2e033c193832907b2072441c8fc50eca2aea7e2cb0b21b62c0a21fcab320460dec6768a03124233f45008caf1162318c84f80cd081e0bcc805846f0b0a017c79c8327065217cc1ec83a5037612ec41c90db087e1d047e2859316161fd4391443f813221fc2af8955087e1642808c20706c1402e80590111605402e1bd8fc5157220e41ec90289e73050c029808a939b2114206840f05e60f747598f63064d1df655f821d0efa1884578856913991df63be8f3904393ffe089800e9e730df44038a031242188455a837d0c360bcc1d08c0f0c4e16b45594c0f8afa16042f785ed00be050c029811f088e1404193803507b21394466cb4510711df6313861b043a0bcc3be8a6514922b8c1bd8fbb200e28046078a968efb1df4310861b05e623347a98a59147a401c1bd8fbb15162804607c40b21012336607861b0bde03ec2f686270742233452b8a2f100e401c2d88a03149e15f42c0893b1cde111c280808500f60f6408f8839006a2d142724c0f86f63eec50189211d6628045a7893b18c6427c30d85ef01f6189c315862d0ad20bcc8058843076a0eec1ec82b510722cdc46089091f8a303c3c9825b000206ec03a83289d670bcc759477d8c42186c3be8f5314b228f4803837b1f763ce4545477d8c4e186c3be8a6514922b8c1bd8fbb200e280454b8b4f11791df630d85ef0bda03ec313862b0c5a186c179903f119a295c5178807200e16c45018a011416293c2c0857d12762d3c4db8b3f1d9639bc042850111520f641ee83db0052239441c877d1ffe298281fc37b1f76280c50589b714022d3c49d8c63213e189c315862d0c360bcc81f8843076a0eec1ec83dd056a20e445488e51ffe303c7e2c7750eca2ae455d81c91f89303e6928c0ea07f189c805c61b08163b0e5428a371b4b401c5594c0f946e2a4c8038ade843b087455b4b53a046434c27a8b5e935710342078bf508aa22a44d5863d0aaa40fa10ec21d2016294c8608ab1108a36947618aee843b2d4c10e8a53181e425c55850db8ed620e284bcabf1d872114206840f191a425a607cc0f15613ace1ee8ec2981f183455f8845081a103c84f8eb2843b294c607821ca1a720fc81187d109fa2d7a10ec21d156141ce59b8f5b9212096a10ec5d504393ce620590e0843b2afc315909f203e408c10e4b53874241cc5a98f171e72293c54390db1eb52d4e179862d0c56189c5a98a6314aa293c7aa880708162cfc8368a0314022fd44908b4f1f2e3d44765806f19de2cdc194819321192d4e60790d315a22a1c1bd8b52a1c72014870ca01169e3492869c5d5157e3ca410e5073a0e6434c52990db95622114206840f21b62afa86ec1bb0651436e6769097141626dc83350d3981e294a868c76b0db9303e6078ab099fb0bcc1ee8cfc981f17548688abf00de0de41798ced140624846078328a1a31034315862d157e425e037837905e633b484f8a0317ea248419481bb212d41ce529907321832ac455f8f5b908a1034207909f21823ace7dd8a0b136e3d6a10ec37b1d660872860c37b100e2e2c7c3509f86f64302839c62720e62aca7ffcf451ffd41ce30d9072a09f0f8441382810765408e207840d166d3f5617c8fd4815b02b45364f8b80fe053277ec845081a103c41488250cea419c1f084f712212d4e17c896b88161c660fb8b52897b071c3ae8bb8887b3ff437540ad815a2b0a0d1c4bd0bc102b652980ad087a068c1b6837b06f21c6477e8ae7151a2bec51f8fa91f162b24422860112d53bf686f8a8b15de28f48118f8b1d7243724b5ccb71b811c6655b80ad06f210f40d187191dfa25aa811ca8b1f5228f24b5d02d01591c6675c8dc11432284c50e891d17d226dc55a862110822ac43108987081e0bcc2ab88e70bc2178c28d8719088203fc2b986770cea13cc4b54f8ba09a3d4a75cc60b1d7102b652980ad156d2f6e49d8bda966b180486940ad887a068c056904121be3e2c4028aef166a247c4948be9143e413c4224b35a1be41044f18ae9166a28f485e9019908a289461390be966b437c59a8a1317d231dc80c8ad6966b437c85f40ad815a24a450f8dc10bf62ad2056d09f166a103420782f307be38647f68327037602b42fd86211b82284c50e891d17d226dc8688dc1143a26dc5098be91ec7419c33b88af02663d8a056c40b1516436c7d480ad14792cd659a85fb20463702868cec500c22f1631090670cea2cdc5af887f09d6158c2f04b3595de2cd45e28c5521a1427e17983df213e437c563860b1b82284c49c8be90766210c4228bef056a18b485c50df8bf6188486ecdc1196e211284fd09f1561435e0ac80450211434e59a8dc0887b10f4561508b856e0ab41114f6182be055406a4c4b82b6430a5edc03f00860ee44aa82b31db910f621e8ab693470bcc1ef8dc1104e13f45ed8617026204ec1da8327124624f230bc6171112) (ReplayFast.packedGroup 6 0x33c4607cab10b7e303a4d5c6310c7224845fa82f31f0e2d4c85089aaa21b4234673510b8b7e433a6f1c7a105ae378a884d0ff220a33e4883c60f0eae2092882c61122070f8c4145011861e4042880c95d114d43fe1f090fd8eb2209a709c993130e384c8214d2198f61d446908bb8a1f7289c5158223930e264c4db8d471f72410a110c22304420a0c16e50f98e9e209a6f1cde3108543de35181f10dd543d640390f3988e2802820d04114d943c62f790df9e72161285fc89d114d0a3e179828ea17b19d40ab867ca16f14fc27d87d0a153155c2b9508f81f60ee2820c0ad158540662378fc98b5a15f27b1c5b10b0102b60568ab69dbb068476e4f5b92460c9a762c6130c2a40ac7e14de58ba22602371c8ab121e0f7c17986e29b4b0f7c48f892917d2287c4208dc1104e1e7c30986150eb23f0a38dc6a90b0215f43ff807b061e288a1d3cb370f263d6a10ec5551bc902b652983a707be087417980ad1b4a437c558860b1b82284c49c8be9076a21145f7884302ba0bcc509893907660ad41da8a19124600c44548b37121e237438d855b211a04240dd90b09d871bec36c4e49990a37026d2c3df05e6103c2068ab11e52182c6e08a19142628744c3892317d226dc6718a3720ce408c8548f630c36189c85b4ce386f2338a625cc85064d1b8e5df8c4b1b4902b61d383df1042087417980ad0ad221d4371861b0c4218b43138e491d8a3b0c82090bf1432284c4918939064e3f241da4ec386da3b0a762c2f306f23b1431090bc9c933ca455a8ab3200e43a2371c3df05e61b8c80c90df108a289c5128923184e28dc2e490bf0b020dac02f832b0392392440d50199e5228dc2e4838d178b1c0440d46e386f21b8c86f90188dc70bcc1bc8ec507be103c20686e3156a17ec5e28dc08dc70de4371908f1082289c49189e321e1423e17983791d8a423c2e2881aa1df157c2c8508f87be0bcc82e8e250eba1eb43ad8fc28dc70f7c17988110dc6421e4938326a1032fa4616cd3d15751b8e48f8c2d0baa249448f8929112224e45f48a1f0dc51bb6000803f0dda096a824c21b0fad40ae16c87590fa5405e3ab87d09b5737046d58674978b28645098a1d124624745f489b7064e2efc7f6806103762f126f8c01b05e604cc095832b1b4b0ee40dd825a874f0e9c5294d0f81ea03dc0a3818a934315744aa43a7843a02b44d083a7158130762de881a920315542c848e5a0362a5a1d3c869183a343c55e8a27125e0bcc5588a37074e186c3138ab3215e16f42d18f29150a02541b68350874f28dc51589b7145227b45138d7b124624044df8a2505e60e9c472879906d617446d2881b0a7a1bec55c8c7b0d2e272c0f889550aaa1564846896308f523963cc8a2712463fb451489ed1af624044df82f311ca3f826d4c0b90b7a36a21d3ca3705e6103c2068f29071a0e9c3cc8df10a7a2cdc2e8881b0df62ae463d869703e23e3e84689549be328dc6d2c5d110361bec3eb8ab9043231ea1d3cf29081a103c1798fed1f0e0e9c3cf88e5946e0e342e8881b0df62ae40e486972062320419486bf0866421a1d3cb371152407c47283a69a1f2af4622861b0c4e28dc55990af202d30761798379157a30745138a291456261c49189ed136e3fb467e8ab100de0ca40dc81bb039242048478ab908a6343c316862b166e1e8437d90490dbd343e03783791246261c194908103922ae419383d91a1e436c7f24c1d85e6315c7948ab1188a186c3158627107e408c55985b90b46167c05f847508fe003c0c8830f211a1ffc34a8c1c93433694560821d205637c451382f3156a28dc3108fe10b920e3440d89a10df62acc55c855d1f1d37c60568df1043940ae056821d10d203346f88abd00321e64512837905e6171481586fb21e540ae55e8a2913da289c6bd89bf144a0de4179902b0e8243bc879cab903921a5c57950ef88de1b5c25a90e18d2a2f22815c7d10a7612e4229846f21e937c64348ab51be22af26d2cac11b4a087417980ad10d243844218a27145226fc491892f13da2af48158a370b9216042be805f21de2a141b6834f06520c9c10983d91a261f4a877c4530b920e3440d90ef21e60cac1ec88390e821b3c87ad025157140ae17983a10b8a0de406685810afa303c02f8f3906520c9c2f981c907b214bc55c902b107143b678f85f2a1c302b4870821c9b4b08740568da5144e28a449189ed21da2b041bc840f05e621a451b8abd0b92160402f87990dda43cc19583d907ba20e4824c741209143ce1b581c921e3265c55c46ed85e60f6c37650ed815a08746d28a2913da289c4918ac1081e0bcc4348f29157a43b451b85c9071a16042be881b00be43be193832907b2072441c86cf157143b67f682f319fa1e64824874110720f6419390eb80be2fea872c5c5219d369687590e50c36189c41f8a371b4a39b2875c0cd21ca186c3138ab321d338b479c85eea1cf14b427250e590822b04870c8691fa51df63be85eca1a71d8c36b421d815a08744108872a18f21fc81150c18dba25d439e50978c1a01c46a34d0f9a1e15ac29f8674a10315ec2bb86091a1d3fee18887fe9f8b17f47e24f898cee19d40a981810a7e3e2210ecffb043a2ada81fc30f205f1ac43ff500b861e2e427e2c0ff0bc5087655f80ad043a21ca4e6cf390be5087610e8a528efb05c42f943a79e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x43fc2ec83b50eae04c430b402d85b20f7c179802d074e0b6438d891f0e211c6e6e0860121491c4616c8dc10c2a281c30983df104e1d0430082f3177e0c9c0dc856d215605741da893d1226239c516869510862ae482e86d8805b00b4017863521591b8e0dc8dc285b30f7c179866b05b21b8c1d3ca191426248c49c8be9177e3fb41d983b52232210c0dd815d074d1b8e2ec89a285b318d45f78cb7134501962e581a3107e2af433580650e36286450d8a13137e248c4f68be905b207243a890b121ea40ac3e88b5f0a2a25e42a042d987be1c6c50c892314262fa449c8a1b13da2874371840d0cd623543ab87590e8a0b64388863520463f0c48480711be203fc09f47118cd61b8c38d8a19143627b4509893917d223543ac875712460de441f861b124a18e43889048924b28dc6078f2885b3186c30082d891ab0f7c4918987107e1f4428a90231d8a1c442ab88d51ce640ac10d90b116bd235627985728e23103c20688b9135e22cc17983df124620fc7629023130e18f42aa88e711aa13cc3888579208e1a9c034888291ab0f7c762902b21451c4600f87108e370f7c41387510e351b8e41f840d07be0bcc503871b1432286c509892313da24e45f48f87177e0c9c7f681bb00d2235449287d10eae1d147e186350dc524964c3840d081e145422a48d585e60f7c491832700d23fb47c386010c261b8c82390cc8e37186c1ef8dc1104e18043a282d995723ca455d8ab503431aa43ff8c6b0bd9019655e81a3034220fc1ef82f30e3607243a888271ce6286450d8a1305b226fc49189ed17d21af4812832b0fa21454279902316be019484a471b86f220fc1ef82f3146e2ac446a8a191246160402f832b04361c6c73948d595620f7c413871b8e8a2ae4794871b157506860d18abd07be0bcc55881a11432248c84341a1956220fc206861b07be0bcc3358dc1104e43fc3ab87450dda04a47598131124a247c5c189390772235431c90231212096c0d0819b112e162c37948d5956638b45d980510116401c79446ed8c2e18d47e1421591aa26620d1c3df05e619ac55e81a3108a289c5128923184e24ec6e0882721fe0ecc1da87570e8a04c444488ab16be23744878979042a18043768b5304b600ac5edc5411bc52d4e49181bb03420cac2b688e68ddb00b401786ed021108560988cf91af60bcc33586170f3243dc10a41a3957a36cc20683df05e6370441390ff0eae1d140d18607225e22ac67c879f121e21045138a251af624ec87b825b0772085608285dd224e21ea0d1c3df104e1d143ab90ff1b82068c206840f17b618548988da5111222ac46e890f0f3e210451489ed144a24ec5138d7b05e643dc12d83b9021201a4195821504362d4a5edc2f30cd6185c09d81310f3221045138a25124635ec49d832b21ee0ee4839821b042a1e7c4208a27145235ec4f68b538fae144437841a3881a103c1ef82f316a628645098923127224745f48bbf064e3fb44208d5303761e7c59b890904b60ee4096803f16be40dc43f86051fce068a5a9c3df104e1d143ab8dc121fe10341798b531f86229c455879f121e21045138a25124624ec5df83270dc606ec5ed88830ac6449a5a9ceb3188e247a25fc9ab208212fc5a945d98c6e18d41ef82f31b8243fc2ec86050c0e0ed45af8913166e28b488c50ab87be0bcc85690c303e64462852c3df05e624e45f483b522322fbc0ae90b8a0933f0c82490b0a147408c17990ab1f851c4646c82f3003a13cc2bc8069206e04240d083b8897f12fc55f83df05e60dec4028a031402309c490893b17d2370441390ff064a44643ab87450376315c75982f307be33e437189070bb2428a25fc3df05e619ac589837b20523eec84f8a031402309c490893b17d237044138eb309fa22ac4ed875f097e0ecc3888842897f280c6138dc107be209c27e892106f63acc207840d1f8618d485284bea26318543098fc2a25f18143038fc2a25b284c48e85e0a257244c50f51278d42239a4d5c9ab14a53de65ff88e8935726ac8208f791582172c8935129a2522aca893c86b0742186c8934e019c022a12894c6311569449e3468833106e41560a4905385460fea6f1cb372046378a7f0cc9d0c793de64d590411582172c43583a11ef22ae40e48fe11f6a3cac5428a2706da414a7f0cabd1ef22ae40e4886b06f241546224f799fc221ac35a9127144e248c179881510320dac7da8f791562313c67151279082417440a4ddd839237724d5c9ab14a544964bb8540a24719343248038a243340c6478d52a23f2ddc46f511d93da1f4288dc5c30b01446620691178f42210a617c77f185d26ae8208ac1205a26ac5a951158f26210a889c899002544462a0910f804225f2886c5e90bc2041407f85ff16ad42c617983dd216143d622c8753204941868028a849a2717fc2b94c118b6e40125a9d02d157a43d455f49ab957a2d4c608861b1e522afc51b837b100a173450189211fe226ac607d005156526ae4028a0913da280c490861b05e619ac1d086311356303c55a4b53957a0de45a98c11a0c230445004b5386f2186c179883f157e20145018a0914022fd449089ed17062fa47f88cfd221e2acc8888ab119c601bc1ec83290376344c8118b532219344e28a8d130fa144462d9859f219e11d46408ab8a21f33f430d82f3074218e43188b53156a) (ReplayFast.packedGroup 6 0x490e149827298270dc41788c129bc7144c6f1524186760cfc1c881e6a47f189c33a523d90c220ca5aac45908ae2d528dac2b7236948ee5e98477099a110a91bc697246648c41579236a473165428e8592a4632ee44b89230a46f3ff459b821f050e2d7a157c1f5055e1baa91ac09d0b26055c0685233838e48c60de8b56a45f18c4622522d83860bd4194522b8e024872914d1e706c5489e0608362a44b1c0c5e04e499c922efa911c85f10a948860b680c4a43f18c46a9521d8b96205290dc55d0c3a164290cc09d0c66410a90bc6071051485631b8844a42703041b4521187ce01ac19651bf84120b348df520d8aba4832907c53b096548363188592a41735ec63d5209883a2152903c6970dd548163188844a407217c42b52018aba18742c951ff8c16356a8fec5cb096947ee2aa8954a3f31a848fbc6a3110547d62f691f38a6e1cda8f8c7bd0cb2216a8f7c15502ae21128f6c2c105d147ae42d87dd10ad47a605c85b718c9479e16582089d271a5437583cf1d2627228f2c2f712a9478e3e991e1998e27aa8efc163195147760ce81930649434635490d0a3b70bf42ad8954a3b31a5c35d51d7813e410a8eac3f1067d474e3008828a3a3155c3008574a39f107c1e751cd80d222b28e5c60b1b8147263d98878a38f16c42c151c584de0f5a8e1c8f3039d470628e86e8a37f0b1439c51bd84de1cfa8ddc2cf085d46e6137841f07ad432e0538350838b071486551b788ae220a8dac87f1bd146ce30e8d5ea3631c0c1cb498b80de262c67851af9032205437e8396931f155c6788631131d46b68468b36a35714542a051a988260d440b08844a34f1d6c81291a589f220928d1c2c504e943f61f290fca343104c04d8350a33f201c6b1cd630b29467631088450bc610148cdc0fb07a1251e1f58889128d466634b8e1ea32f184c41251958e8e28528c9c51b232310d426450b38c5242ca8c7c0a70b2537be3058deea31b22244a383e8a317196c2f6518983ee0dd461ccc391009461e3c88d858d3e3612763c40f1d8d46161be8710a30721844295181827a04e46a3517f8f3e18ac420517d8f32211a1e1c3c304e545ee3228856a2f32234413517788223b2c421517584de1ce28b9c55d16611ade613882517ea255435b8572a2e307246a0516f82ee05c41e9516d8c9e2e3a34dc69b0d3a21ea8b5c98b0af545a62de83951031085610a80d2a2cf1a3c406868a93ff27fc19351658c262d5a6aac55500de35546af516381f203d40b3818aa2c342840e581c300e2457e22c845716ad457644b8a1296df15546af8b6f19dd456e0bd8676a2b314bc2f9515782de109a340c18f03121a040b48856a2ab05ac0c551538b5616028a8c1cb1a75453e3b7876d005145360fb86a106a60294441514b87264526043833a8f170094011878aa28f11dc23c8b38a28b0fdc1fc8028a28739a48a0c837227f20cc1f983f5227b1424014513b92aa26427dec5571f79449e14f9126a27304542f95137888a121289ac5510d2544ce3128f40a26325544965127828a100a88fd11f1965447614b83d4a1870f4414a83d6882f0bc434b8cb303ee26ec5dd8b4f0dd60d4c1a7815f082d2f8e3e88be3100942e60b2868a85630ac40cd8258a16331341ea82c71da942b60f086d8a1571a54853cb8b0d75429634c911f1bb9427e41988370546427c014850721471a24349816b0311427e0a58580a0e70e1c5e1836100a2106c0625061883a0f3a824c4ed08b540de88f86baa0531dbc3b68339067a052c0144b5583862d52798c3e51bdb1d744134d218d3a0bd44aa49c78ea21a5c3cc8d21108621040b189c71e621ba46558ded139235ec27c8c63184e27ac5dc88270fa204f41448cf90a2a22ba798c7991a42210c4e388410d2e1d4479889eb13d226fc6138bb90d76209441384f9027a0a247624fbb870e0d82798c7991a42210428e8843138e058c34b87510fa222bc45c897712ce3cc435d8b771436209427a866d0a813cc628e843309e611ec31385409a431e6434b8751144e289451489bf1af6309c4f68bb90d7631ec6908825104e1f4c14484f9055604f44404ec596be37a24e3c7990ea20adc1568c7b138e1f4a5fcc3df0c020c9c5fc85749be305b40614de98a3a378e0b18b369b870d4415b83529b67018417b83269b4b1bfc00b84b496bb1a7c5ae4c6b8da21b4c2854c5f8ffa3cc2623c46b1f912cd6351889691ab18d464646ed8dda2afc1bd88d5081a103c59a90a68ddb235482086ed188d315e1bd90288ddb19ac55f8ab10b8628dc1bc83df1f76427c5018a01184e24845f48dc1104e33f427e8fc30dda3232623c8d507be40b455f8ab12052433c55c48d58e3641045ed88d4981f18e46464bdb8b962d4a5c5c4530af92d4e4378c5e945b18d442049af8eea34624d5c9f5180d268e2ab85e291ab235455f492580a2022a46ac71b208223541bd90290e364104560886d1249266602f8522924b20cc3ba8ab891ab0f64560889390da20da38dc02d14a51c460378ced097f2e2c19343a7832a09f412d42d9a23a286a0d1c199039d01962aa8892805b26ac82084bf03462af403285cb1bd200b41b6837905b2186c3358dc121fe184c30a802116be25f41d3863b0c722f6a2ecc5410fad0e9e51b906115650b6633582d9144a315a16cc3df05e6309c49d8dc1104e)) (q (ReplayFast.packedGroup 6 0x28644df8a1d0e8e1a646708d0d0d7a1f443e98457032a09f429e82a91e8a2cdc4848957211a21fc13d84c9020a019c7e283e30ce204fa9dbc29f079d067e0cf825aa76b33e44838258a76718ec422815f0b314ec63d18a78a75f29ac17c8a68a75b2adc55e8ab915622acc9d5c6970c161d449d4c555274f457441253a595522a94528841715054e8e55281c914a13bee77d8a4ea74305cc213539f80de4d2a9cec057023d4dde42b937710a54e6e3a88ab8a7332b3c9cbc69719c1496e92d8a7a9d733ae4564860115cd4e560dc81ef05a609029c9c5ed2723149427f8552a71f0ffc2f6538d816e168a7d0cfa11b4d4e2e1028360a713062c0c68147002e03d29c3c14b08054e161c583d7035a08229bfc42326fd4e0e32e93818f7a214a9bfc7bf10a94df616787c4a6f712d425b850508e54de61608246a6ef05cc5d65375859a00e294ec0c10b45454675c88249f5f1fd47d746ed86321bb2016c21100592fe62ab8bf88e3720f438d40ad863202b26aac6af2539285e1788d548e971d2c8a847c38622285a3e0c7c1006e1f0a129c55d04a544362ab910c92970f9c4a546ed84221bb2016c83d00592fe61798bf88e370c6438d40ad907a02b294ec4cf253941ce1869072a2e30dec8b84d5586de3552507c449141d3be63fe8ef8a52b1a6494a4f338a6e3cca697c69f1a5d4a463589290a09310d48245061861a418276ec2811db93f463558fd09feb0b147fa43c383660f0a921c1a7248537c602b8df0a6e712d429384b8a443015c910537183ca1b729b7c38d1bc94db617c8352a6d70be44fa536988163d429b3c0bf24514d9602f833aa6c700240ed8e52a6c30c4c3ff535fa20a3f0a9aec6210bf619d29adcbf51ab54d660308328a3c347843e85357861a10741b05355860a02e41c28364a6a700240455351860a394c64b80092451088e50c822314394d3e5af8de2a69b182c6da534b87be27fa9a4c06f06de0c9a9a3c38f06794d1630e85e0a6870f7c41353419c5a01445d9533f861a329299ec9f71abd4cee0d381e6a6730fc441c4bc9979212c23eccf450fb14cde2e38580a66b021c2c2533384e21ce2998c3d922f14cbe043833e9d7f2fd46318ebea65b080c1b0532b8012024220bc751082d4ca6457913388f244ca993c009264d246e48d82daa64f06947294ebf9d7e15ca992c2f106a54c8e34e81930d794c8634c87431a854c7e3158c8ca63b1ebc42182b7240d37b61f08deca497492c2be531b88a61aea98cc1b913794c5e0dc8d42937b200c4de8a02a49b4934401531598c61aea773c2f11dcd4c4e005808aa62335f4423530f9b76210a7ddc3051f754c363a386991a161af4985c3d903720ce2984c1a503cd4c1e3aa8cf8a60b289c981c99320854c061248247034a07aa97fc2f1064d4bf6303860516bd283e2348a0ea5f7211497cc15f0b254bde30a8828a5eb0e3440d4f9586c63e541b352f38aaa32f2978c6b708b94bbe0d683d68f431e842088842a5db027431d8592a5d71d6441382850fa531066578be918814ba60ed833ea5cf1ebc42150f3900618c487952e588a61b5a971ca27144a261c613857325c320942298cc49907320c8e850a98c0242a295bd2b714054b7e28985210fa14b7627085eca5b71f1c39c52d98d3e1c7a96bc79918e9325e19e80511ca51c461be871100de325a0bec17d0ced4b562268484a5a70c044aa52d190c220da967c36904660d8a966c74319554b2e4018b8d0d7d4b263b28d18a58f04741ea4985930a15d2962c7470d794b0e4618072a5830f7c19352bf8eb6209295ec60510493b5e4908c2707ce3b5c196510fa21e150a95dc557197933863a88ce0a573182c705c7451c154ade61392b58c022092959c60b1b994ac62248472a55f04742f952ad86da3892955c955125a2dd2954c55d1f22481286ec2f521b94a9e07c80f700a2032a952c7410fd94a8e0438580a54312dc89b84b8a53f00c447e81fea53b1db423387370a6a114294dc30515094a6638192978716205a743c3f11d0d4a563a1871c93ef1fe44fb529395062abc7018aa6a45348a41b2529184e21cf2944c33d0672052c944528f860e0ce4946c3ed07de00a2945c3090d5a0cf419c86d90db6052c2849289854600a24f2c8b913c94a1e1899285862a003a941c26f079e0b3c39c528182ee00e288bc11b00710ab61569116a4ff2094414875707c633e293ec3910726006293dc115029949e600c84b2a4ef1ab436e52758b5e15f2804c563201149ce1839148a4e325042f089a3108a146c0ad803f025a0aec45488b3166e23744419095020e0bfc4aa526f8c42200c5018a0114162fdc65e894117d226dc22c89a3108a419c33a815b05763a327afc5e90bc2056c0988f5ea4db20dc41983f518c149ae2ab8b309c9b39345a252698aa216fc344494b87be0f9420a894b19f1499e35586ad001d4996184830b001d498e01089dd0ebd49864028b8d1a0545668ac85eea3330bc48cc525f8a7e182491f525d8296022a92dc79114f1496642b8f0906d134966928a9ea1df10cc877441786da105a8b0d1611a8d3aae6138955104a3b4421b860f0c163aaa92bc80313ea280a92ac6311081494e28184e4a4a31a647e5524f8b8e022a926ca0318c64762925c45323b1492628084e287870a541e1524785360ba2922c145023d) (ReplayFast.packedGroup 6 0x2b348908aceaa33260c4c48be916ee211478e5517997a382c586551395b62b7c6818adcaa070c4c5c886592a26540c189800922b20f341e081150bda1ffc26885310356214c3839476aa2b2b645628adf25722b72a89d51309a25122a89c5f1078220e2a81d5030da61ab432c841d062600dc37f820d036e0f342f7551185e2461aa81d5030cb2543e2f6853110a5542e77f950aaa1b24b45018803152a291c7738ae0aa17309ca84c8252a0f2ac4a82c60b156d53fea7f8a7caa0719642f688790cb21074189803508a6137c29283ff0b7e16043ff868b27ca021c55f94ff15823bfca818b7721562ae2a81ca09100a54061b88a84a9ff29a453d8a7914ee2c8493054fd89a20c4c00485ef079a0f0408a883910e21bec38387ff035651daa7dc3f5005153e627b9426a9ef195c01c54f58052136479a54f3860e1ce43b38edb27bf4a349ef54f182e605b41eb54ef82da015c0654bd997b2481aa76c40708122cdaa75c7450f221a7c374871f11622722a74c1f50f4e1baa7d0c69f1f41475618391d4a67b2644496933ca9cf456471185f2a9cb499419f499993321612a71c83710661dac6178145029653868ac85f31c461612a6fc7ef0fd20af414886f905cd53766ad85730aae2b5aa6dc033006a1f12a6cc6f92159535e1808896a9ab49943ff54d38ffa0cf22d8c5b125453e0e04391c681ff03fc7c154d187fe12caa67c85f25f95336059805ca99702c41cf54c9884a194442d54c782e20c341eb8895052a09d2895c3df268644ac1da54c591ae041aa61c3d7058a0da2911c7bb244553061ef8ebaa97f16b49ee54bd840a0da2a5dc1c310f552e62128038a96f08141b340dd8b0a03742be54b58cfe15f2a59c64f230538eea54865f1c7552c601c8483291552be21280bb06d152b621280b506cd2fe60378a9b17f22b0271dce3b2951484e2129212a9572bcc5014ba38a6e05dc5d154a9817e16a2a53c7f10fd20a7417354a591e6229aa51c4e127e54efe9df83cea94305240c4549f90f2215aa4ec03908464dd442d549b848e091414c82e8a9331ef442d5497860a0e0c9c55495805211c42be54939ca65246046802303cd523e6138e96a91b108c1b0548b9c7a16a2a44c4810b41521e20e885a915b191c45654858f6e520e17187eca90306bc0d48242a8ff1cec39b81b504e5358e2aa8d63100551f672088550f7200e2a3dc083067551e630085e6a8ef00dc01a80290242137ca3a82eb0f060a92a3ac7e70fbe0a92a39c5570bee339289ece2d24ea052c89e54718bde17b408a84d9005151be2e88cbaa8db0e341c58018a8d716bc2cf4ed987e63b62a34c8611da5519e38385c50716206aa32c383060a4a22a31ca3728c30ddc542545f8b8a1c047074bf19bba2fc44f1545d87760edc17f830107c60f845ab545b83aa1b6a447c7a3111e3472a2cc1d306714bf641b8c9f106534965448d2514ad44be1d4871e945b280c5008c2717d2446497e912f0f3e28b2897c40f21fe44bc457927ea5fb28045f491191406309c87f884517de18dc4578b3725fa49faa2bc0190961515617c89aaa8a7223475d545184da00e2a27c7e50d1951361ea816f0241512e3e2885aa89320e4a23c3f507e600a2a22c83710660fd46175443806a3c52a20c85f24d950fe19c8d9d067d50f63c88adea87721b493654398d32342c3a38ba4a86f09941e7543590aa215c1648537007150ce1e693eca8630dac19e8f54a85f1ed4a16c7b7007150ae77a87370e7a0b243da8038a85301ec99b5427851a4632a12c5590ab62ceaa11c1cb17720a341924d75871235d2a10c7650e75507e0e9800ea58b1a64962541d853e07aaa0dc30d182e192c2d580bf0182216c2cf85350072250c16483d7028a0482a0cc3891fdd505e150833ea82b196c01c541390aa4dd41b454118a121612856c1e1215a1b6c2849288a81f1674797540d83ee2a322d3c64b1da6214c1678427274205a42d384910d21502e4378e38a813301490248e38aaa15d433b8cd50266033c0c080731182238aa03c60b19d150165a28738a807167c2d485bb0185500601484d50bd94ffe29885eca7fb168c770c0510185250e20f83cf0592216a44ac1771dc10abe1b681f70d2e072435f89bb138a2eec5a788951252481c377834f06a60abc10f83250652147c0af8285027222bc4a153fb8d2e4b2a9fcc5bf0b014fde42393f59afa481a988c799262231ea9f9c73d0e6e0b2413953ef8e6e4fbc39d53f18f663cd439d885527df1ac49f6c2c704e539367268832a7d70a8401453e98a5a112c27148ad89b203f6014810f0bdd019e5af887f00ce03f445653e78626003a937c00b01892fde5fb85f70aae1e64937539d82da4e729f2c14703114f8e3a28a78a7c305dc72253df822a0f529eec4810b3d4f6e53d8a77138e29fa9ecc37714d14f5e29e87d09c63109471853d583ee07ec0e653d38d3e1c729e8c2b1120e33e29e7c0170ba54f363dc8852a79702f4007523f8c16189c2aa8a27144a28ac4c38993184e26dc6ad8d470b222094414923f08b204e423c875d221d4f261ca8ecca78f289459f53c5813e28c26abc6971aad4f0e20582f906ad02be057800ea783012c08353bf84961c7a9dec4751a5d4eee2da859ea773255451288488ce336dc674413f8c1633a450d89d717522e9c509891d13da))) (q (q (ReplayFast.packedGroup 6 0x388c2f6861b022a0e8420c82c1058e1014229950b2b363f1cac287032a53567c5838b1d161e2c5442287432a51567e77f8ac3108a289c4df959d8d762ae2ac2d53315862114ac28a27137e54faacdc46b0052075c1525599901e3c0aa85d53d29ce0f0441c82311c4617b49f08039083e101456084530c36542c561553d84624f84a9e8038ab233bfcac88b06ab2f209c55283df14ed54f6a9e95718d625452a9ec03319360024ab894e6993708c464d953d0d5a1b4c5ca95950072046c0bb85f11c4609c439c86f70f8d565618982cb2b2709ac0db558b884200e2a9ecc9b0462101422983ff252217b40bb8039083e1064a9e87070e02562c30d8fc71f0256144228a27137e1aec77f9591961e1d0c58a553d82ee00e420f958b2a79563e55f958da8c62012ac5c839078217caa9ed2910c361014a9e5589a0fe2b0aac3c36b0671561652e8b01151e403c876cd7d1c053e065338b1d16222c5c54c8f1d03ee26ec5dd8b5c993700340048c9b0d8a11cc1ff802521da17b264dc231094a12842298f810da61bfc37d86f71936388ca8a803902ee54547235583908a210c3cc952caaf72aac54e91851469545616782c70e71326e202957b0bda186c0bb8ba3007231bc39b82c7036e0bbc184830f0be603ec0a281411072326ca8a8845144e31647ab8a63155656060168a7caa2b299c58d8a8106f6299c58d87191531326e0bb84050c8a19541cc92a72aba29b4a8a950d2aa624ec64d4f81801a11cc1ff80252af5323e6478b1a91a33f1c30d88d10d7e26ec5f48f8091a32344584557f85f22a12abdd57b2afb05dc0b785f0aaf7002408f85f2aaeb55d4abcd041155e2a944e38aa8aaef050c08f5575a0822ab2ab9cbe9201d51de0e981b6846351dc118803500124564ab8c11f028655be2508580aad72c1cab58b14aadb0bcc64d556b9a062c3aa3bc231006e00d4a3b86ad084e0c3c3ff55699006280c6138a9b2acf2aeca608a6caacb0ce419f838527c9558e6658abeaac303d407b81470121557e34f86eaaa2f2b3c2aa8adeaa2b4ae4a8a880314062fd44aa95571cee545c5c38576aabb2c6458a8b0f14ca2a5caadc7912ab31a7c8c455178c16545aa06d40d14b5555e5678a7b186e2912aaac88f1599554e54f8555153955462509078aa9f200c586554d8d3e2aeaa3bc231006e00d4006800908e60ffc012811f28ee10b2aa4c6bb104a548ea918acaa8ef19642f8423186262e44118870128ed54fe7e395398d7e3c6c53c81c914bd51dea9c9159078220e4118840508a654fca3b861b0a5e4a44a9ed54320fe323aa3bc2312a7245641e088392a7e04541e68009080a114c2f684d109be14c4292802909421c14aa4868928ee06e40eb8fc717fa323c7ac8fc72a79552601484531072101443987ef0532550c6479549191e3dac5018a0118c62fa4aa6900f161d55364218f712a973c6c55d5549a51e0dacaa3880a991f2c345828b19201e323c78d554794022fa4aa2d00f1575550e58d8b1d10062e3478e553d900a280c5008c6317d21afc7b8884291a33f1ca9e8f7125962342a9fd159022a00d432c8b4109a214b429284a1094a1c142cf953f2a83219c344553f883a00a40c585811b3a4a9c79c81d7251d54e6118870104621bdc118800d08e60ffc01385050e0a54e2a9dd53b150154f64218a27137e316435f880316092ff65fe8b1caa7317cc2f683c10c86196429b9538aa772c6c5338b0903924b2aa9cc03710723c92a85c845144e26fc62c8803161a3c6c5824f2585ce21cc3f74bfd9636299c5848f2522e22a02118c31304622ff48ac83c1022a0f34383846b2a1600a2a9bc1f7111d54d61c89458aa3b0e4419c550baa165472a99cb0714ca2a5c53f82af85e20aba9fbc1f727ed54be58e8ae30c4e2bf2a8fd51f15b5105e5338b091502105c54c552d962e2b7c3138af8aa3b00dc17582a497fb54ac5fe5503962e223c58554fd841a06da5fec2312a060034229847307fe009428284a109162ff4a7e5519911e2c027e3c6971f8d2ff6321865325220c4c2f983c117fa542e0d587fe97fb186c189800926c21a5441c9519011a0cfca858a7f162a2b8c5878b0715a629243a18bfcaa3300dc01a842f10ea3e7aa85c4052a1654745129519188a546ea8d8ae4aa3b547456752b9a5722c4a118c2312a571ab49b0551b95fe47fc56a52b9961a2b4495c8afaa9fb4a443e085388463540c8ac952f0bd61494250823129fa1a22118d5032a3645641e683c12a5e14b42f584d1022a00a4250859f09be20e4189840508a61c240e882a504622afc0db8ac11dfe54ac4018eff140654b46318f1d2156547ca89552b962e2b7c57c86272a5554c6570862715f554be8ac83c11072540c22992910bda186c89084050c363bfca958abf100654b65018a0118c62fa46228f1caa572c5c5858b030d322114a94cc8f0d75546ea81800d08a611cc1ff8027094a546aa93c877106554863fb93acaa3f189c57a551ba52217b42f986530c860f341e088390c364484384861b2a361014a8e952103722ae434b92cb2a3d5486202861b2a36547418980372a4254960d887feaa433bfc18981b70d2a5482a91c60b15e95486174823f06d62ae435d8b771412202ca8fc9c71635547658b8b0315be2be491f8844a2432c5458e8b0f22422c1aa8dcacb15aa) (ReplayFast.packedGroup 6 0x594e32a9649175a214ab28cae314fe2a5c7738a48ac9f4a1c3ff4ee98cb21ef4774564dab5a0f52b25c7b30e71592632a859eaa1b0c1ca865647aa2a09a439c873d2c8b137c3e35643a5e62acab20d291001d58fe1e48ca4ac7b09c4007563b95221d145495639957658de6e68abcac6b09940075633860e1ffaaefd5df15c958be1ba8718abb758bcaed8824ac63200cac0562f9b8229ec6e68a78a2d72aac53e83df22d558b619f8339070a02328b5cad11556298c5238a7d00de0de4179916aac570e0cae35629859e214ab13c1b7001d589654e8ad50e3629ba604cc091ab5588e17c9186ac430e14ae3561fa7464b2a9fdd041154a2aac9d193faac3b3784007561b9bc25866787800eac2f0f7c536561580ba003ab09c7bd0071583e7ac8abeaa77583c66495912a753fe67fc8b771e3558466cc811eac1f2c1458c8ce11625583601b842cac17270c5bb8bff1412200c5688d5b15c1581e5698ae325e62c62a9dcc63184e20945b04f33abfe5822597c3c90ffd234686d83f307ea0efc01485010e7908c64688b2f0d8a545479982312c0e05dcafe95d6aa1b4a3419f4b2faa1a4f847999607165e57f41188461001d2cbeb03861b2a1a4f8479983a111a208c42028453006e0b3c20f82c70832545459783cd0d2a1ff408e84d907aa1284245849d28520f6494685811dc201fc5e380290cd20fcc851953b0e021c1ca998417108a2894613882727362af220bc417162d54ee4388705157e56345008be9108a54eab04cb79001d581e11888d11e6656965bc95faaa1b569479943cd8e760f342f94b2f859e2cbc0074f3391a2543436295150462581c0bb8f330071581e468950d0d8a5454b02ce452c073bc401c55fba5ba003aa86d50d27c210b446893e12a1a579e5a18038ab6b56d42f7550d84622344afd93e108a600dc16782c705825454af28b2f0d2a1ff426c800f0942122c24e94290b0254a4040805100fe17bc5e3861b2a1a19a4b01870703d2428c43595e6ac071604028808100be0b2c202960310720f64214836506d6310c55f4f5b9eb6289a621cc43097f2abc540880505e612fab01d603085154f65828b1b2a7a2c62b01c05101020b0416382cb06ca579c11c839eaa1b0204a1482c1058e1014211884f1066579c0dc81e90e0e58045828a7d0d7e318ca865601a5962ae2afdc3ff2afa579401c85ed1e6614dc958802727dd57961678f4f27dd5686ad694e6ab3735f480748d184622344369959b2bca5682ab9c8032ae62802ad0d5a12ba657ec21755e5806e0b1c1608e23255e17cc00783c1022a119caf255ff801e57f601c852f255d57ee3628dfaabf32de4ae485ecab43107c5b6841f2ba62de4ae495a0a9832aac5868b191626530453e4da186163682ae8d5170aaa5742afbcb0f152e380c53255f59052182c5668ebb159d567eafa959f14e157d6717871b154e554c5418a51230e2aa2acfca7b14d629a453c8a6f2b3e2932af9c2f3225557c67ab9580abdf0d04a9485f2a5274a4c528558195562c6cac08a62abdb1e6455455eb940628046138be910862abc5888b1729822a02adfcaf915ee2a34ad38a5aab37566c118842911a21b14adf84692bd33fec00755e7810201fc1fe95e5854a00a2adfc8d10df656faaf1caad163a1c6c53f55df953e1c6c53855d18e8a2b72adfd5bf0c36566c20295df2bc62b0c83f95d0abc7566c118842911a2128424584632b861692af0d0411535577eacd88d10d8a374c21455dd860a325c1b255bfaba6566cadf842cabb72a9c3a28aa8abb32c443a28b16ab37566c46886c50cb2388c11887ff0be6016caebc463001d5756aa98a9f1abe28d2ae9c0351c4655f2ae8cad115562c345708a7d05e615547c8c69f1f22403aae7c69f1a7d57368208aaeab9700dc213559b91a21b1411887ff0bde17b402d95c891a32344118959b29cd5726223800eab8f0c1419e53a3a74629aa241c5ab0b46167c01c80bf0906003aae2c081001d570e05f800eab83539ca948580ab7f00dcadece230bd956ee02b80c49ff328247fc55b9954e2a945559261155156de1c7833a91a32344a73816f2b6b54a4ab755b38fce1c140f483fd054956c63218038ab5f17ccad6c11d001d56ae5128844ab531acc6fd55a783ee2d72468c8d12b4b0ffc11885f32b3704741e5959aab472c8c55f48d191a20ffcabe842d07fe56865a0803891a30ffc2f988d100663664a85d2451071334658d8cd116122c446818b1691a30ffc11885f30bda2344a85552980a655daa85c3ff0be617b4a85861b080a114c7e39528ab37003c22487feaa17108c32286552a161c1cacd8aad161e2b4c58a8a9714ca2b8cacfc2f90aaa461aacdcd992b361124007559b8ffe0bbc9d6550b88a64ae67e38eff991e200c5018c631dfd323e5688b1915c2155495c48d18066129425082c1059e127422987ef0e0a1c04202884f191e186c214950b158621cc4688305108a190434281b9144e3164402836b2b3603dc4d680531ca5566e02b80c52aee03e277fcc2716c23bfcaa44b61960e2c3c5b08b14ab0b3bfc41355718b4a19a2a9ec9c71625542e6478fc71eb22ff44028a031402318c5f488431ee254fc5604c9b804a009c200423184624f8401c953d2a1655c464d550b8d5a1b4caca4c9baa7a08c464d93e10072107ca7383c11072)) (q (ReplayFast.packedGroup 6 0xffc01c96ff09b254f42c097010f1e0b3416196eb100a0dac11f97030052074400780550ffd5c0e0a388710d255c06b7f84d927f61ce413196b8adff1cdc164873cadfb17b4ada83feadf70dc41be8a32adf32a9459f8a8e9b9719142f685ef094212741ff868b02ca56d2688c1bd08a63444a9e88031406318cb658dcaadeb280c50096eb18c62fa46e596f18f322a4c78b8aa8add7280c5008c6317d221046e5cb090d2e372ab6cc2632dea003a139c47307fe009401385f30efa4e7478f80090b4a3c4c334873b006e09cab4fd6e10071344622981bd2d86344425096d90916127477482312dd65bc4235865b2d3d5bc632d8aab160a2db458c8b130f7e1a5c3a893fb0d7616040078b770102286c9a18a7caddf1efc7a7569fad3e160402f96ef00525bc466456f5840206dab78c23118c6248401c87bf05be098cb7082d1045a081415293af07b25bccb7b96f5152e5bc453f56f7951e5bc453b56f58ea242aab79ca9314f65bc61b88326addf01fc01c87bf2ddb4fec007569f8b020204044802900721efcb4f56eb8cb60ffc01c87bf0e7650d643c9434add32b8c5698a7f186e2922b6cc1bd2d865b649c7846b09423c52b73c1d1036d5b9601987c71fe93c562f684df0b0256d478a96a4adc72aa46e08a7aadc31efc1318738adbf00e4b6ec119001d5b6e3a89342adb306f4118949eadaf17c43458165023d5b56add8038ada71aecb68cb332685565e553934314f155aeac888031406318c613956b0d76565aaddc20506c20da41c495baad9f216cb5485ecaa77564422983ff2a7617b2b61d6c3094259d2b66c1dd06715b2e55c96c995825b1e4e38abcad8b4d0c53a56c388e60ffc01285ed2d7b17ccb5dcd991e3d5ad64e38acead5b271c57c553b9f8e1914647953b1006280c6318b610d76548ab3ad6952ce95aa62988e22aae3191cad84d118e1206f63828d11091612840de8d371fee20e43ee886d2ae211ac8a295e0aae311cc1ff8025004e17b42f9877d28fe3c7c02b80372ae15a861ef83b8acff1694a65c051001d4fee35894510e7141ae35882670e7906f638281bc9feb043c08c96b49f2b0da41b094cb001d06f68358d11094a12847ca81bd1fea1e3c3be83ff0e5e16046ce93fb0c36191cb0d96c0a7f717bc0a18053273a059407b961b01153fd60de8d11093a12848358ff508d64fec2c04ff5806611cc1ff80270bda191c79241bd9a2250bc688906b1f2a122c2508231037a11ac2c096b109be5aec35887352d5200e4105802905c20b420decac108a611cc1ff80250bda17cc39b8f1f0c3603ec6fe939d0d2a1ac401d85a52d5a06f49d78f2b144e2894b0788e72cfe554a7cad06b1a22122c25082311fea11ac2c0899d2d663e549fd878f0fba5af432396a0ad8341045558aaf2d7f3d6463356bdad065a82b5bc62718cd5a8655f880314022fa4561942d956634a455b53fb88a65a9432396b727f53e5668884a1091641ac4ce96b304623fd42c096b109be11ac24e95b50cd250b4b5b96bb07fa1ac439a96a103d200a4a3a82a50d26428c17080d901ce3e52b5dc73928a25ae41318038ad735a9c01456b781120204b5ad69f00515ace2d287ff017e392ab58c5ed2d2617ca7fac47307fe009401385ed0be605c46fe939d285e1cec7fa8368ad4b17bc58f80532d3f4114007506b894208c468887b310aa41ac3fe8f0d0e720ffc0d9961f8b0256ce02a800ea0d708c468891eb0cb61ecc42a87052d4a128424e95411582122cb2484a50ffe1a5435896a922aa5ac41cc92a720d611ac2c080292a5256cc39a85f2a0d7114c1ff873b0be6092c07d906b22d72bec568860b22d541aeb078807140624ec9d7906b2d3e587ab58d6ad2d5f57142c056ad88e60ffc0138c9b0be6079cb55d529067d5aa601284730b025a9e03f800ead4b26741188d1123d6196c3d9885509421c145a187ff0d625a84b51846b0b0200a4a9485f32b8a1cd4ad956a387fe00e439d85f3058a4e741b456a1804a11cc2c08085011201fc1cf969aad3f0ee4b0b8ac0a75f38bc9d7569d9a3a2aeab4dc3612d33003c1038038ad2f102c54355c18392293a688d67d2b825a420decb09155e2c6c5338a9915aa0be40fb83751012280c5048a0118c625545c18b4f0d7e15646889207069e06f443f851f29d95a465619691157d5a56a7385812d2705c4a9456918c365a22b47c4770b215a3632986570f8600e4808800ead0f5a1c402568b8cd200dc29b8f24ad13200cb43d08114015a16556840b152d5a0e250849d0d115a065568b0f152e1e8c59f4f3d951e2a4479e8f18acff24ec4908efb2c2e39bab3ed675271d59ee5019679984e59a45605677a0a20d827fccff9158159ae0e48a7eab83128411895c0aa831914aa055c1a3d6196cae0966aaceb17b4ada9673806a388aaa7c9bf18b23c6caa756718d6606d401c81b10f7621543f382d0a0d72a945828a7705e6585c401906b077159ae23983ff2cd559be2f980252c213fe655d8ff92cdb2c145658adb2a464bcab35c0250be6462cb085669957233a455d56678c8614e2b32c41b083200e2b31cfc71432286c4df89d72cc31aec5808f211605595e1839656acbf0b1c16082a4acbb555c56f565b95761d1455e5659883e2daa6e5cb09162e372c58e55d3aba610bab2bc31303d159563fe86b12c29) (ReplayFast.packedGroup 6 0x2b7457b91ff15992f2eade8bcb1d3e06f4ab28c8eab3f416cacf55ef8c8217b2ae8c7450fa5567e500957b97d2558e7368a9aaabb0f6402f833eaab74e742f74c8f991e1bfc438955d2bc2323c438955d0dfe11bcaad86d32aa2186c329972b1e56388c1b58a27144a57bc6bd8c272af555763209682aab72c5c58d8b1114ce556c54c4c8f88de1bfc236849d094a128436986c508a621c46478abf2d061a4c561972b2b3e0dac79f81870052557407a833d0616032aaaecac30c363cac5128c272aba2afcb958f3f2b3e323c321805f00f200e4007926504be2c9c0db83d903de209caaa95d12ac555965e58e9f04625594aa8968d06d65cae30d8ac320b6319c55f572195521c6c53d56e5954e1c6c53c569980ae003a9f1d3e314f5559674f95bd179606f4369823108a6128424e846f0dfe21c464786890d26186c3218ac320b621045138c592c6255940a490a32c4203641c280792d320d9ab60caad1546182c54e55bd979656f2af8c1752be154c6a988b1aabe305b42f8507da0fa2b52af6d6f1108156f601a8e230ef9323eade8c8e979706f437b8bcaab9b02142c051f5810a446a866c4df23e925ae17c837512d52f2e0de846f08a657c455f95bd219a137c5e550cd9d3e06f42368453219a11bc37f95f1157e56f4b7297210da61b14aa8861b2e56573482095ed2d815cae9328339067e0e740418079005200e41319626ae4b5144b1355f19d3e06f486686ff10e21b14b41861b0ffe4994b9295f0a3e7137c8f9572995422b0ab82c30507060ce2866d7211d3e06f436986c508a61284245849d08de1bfc86695e1060a0ce41b596b32e09433643886930d12191c32086432aca5894af1899d2bbe560497986131eb2155430d8803140628044908caf208616446658d11012a00f402f9729155e585c86657298c36319c3c7873727f617acb0a50cd955e2a045338477219955961829564ae4f05146fe572594022fa4b91cf2b15855c861fe81bd0d8a5352b72c0352dca195c2f7571fae26191cb7285eeae27137c32185ecac4f1ce49ba9626ab7b56f44015705957e202cadeca0317ea45ae558970515813a7e0de86c522d620e474f95bd2e1a0514b89570d8bde17cc32c8e229d3f06f48b5883907b220cc3628b431d3e196c42587ff27f61cdc39c82ef0a020a548a28029001e052c0a480592e195c761d9971b82b60422b86c4a1094a11bcb864e9f968606f48b5883907b21b142f785ed028a14049ce8029228a5b8401c81650ffe0bbc25084a508de3a7cb86ca6d01e22ac455f9185146d5c1e56e8d5f1485586e2c98ab2aaaf1f5c14387d0a78b2b2456c8a75186e28fa8c5c3b9076a0acc12d516bae0e196c2f78119001e0644087918b037a5c64ade816d02ca1c2c36287ff2c360bbc4ce846f0a0200a413c85ef01f6114c9e280910942129424e86ff01e21a2cb86916b1eae3d545018bf5184e24ecaab971b07be2a8c54e91ff153d5c6e5388a6f23fe29d2aabd0b907720ed450a88290566096cb8184fd121e241caab88ab2212185456455bd8cb600d4ade57198cb600d48c585ef0a02388c3d98ff4ae0f06f42379706ae2f585c54d57158e8a2aeab84c8572e122152ab3d5671579101e1da83b9080e102412b8b38ae0f5c1c32281bd0d8a17bc250849d0d160504b89cdfd0ffd5c4643c8854ae1f2d7457b570788a64f14b83569fa7f63ffcb4f8028ae1b2c645698ae314fe29242aa970b80de332ab84c7bf16d95c1e5608abf1006280c5fa8ab12e0b2adc8ff8ab2ae072b643058ac4ad4b1efc01c566fadfe00e2abdc3d90dfe5574afa95bea78b1954aa850b9aaf629aa7add4a503993446665813b197912fe17c8954837b34440de84bf094212744198f5b10ee191c85c85ee9eb7344425f877d07fe12842c0805f006a388c26c883907b212948a2865b0bde5a940b2816d1e721cbc53680f70ffe0dac1778dcb8a462afa621c0a5228d12fe68881bd046259bc9e28dcb2e0620e441995b507b219fc30d86430b02017cb58814b09b200a48a284a505360a7c14a87092e0e4feca0294cb0ffa4b3c9d784bf15562c6c53e8f272b463d6a25fc00f2852518cb828c43097e3ca4af657078f1e4dd411f836b157e5c1663384beae074f146e58d11037a08c423983ff004a128425285ed0be65ac43848dfd273a186c321864110665b5434280f12bab2afcaea96a394025632aeacbe9195e57547938ae515aa2a648eb8a4aabab575454153c5acde34440de82310e121284252848b2d4620e42358581106656d41ec914500be54a40a5887707f6456432a884b05360a549fd94050ffa532c96793af157e003ca14803928c60b4440581ef140628044908b4f28c62a141938353278a29c2b51c47307fe00942f685f32d6237f49ce861b04e603ec32c865500721efc39d96a31072092c1ec818b01e22afc4018a01195e280c49d8a852baa55fc1dc56fd870652dab4ac39d135959beb3e84a12d2a11cc1ff966eadeb285c52356eb9596498456656c38c8e5b5a688cd112d86191c2f784a1093a42e2b61c1bd2d8634446e5823108a65bf430d86430c821c24a9e80390942129424e96eb0ffa1ac4007970308d61604b58807f0e5e1cd401482df05a20814b7a57038c36114c1ff85f32b765bd6b7a8802ae032b2cb5ad6b515a55bae01c84532dfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34dcb86811506262db43dd826b079e100c170952505a15d4e11896ceadeb06f4b8681150236568418980092ea209cc11884530e121284252848b2c925d4c30d86590c8a00e413583cf07b25d6c1f98029031611ac04896d52dd753bca7f95a301e25bac5688a952dea2b82b75c80514062fd4b2e96eb0e22290c9308a40aeb70c4cb86811b2ea6196401c826b079e0f64100811508a654ec235802903a20b7c11f836b2eae5d665868b191a462c12babd591142a2b02ba9c31308a617b4ba284bb04ca0f3c1ec83f32b222b04b31d6632b095d460de86c526c25682ba6c11508055d162f685ef0a02045401455a1ab4206f2b8ccf652b5d5b0e94287fead1700a4b38c3f3107130ee6a98793187559b613281b6855f2c245338a81055e2a626dbd05b1b6d2e963a28ba51d7559aeb358a64ac6b5cdc567560b91621c7aaaec69f0e49550613883d684e712841394f2593822ae278ac4712a1927063a38aba84e709cc0de82310b020204044830708d64a340149635079d09ce25081bd046209cc957933908a63c54239802513821c0400792911e4a0f64a15cfc72b222ae435d8b77143656145604f25860e0f3c0d397349cc7182c56649c19e2a06f499c849d046209cc957830708a627047318705001e4a44a158f250bda1df4329803904d60f3c1ec8ab915762b04691cd231e353c969578473001e009c94893391e4a5a2c2f64f25806a00cc3e48f24a8573c5411881bd04e64abc731800f25222d04b8c96712c653bfe73986bf2596582c5688b190c162bea739d66d160d398e4e08f15037a4ce4245823104e64abc18384530e12003c94881d32b223f1c73187c11dfe17b43be861b0ca6448401c826b04020b441e782d32aba0f6482d8e729cc75924a9d49c19e2a11cc27481bd267212741188273255e0c1c22995ef2e762704382954128565d34ba286b30bda06c455c8ac30c865b0c7318ab0ad875a6c1b483852d855d367e381b915722b0c35f89bb17d217b430d8c2cae8b114c0de823104e64ce49578f1508e613a4b9d89c10e0a1274a1595412e7657bc957830715722b0c2f6861b0c86003c01c959303de081caaa8e63956615547e38abf15622acc4018a03141228046888c6317062fa462095f70d763cf43ae8e632a874c7448849c1837a08c4139973b1e2a4ce4245849d255e0c1c22987091382003c94895910f82599c01c826b04020f3c16885ed07b20b4caa1861b20b64484739ce7315795cee08d86470be15a365138d7b1a39564eac98038aabb557458d5675a55e5902a83cb831c0553d63d994f49e2b06f436296328f8f1cdcb7f87c6938319142f64273860e14041ff928d0da60f3c626950d023a2c7c13295c8837b08c422981bd13825cec1398821106620e4406880f10d221aca838e5b08e61604b3a87072d62052c78a852f00525a3453690412e3f2a9452882af15055a36b468f130cd241144ce81752451541e139973b037a20e41fc91450a025ccc419880f0e0e1ffcb58950729a55aeeb5d8ab6ad8757c406256bb8c4e2aca139c1bd0e0209ca788c0371e2155d6b58858084e706f438389c12d765cecaba84a104e61604ba5827308d612842c080890052020424596bb13823c54b618f0f2cfd5b0e0078f1320895aee0de87012d8606f4383849d04e617042c0973b138208c4561971f010a01fc0a386930d16203c32186470072003c80896baae3f06f413985c10b025d2c4e0973b037a1c1cb618ac304e611ac24e85c10b0208c4b8f971300725d14ba9968127315d162e0974521aa40443fe96d7a99648a2b61c1bd04e617042c080812c325d2ab5dd3af2ea65d449cc427384e606f438387012e9909ce0de973b0e021284239802509160ffc4e096c30bda17cc13996baada73ca4b6056c3837a5cec3838701094211cc013802507fe12744e0823119365b0cb6981ab03cd5b0e1ff8473004e009464d82ed2da6079c0d381a500121cf4b6196d70f82190c1688038aeab07dc5295753a75e2ab458a8a6514fe2a5cb4281f70f322cfc1b68d80aea31c6c53d8a4d146229a40fb879906e6102c6c08b3eae9f29346c38a68ae9b2704b98574bad62539c7119749806a54a26c7d6ff219a363aba3c6c50ffd5d16407838d21455b4eb9996b1067d27064e081bd10ba20ca9ccd3a514d5270656081bd04622704b9d9398aa7f54fc55c5399ae8a4e642298a9b157a29b455c86970ea25b4aba2c86323d6215432d865918155d0e18283872b8e5d063ff9507835626b29ccc4a12cea16049cbcf0f2b89270611881bd08a65cec23983ff0916128438087072c92541cba089c115964e6456949c1a72e2c1c5328ae314fe1a5c0e4855513814e5e74f8a19130e356c56d939715bd5d0664d80252e66009c3ff96b1067e06ac920573f956e5cf63058ac0ae771bec0de5507a2f6541ab9cd70315c5541ea838ac0ae6f2c543058af8ae6b0cfc19c839301195cce2f9877d1bf945ee432917aac87280c6138ac11d3f5c5c4144bcbac862ac20dec1bd1d3e2f2c41c86ff08da1bdc8a2973195865cbe54d96818e3629b25e5c1bd0dee2f2a6bed5f71afa5a02b96c09f1fa925ae5538a5f12d62a42aaecb1d15aa2bfc305880314062fd4613857b2aba20a2b95c03704115a0e1b080db06d156f62e192a2aacb280c5008bf517d221043d18c8f961e) (ReplayFast.packedGroup 6 0x2b0a942cd2f1619448601c811b0be943367948ac2a04b295c56e8a8903ee557a7fcd28d060e5cd2724ca5503ee2a1a5cbd50d060e0a4c5cb4bff837258024e1c2012dcd1fbe52a8a8703ee5552338ca61162a2c0c5548a7b148a07241bc8e4884630c14b1641bd8f4619c2048c1bd0016111c2248231012217b21e2c5c9254508c641c85f30efa1ffc1e2924481233fe40de844708920abc3f7823108a602448bd865508c611847e3959115721aec4e18bff22d53e06afa8af72c723aecb1a409181223fe40de844708920abc3f7844708a6118c383861b2d624334561905f2e864092139c65329ed024694281bd088e17cc08a877d1ff2186c22482af0fde08c48aa8f810cb2195401c84610e0e118cac8800b08a61284252845f00523f1c55c942b04c21aec1ec83cf1386318c83083072cae2ffc4f494ef01220a9407882d304e61f4c3c88c8e9f034a140de84471ff2112415787ef0e0e186c2308f810892114c8904f8188921bf46fd8f80a69f2a343058a869cc7398c57b4f8188a64d3c37d8f80a69f114c82f8a27144a26fc6bd8c272bee118cac88fc72a914ae65678adf1526285c5225285837a111c22482af04621fbc7fc870722f611242298463224337ec8665025ab22289c4df8ab9204a3c6453c50cdad963e02812cf19204a297a7fcc7010fdf06f422387ef0bd93cf61568285269d327631e82b719393bfe92296aa9beb513c34547ef837a111c00587ef1bea17cc3be950a9beb37d432281bd088e195422482af08a6118c2308ff89beb06f42238449055e5a423f7c1bd08be1fba5fecdf510051b4e3698ac28fdf06f422385f3022a5a2c0de844708920abc3f7865508c62ff4230953a97fb06f422385f3022a112415787ef0caa19143be865917fa00e2668c09f26492ff6231844908a63f1c2308eff0372117c014826105c20a941e287fe972f4a341e747ef8fde06f42238449055e186c2298b972a7a331c513905f19a12e5e23181bc8fdf06f42238449055e1df42f987ef022a2ff41e283c72e8e2e5c22f928c972f114c1ec87e70fba08c4bac861b10e644845cb8643007239ce10282d097fb08c45fe8307079e117c01482610072190c4394bfd8e0a118c7e3861b001a114c0f48bfd08be1184014947504c200e432986431ce53c765428e4b86ea294a3f7c1bd088e17cc3be81150462392c183845f00524a341e7826105221fbc01c4e4b837a111c22482af08c6114c38292b88fdf14a429b87ee972f553cbac86d3ab465a1a157c77d219a59ba139ca7b15be2b3cb1a8a9316de29120dece4b037a0e84139823108a63c7494283d9055e2de42f685ef2bf25d145cb84bb1c460f1c1f9829f0e0200dc36983ff2b2212843838581286e49740d896832cc654ca369c6c50dfa50da157d2851e3a392c0de82730462186c7b292af0be61df408a83c5078e1b4c1f9883310ba203440788690ffe5d1c34a800f03621f041b082af0ca600e4168870705d90abe1f9802910420e8422980cb08d60244252870701ea0abc82d8ab915622acc2aa8841144e26fc4c389931af6239c35d965d2086481c1a6874315211b4e0de92851e3a3d942f983c7078a04543be92af1c9609cc11897190da6196401c97470ffe06c45b083a11e7a3bcc2394f3d9f8e56441ec845309421c1c23585810052497414d968305a254cc3c79585143226fc6bd86bb1e7a361c52e4b6190c63902369c1bd250a3c747b285f3078a0f64b8c83c70c36114ca7e86d31f8e553c82d8841144e28944df8c272b0a2d82369c61b0d8a1b4c0db81ef2a062b0c622968d157553f63808e4aa86f37eca7e52859e3a06f411892852bf25d141899436a50b3d94ad78313079e30360da87fe938b2714178836d18193c760de8f1d250a2de42f685ef28e22e5c08d829f09be003c3589724a50b08c40de97572b5e08c40de97571bfe5b0a78ec1bd04623a2cb048231037a3a2c94295ae9c973c740de82311c965d5cbad96f52bfd5d6e11881bd1e3a392cbab95af1e3a08c40de8e4b250a5d5e94885eb2a815bd6ad78dff8ffa17ac6ff4e8b86263a2a942c5eb250a0f42b75d6f50bd6550494283d704d209bc014814b001e5bacafe57538f8e17acba8d28707a157feb7a85010bd65504b7a85eb250a0f5caff826902ea003c014814b00b957feb7a85eb07ae09bcaff56f58be60f1c39e554186265502b75c17500b9589e32d8315023a46e4afe4e4b9e3a06f411885ed0bde51c426f82691c96568694383ce9c9709a408d8b79172e0a7c72596269e3b5bd4b488f1caacb0804168554f96122c446918b1c9ce73bfc73995652cd6553c4018a19161a2beca038ad09e3b3c740de95a106265d44139823108a65d143828265079e0fcc95ccabf22433dac5018c631f8e2ae4a9c966b0d7d3c76ba896f5037a568411897531eca17cc3be81151e3a448441c4df5a0b637d2890c1bd046209ccba895a12dea5d4c7b285f3022a1df478e83f3005211ac1e383d9094a12843e087090626114ca9380090122186c321864100725b5410094ef05a208ecab081892dd53c7630d831308a6448478e958507b20f3c132826b005200e423586530c864ae278eca19142626fc5f4905f1e395d4e189974504ca0f3c1ec83f3053654f438481d1094a1ffc0d8823f06d65d5ab7ad6f5037a568413982312ea6)) (q (ReplayFast.packedGroup 6 0x309c50489ed14022fa441287d125be13d43368b4723552f365018c2721fe103c2068a0117d21d5c3a28add0c4e303c57b88af1f86442c93f8615159923966e990e129510aa649e82a90dee1b3c37f8bcd11ca200a791c6d1205135f6041834091cb35f45008be91e46239458a4f2394022fa479196f1107e4a043cc8a92a5030be43cc962f14c13c8e5008be914122e0c4f68a03184e2cfc4218841149e2a4c206902b21ee3c8c41388250fa24b7c1f184f51f853c8e54986a90e821d5c79186dd03c6076c9f9800f09b200ec0148129114e3b14441903b8d421ba25e6caa914a22a0c9408799231220143fb8a0914022e0c5f48b4f179935f682d8d7d213640ec4015293a5be14744f58d7b1a5d40ee82d8a031412280461388b113da2fa482f944f167e2a44549963b0d3e3aec96f903aa13729445539559150540862d484950b452f365288a830f3246240fb87a12352210435083530de2163c28e8bcc927b24f4401494ba68629b249ec6f7129624f45008be90d521ffc4ce84e12c5a17b249ec6f712960aa44b593af0d52200c7948a0117d2210c84d90211406309c62c83df26861d0449e496b85522a6a4a5c2a90dee1bfc82d97212bc65b944b587450686252c38d9041149a442caef85b30c8247a42cf929308ea2014a7595eb074a2852aefd6252bc6577cb188555140657ac4fa8c2707463aea4a5d6e52e421d1482d8a5114d61a7c1bd880517c6319c5018a092bd6309c5c181631d763734a7484f512955d663548dd2aea702242c24df9822617ba49ec93d144e0ecc421824b1bf1055e0b08156ae8f02546b1567587be0bcc1d9514d8d464532949c37b06fe28c20abc15701a940ee1f083e3074a40ec7e1528194a20dd454146cf8d9e02424b5cf57141228045c18be9252625ac53c8a691c0629324b5c96b0f46403c59f86ed149d0aa644586c305521db48a796751bf64a02b3ac115060e4a344e983d4a503222c154876f250259d2b75c825158159d655f8ac32b4620145008be91542186ca38562d8c362a82afec80517d6513a154c2a9060e222c36187fea89f416c42153d391621c725fecb8316b90aa644586c31bf6222c940874107422ff430d8abf2b4620145008be920be2c741548a8097fb2b0455f85ed0976568c4028a0311622ff482d93d1a7a62aea940c88b0da21b0c3b186f90eee1e149e892812a1a4a3c0418dfb07394a0630d8abf25022b0a9e8c1150bdd4b1e01190c307da0474b16528583ee0d52893d5fd16f13dd6a2783d69683595c5a04d939c8200e2635c6592799222e048888b18d61aa436e93391066364c7918df721b60fd401484d92ce937de14f90da9b271aa437c87dd12ea1ce2635cac3157e1bfc635888b26724a12635cabf1116024436e912720b637dc0ea81df1066549c41c83f5005231ac0078d9316f131aeaaa84d50d0631aa6fbc88b01221b7499c912720b61f044ba8f7503b20694a93883907ea3d641768029100a1534500850b17d213446fb91f2a24f2b0c55f888b2672449c37c9285ae8e186c940cf592d0d449ea959126a3e70c4c1eb82d1222d449e37c888b01223dd636e933903ca0a7c41c493f862a4b1a445c88b0d521bdc49f91f31eea54549404f75a3e61f1c27084d92dd65d4a49fc0910dee222c49f86a916f23dd40ec94709eeb02440078f2389c2114439b85350f8d222e37b888b16362c747ba86ab0d5a003c6648b110d3e57644588f2309764aba7bac3a116360aa454080910dba0784533880316222c5c3c8869f2bb2280c5048c27116227b45c18dcd1d763c8c38f902b0dd60ac609e84ef27a10aa65888b170f221a7caec8cc9184e22c46e68ebb21fa3c8c38f813d09de22ac487891905622d745c18d7b141227ac40287d306f60aa416d4bfd96221a7caec88b12a8e3c8a445c6f70baa416c44586952e8e186c82f8a27144a28a46bd88b113da2ff45898b19161a499c942888f0e8a00ec38e871f0fa2143c275843b0992066c7ba4cb99972210a445d1270dee416c1d080910baa1b740f097590c36417c5138a25145235ec62c88b113da200c5318b1316322c3494290f70e8a1a7c61d871d0e3e1f4413d850f09d610ec4455759a24e024436e81db16f2078cb7a575788fe1142893c6ff224d5d1e5bc9266ae4b47a451b4bfd8c362ff2b8ccb792deb003caaac5ef0bda045426a8028aa8f12ec2f651278dee416caaa91270d2a1ff43569267023a2de41eb90c307a2186c125827507b2417c1628a2718b2551c5898b19174a2c32aa3cc671eae0dac1b0544f822a53f2893d5550122449c08d86dd12ea513c18983d6a24f5b0c04886f72a8e07941898975079e449c1eb56e7921237a2927c585249e15f2aa3c9750f820a6414f81d9157e551c1e78315061a082c1688039167b2cf400756c381221b72253c68f094e1a32aa3c4052a8d513e4ba944f03c945d63db9174ad23104445753b7a76e0792b46c4df0f6a1cda87cc3e521f15a2e1f28828acdf1ebc457566383c65432a54d4a924cd5976457891505b922d60dd82f503e222d2b2bc4db001d57fe26d8038abef04749335035a06a0962aaac405157e551eaa38f6aaa9f22e44b95549989a0f541638274a85750ac402553d860e54ee93387feaa17135400754fd853e100aa7bd2671bf5513e14f83d2a8572aec5008be9201e) (ReplayFast.packedGroup 6 0x1ba20e3cab10ae2200c5008be910821ebc4018a031416318c49089b7038d15c63b29102838f323434b87650f962adc8f286090c1a0d2cbb08971038e0a345ee85711eb20cb453651e58cee19d48f788af12ee150c22c84f70d75440e26c854f0a1531a610b8ed929f50d2e8a28838850f0aa455c8a53050e055c3e5834b15a62b244018a03141228045058c5918c646945c18be9136e381425e9725191a5d823b0ca7f2cd632cca118bdd08ae1d821a5c80302ae0d2c1bd8287158228045f48a03141626dc6138c59234a5d7455b434b850e055c1a5471980a60cfa337c61522050d2e34b8805140232bc5018c670f5e1eb45f488450696282c4db8c2718b22b0455b91a523ca5d72143c157050e0dd41bf86971006280c5048a0117062fa465797251562323442283551566410c2aa815f12aa22cc02388cb01510a1e0ab82870c822ac44028a0917065c9434b8a01195e2fa4646866f10890a1e6758157156220145048b832e4a1a5c5008caf17d232344228ac1050e19be1a58ab2850f28045f48845080a32342a896250b1231a48f28f2b14da08969468307042f0f441e78115042d055e67589db02ae294c9648287044a2012143c37506fe5dd2112cab114122e0cb9286971406318c50588d311222fd496487190036007c4b881c7050e2f741128457156e18ac3169237115e156c44c801300c615d43378955008e034238cd2c90e3158963b380912c49055e0ab8a5298d315442d98c65018250bcbb487df0d11055e401815713b6186c3e5977106ea0dfcbad8c692a5e2a5c8388a4898d328245c197251406318c25e8c68aeb7186c5648a871472189c8388ac498d3280c8d28a0b136e28045f48c2717ea186c2ea8c692ed65ddc5f7975b15b131a6315862d0c1622bc634882912ee04d42a1867caeef2a348388a3eaeeb186c55b8a85146e189c8388ab2aee31f2c5608a0318c612f48d28a0917065c9450589b7184e5dc456497738c5618b459b88af16be25dc3088543105204d433e57719406318c25e87198e322ada4cdc6af13355da62cf85a32ec7120423f80bf2dd91c665048b832e4a1a5c5018bf50c4e18ac31687192ec622ca0abc80313b633ac0ab8ac0ae4b07d43d79206ac0f2b4c22c96071f5b13f435d41579562280c8d28a0117d228245c1931d18c612f46138bf50cd61754bb5884317de1e3cbad976902ae0dd41bf8ab306ab5c9454241579406318c25e869714122e0c5008b4f17ea17541aa81571565085e134802882af053c50588d314122e0c5018c630d2e186c2d98a8523d2167c6328a3708ea120423f80bf0dde003c0ab93fb042e3eb2bb7c269208a5db65ad800eac4b1d9cbb351a5984e318c3ad91a523b1479634b8a0318c64c3425e8a091706309c0e492f70d7e2d7c67c88a708ae258cb12901523ca220abb5c6971406318c9868a0117d228245c1931d184e2fd441f81630dd21474bb4d75b1fc15d9e26c850aaecb13ec41252f787ce4bdabb1c9652c494afe30792beaec300845af897d166e150c8f7867aaebf16fc2be4d8d88a63634048495185264cea1a5d0431a7e15540af80470b220d2c018914712a20bfc20a575d9a2e182c7028efd284e20a2675cceb15755d6e31d9099966e5cbc5af47198c5a42621aac71903ee0bec1aa572f8c2a46044145625800a07c423d86eea61b11643ad86ba86ab1bbc1aa858f02c258926e8c519232133ae15489db14a637446648fc7100628245008b8317d233ac68e50dd98c6309c9864ceb9a5e403c3d181630a3a22c40fb81f5006222cc4a88965082a3ab467589549d5b14742c58eac99d70c041d68ffd08762e7a4edc2a91571276628480908ec30dec3b089d913b622ac03890dd19d60ca2b73c16502820622b5dc5510b661a22b18cd2f0a3a34744028a031402318c4908be90e9634348078163056e3b140188b371f0e01c44a8922d082a42341788954ac5b16142e38f389d571d1c6318c270e9654e49628ce91a1613e409e831f1d56185ab12d0991fc157ae4589547174d519605f847f001d4fce68e8b0aa7a7519464d970485530aa4561528181021612445d3d321b50aa655f86cf05524a043b586a90dba1bdc44595eb03aa077c9f984d921b600a40a28c731fa6438442055eb8d9e0aa4940876b0d521b7437b888b0ed620e4b9793d3853e1dac35481db228a13649f95281957e31cc94095eb060a1bdc82d82a9185a186c55d869f2c4a1d04617877f0da20fe4944833f06d6050c2f8880b09764f4c50156258dee513c55d8c2d2bd6416c15486cf1072451441988770cd6153428584bb10061a7c0b185d5140628244588b830e3a1c946978d1d05020acc0cd851d1fc2162c4aa83ad2dce0962af5c6ff0dee222cb975281957e1bdc4459280abc731ccab14d7d86d635f479f55df950a392c402559f95522cfc54952d3980a558a940d59f100546ae32385ee91170aa44458c2f022a1bdc3b58abf18e6417c870c61b0bdd25aeb5d8c2c85530aa4561493d998e2752472c6150c2633e2154cabf0dfe25ac49e82a90dee239440150298162003a5e6c3050dba0cf435586ad2dad2396bac8a0117d228245c18a0320b6513c82f840d081e186c5e68a65161e239487b869f1a5e2b8c2c592d3228d2f365008be920be186c207840d20b628245c18abd205223945e650299406))) (q (q (ReplayFast.packedGroup 6 0x29402788dd2126042c4c9815b144e211a68dcfab1f9d2f265018a0111622fa494a8d530976346a07ccabf02ae4c5c154870901f22af400b97cb0e822adc55d880314022f245f485bb2ba95f2e0ab93172f955efe2e3857ca62f055c07c8abd262e578e3a18abaabab34b455953198ff215d273fc203047d03e655f96c92bc65efc07c874116ce0aa40ab87092632200c3cc8017141227b45c187d318f6575473f40f982ae03e4be5c87710665b22aeac7992f9903e6bdf95d50552055c2e697bf2bc61c2400b82332d92024483c94470f325f2c1fd8187029603e4be6c36b07124b4abe5c8030f320a6c14f8a0914022e0c5f48c7b03de08fc1c49562af7f055c55e573389b2511aaf1d6c902ae578c43b8836abc75b240ab8abd107257563a093178552055c2e68709002e200c5e4c7991406282463189ed17061f4429d86970f3236345e4520b9fa6558a8f4d20b144d394e4589294846708cc55f49d3822a274c9ef4233ad92055c729823310ee3934634c80313b328045f4896a84675b2415481570e1208cc2df95bd2f7e1604baf8089012211ac8f488310f0e3f1c0ee8d8d2e0a2ddc504958c8467055c4018a03140222c45f4823320b62af46168abb0c36551c94a42338552394c0ab87092d9227644018a0318c647a4012834b0e8231a470b83f92e0a575430d92dd24ca4b74012834b07f20ce419f823300fa050c00785f10d621cb40db4c69804a008c1838c6927be51c4163957093b30e3c76691e91f8e578c8a289d9228a15341f88ecd002e173425896bd0a161d0498b97332d624d1ab5ec4d109aa1212af1c8390e824c5c82d970506720c1caf151e9968a02448f488389d9b17341c78083030e3b328f4ce4d228a20c483cc54d2ecd394eb6482a902ae1c2472996c902ae21dc1548e4d1cce20cc41b8e6b07e245145cc96bca0d70c1480293551fde194c32b8c6e9ca7394c2d9864120f25d7a729c5b30c823a0c2f795ef07fe41ac55e91e92f961ffc1c1859f1ad6113435981ab1ca547a62d986411d0617bcaf78ceb09b245141a58773168a2c7c089941f067d41ae32085ef2bde47a48358abd2f97416c25d8abb252a275c51488432ac610147439339022a2e72835c38f0b66190474185ef2bde13648a2906b163e56dabe4c97f28e1533608e831529995f1e47981ccaf63309c4138825051218548c697b119f15b26b648ac2af8b1f0c996800e934b1a2c24e975e8c33269430c4d0186e23402be1c271036d5f0635881b6af7f16fcade85810afa022424e90a2af7b186cbddc8032efb2804b6ccbe915415b261548ab902ae5b22b22c14702920cea741ce8324c941ae0ee8ceb24ca5df494480090d6241ac82296d92c895ee62a68688af6f2b7c4e38ae2ae370bcc1ef8bbf064e070c1d3804323165c6cb3a57b5808601d2951c5c7254548ee34b895505fe0c04631930d0c2a33e44b497b110f63c6c91d54d7a02a535c43d57b388ea31f2bbdc7672ef55ec622b856b12aa0c0417f887aaf5b5eb441b57af80be5882bd6c7df1071055e0ab8ac2af5707bc5ec566d862659b2bd4cedb2f015e9e137893eaf4b0c4c1ea57a385e21a5c0e4836d1c0640744e457a1858e0f42bcfc2f3112d3ff62aa8697137e264c6bd88e71e322f4c9768d1d0602115c7fe498b85e6262abcec261079d538641b8ff710663184710814529c15e6e0e4837b180e40766318921203a2552bccc00901195e5e6b583150ffd5e561918ccaaf273d1c0075791953e0bcc538578f95460bcc53a532d861e4cb2bc6cf0b001d5dc6102803896671d2c5998f30a25710143a0912aa99b01eca66566f8ed25dc29afc62b0c5a44149af8cf92cde210a0abc70502ad5e2e1f681dd060e0ce2bc4cd1d1a5e403c15b851d02c63f82bc3cf3119f15e163058ab0af031ac4b469780a947003435794a2af07003cbc0c0390f6e4feabbfc1d104ce0a92bbec00f24ca01e49a3471986161c62bbdc4d925215de620283d6aeef24fc9f357738d5e1384b46917522414f7e18393df00515dc61f682e504d20774152576b823a0c545bc8c3507ae5da632b976184de00e27a3c6b106263d1a6a2c02116be25f46a2575d8f5a11e43744d45966e150c6a25757a1de116a0abc157157d5afe90381ef06c137d625e875d1be9469e3ad930d1beb2ccc68b4ceb8d5e1384bab415785522ae467581572e2637d43b28ff7012220e41a5858510da052c01483f32bc137d667581572e261f2c6fa96bf0fbe1f8476d975d234d55beba980892add5d762df86932eb7051c2c056bf8f9633ac0ab97131bea5d6c8d3ca532eba3dacb5f8a031402282c3d687af18c6309c5f489b7156e29b45608ed1234e3cc4bb0575d9006280c5008c63184e2fa46468845080a2b0411291a5097a2adc9af8a9aaeb70244baf57138ece1364b12c54f08d6142a6faca53100628245c197251406318c50589b7184e33ac0ab861b1bea1f2c5608ab7097a4694bb955778bde4b7494085851fea55da6fac5bf0bde49a46fa971325ba1f7c3ee814102ca02440c493fb050f15fc0e3c07b001d055e0ab82a919d60a1c0e38ab88ae3410455241c78eca02442b887cb2592071c52a8803140628045058c6317d226dc52d8697108232343d791e50c1218341a59761208209e4528802907ea20e20e3d2c90eca02440e354fb8a22) (ReplayFast.packedGroup 6 0x1ce43fe83d69b6731ac619cb9510a9246602791eb18662e523f0c04f1a6e013c3f087b3208a07a41fe891918d6214c42a865b2cbe00e248cc04f0fc20ff43d9904503d251d41318b6d2c0a47aa3f0c04f0f531ecc13487390e76137c5ca8dff23d50f361e687a92ade3b6a3d4c3cd2e261ea4ab780288f53013c1e680912e261ecc3d497130f6616145a192812aee5ac432d84e12f051ea694693172edd0f3638283cc88e71cfc357800e879b013c6d987b3079a1f7c3b387691db61f843d48f0f1d5a200c48c80190ba63e2423984b11686121248cc9191f131abc270873f27da2152756c65510a524660418a01195e003c185811300ba17bc04a80b30c3624623d4c7670ed23b6c18383ef022a4f7c63c933b25120cfc041839c8e3341e401443cd8e0a013c3d987a90e720f3438c8023294600940488db31d5a431c00c802327da3e22756c7190046013c3d983cd2946009475690c7af02196c7fa85ee9d5b020c7ff800f0bde0c2c30d865500ba02544018a01195e2466559904315611ea61e687190046528c0488db3009e1ecc3fe86b116861c14027891900323e243d4800f007201f421196949233008c0f3804f01063ab44d6833f2c42003c1b58145100617bc02e8a031412280430d809517062d3c6578ab32086164c5658a55150e1fe44fe4719879a0244027871900521364bb387e527e11c66027871912321c1486349198f66411448c50c78032013c3d98db3079a02443578b431f121ea4202803908463cfc7c24f89809e47ac42a8e811e5a1f947c447a98cb6391238cc3cd009e431c3d4871929ea00a420087fd09b25ac4adb47198f6641140ee91b52d1a1ce439b96e1052a1c628dac38f0d5e3d14a6947a99562013c3d98091220600a48228279079a1ea448cd68d0e721cdcb70829505261c66270800f0e3200e4471c65b0bdd1ea60278db3218e200c50589b7140232bc5048b8314062fd418c85d50ffa1abc756800f00f226b41b5838515663e1456084050f5247ac55b90b30c36238c82147a98aaa548c91d96c0879b013c3d98307123200940118115044a4f7c8dc8421079a09c489387a8a1c702443d9802909b25d9c1e687e510a9246604891030052013c3d9904504d20fb448c50c790be393285ec0b3001d41e626c93f09f13174c2584f85950a2a6c8718a529e8b01e40074ebf909e50cc2fa4ead8caa003c05990209b67013c43387b30c8a214a6d8c5551565346e042933697932e0c4f6879d240e0aac3e949db99fa33e24becf89208525263ce87cd217a2cda48cd3172ed922860348b54809f013c561483b906e20cc1f891450a12140c388d6b10b09013e02789da87d73e1423d42a992de246207cc69701f108ce1798d1b1f56225c4f489830fa219b4677415796ce20da07ccbb916aa1aea06bc5551a35013e55f82a902ae1c2411980f90e221d0410885d507d6416cb18897d1b6220ec2b4804f100501ae2c086190af9013e2ea8a031412282c02789491792318c5c188d3003a290c8ec8c8106fa05fc035843301ae116c00a88a112bd20ee401905b04222824500804f129227b45f487d1107618343368d3d159936c682d96310d2e549c8da94e70942311679c858092fb055c15482330e121c441f5905b2c621d04108866b157a200c4a4ca09188a27b45c1801b003a1f4c3e88c8118f60aac28885411237246c4be46199e72539a1f5c2a902ae1c24b6482330e221d0410885d5168a04a453683eb1006013e3cc8a031412311463189ed17062ee48ec87d30fa242dc6408c7b0386072c155853d004222ac45384331e8a257c4b388fd110618b422d847b03fe01a402743eb8c32055cb64823301f21c443a08b4514da1a5c5228ced140628245008d4318c62e0c5f48caf038636348ec83eb0b0a3f2479c814b2a5a2b7c2f791590be643bcbae86690e5a45bc5548fab2b06158486343eb8e8229146a181cb19da280c490837d168a04a44108acf2f9e11645aa83a1115636cc4a483ea8c33055cb64823301f21c443a08b45025229b43358619100631163cc8a031412318c4f68b83177247643e88c81039613cc62246198cd61a5c41085d5148a0df44028a0318c62fd46c68bb923b25d7c0e58acf08b22d54010861921413116288911090773ab482d8a7b14ea29e45378803140628245008c6311623afc4f68b8317d2343494a87d31902417c807917f23220ab44ab8de88e2303e411996c90552055c04890791f8e416c6229631236a1c442c28f391b6217ba388c87710761c428dad05b148a549c1be8fc92a5a319a622d05b2ebe58c441c83d90e235f2ca938a03141228045fa892117062fa46408c7b146e0df48ee8db315621c4422b8c45236a513abe5c80506fa28daa93d05b2a4e2b3ab18ca7b14f22f244015527948a2c2c1be8ced1412319c5c196309d5b2af44018a03124228245008b8317d2320451b8ab106fa01bc673922d211a31144b18eaca0f3055cb64823301f20244be590792a4d5f2ea93975f10720f64a238a3714da2a6c17997caaf9f29ec5228af9159e2aa4676837d00de0bcc5018b31203a148c5fa85590ab6070c0e583dd11062d5445386090af55f362f7902100ae4912be5d185156157566788ab2a62f09a449f4fcfa05e003a085c2c5035a083a027c45905e21a5c2aa8d1b18c62ee40e58b551112)) (q (ReplayFast.packedGroup 6 0x2694a9c82b50e12124442688030f1e280c5048c6317065dccbb78733157152be91c863e8e671efc3c78697240e363437481ef08ea266c01c899d06c24b3ca578239001e1ac40db87332be15dce5048b830b66592423a8c7f15715dbe55c8a03184e318c34b976f2ec1124602795b5134a54e415a885b09225dcc401578382d205cc07b577390b6280c55c8c2718c61a5cbb08e450072108cbb7ca9b2cf61d4462491d9268613e4bd88ab08923013c2d990c72042592401c849108465d9abb6d76115715d9e2f7868b273a061c6f85761904a5d5e3a88abc85530aa416d571b8eaa350c14187d2ad9317bc0b69020a8ef0c24a3b56ab85f247eab3dd517097e2a4a4d2d5b50bde16fc3d48165134954e615a95392c8756447e385ed097658c64019607940658164588abb0e3a1e4455e55b5856a21e24f9caad15a62b8c54b855513e555de58a8b0726422c3aab7cad315c633c453f55399686013aa93c85f29c153d6354968c9a6f1dd469b547d8d3e27e2a3ac145080150ce2688028a7e32a747248f51150d34966928a5706ea2a229f6c7b30ec6464a15ac6f705694ed67228426a69f1b1cb5585eea0c724ec831956ca55b17bc2c2816f2a51464e35495150e72490c36e510389be5f22755c85f1231364e17c83df25590ad615a8abe93f328045a78a091706280c1ba81f705f227e23efc40510b11c661bd89e2879b1074a3e42b5809e1f7c88187191b260ad41e68f849b27510402749fd8512185a15ac04f0fbe1c6415a865b0cb2364a15ac7df29c2200c1e68abb15821c641e68fc715720ad450147df8e320f347e3804f0baa217c9da884f0fbe0c1c40189fb94061f966318c2711622aec5608ab919d23c6c6858747258a13e41ec813d05120f3c67c824b12d21c7c8c987228fbf013c42f8867079a3e1402793b5109e195430d885f0fbe02443f28719079a3f1c2ea85691006280c5048a01184e2e0c5a78caf0e0a3d6455d93ed13f62aec9a78f5913fa309c6318fc72a72342c27c813d184e342c63192c5051254e475588a714e22574bab53ed95722b04186865b0cb2342c1ec83d120c217ac08a850b0052098401c53b58e320f347e3880315762ae40278a0310be2b0415acc2718c63c6c67484f9184e33a46858c63258a0a2409e874711620e84af585ed09761c8c0ca82b5276927ee52e8adb14ee2a3c17889faa69f3dac5008b4f14122e0c5018f591572309c67489fd94fe2b8c54b8a6505e227f299dc6ef069a225a91dce63161d3e262b08b3a993f59ec4024719809e1c647c483cd0e0a48ec32a94e11f8e327c7ac8a9b14da0bcc99d8acb1a7e2b6a99dcf5905e64cec1798ac52f36295a99dcd3f1561327e69b8c9f2f5948ee38c8e671f1137ce272800b001a113c6f951ddabfe13927c4c04f0e323e24881c645220546d617c83b4a20717bc635885323d61eec0b780389f130f347c48f84a1c7108c42a4f899f122b0283cc56110fd3e2640190e30c360f347e387cb1406282c6318c27116226dcb348f8925462ae46c690790b0a12ecb5850e3809e1c641e688031f8e280c63188b1157217b425d85ef1b1a1614a94816f10b21e3c5d38abaa18f19540b990208e330f34027885f10ce3e14027885f1006280c6138ac1009e1c6430d83cd0fbe02444338fc70f9659a47c48585266a5ac440184bb1406282c63188b1136e2ae483cca9b15761d1c78d92c51a162e9c39184f905120f8c55b8a3704aa1e946a24f8990063c946194719879a013c42f88670e323e164018f339406309c5608e07acd2548c7318ab1280e2ada38cce07009e1f7c04897530bde4a0438c811e9c0f013c42f87df0122219c1e688031406309c7038ac12cd25b04a91894b0e8e29e457b91cb1599381e2f785852a521c660b791ea879b013c38c87df079a39043d98b6d10a536ce20f9792879b1c643b28741079a200c5608c339406309c4f0c94b15351ea6ada876193c217ba38cc7611b6653843d4804f079a1d846d98c330cb6191432c80910e0a00e4bc081e907fa0abc0078f331c0e1c62799c3fd0f66597c42a4ead80fe16126d9c04f10be0f343d483fd10ce1d8404887051866196432d978103d20abc01c9713001e36cc0148e07822601fc2bf814d0b8e06326d9c26328e930ce3b097130f52024402787b325ba17bc7fa89e1aa52161248cc7b310a51d863828760855f1abc27082ae8fcf2efc53647a9809e1ecc6d987b30f521f9c87181151d5a09bc5b694708fcf107c210884f2f025dcc79947e1823a381c49f4761809e34dc1e689191eb2013c3d9876118d6214c42a865b080a00e42118f848ec3013c1e689191ed6280c61387e10122440c01494a312761ecc3e588670fce1d8400797810d62196c39c91eb049610142128ac1275e3a7cb60961707651d860948f6b14022d3c5048b831406309c7ac883d0076044c5a185f30bde196c32a884f00722acc3b087350ffe0bbc1888ac11f123a7a3b0cf591ed6280c55982a714122e0c4908c630e16175439c82d10d2a07bc61996c10dd61bbc28f87b108ee278446c890910fe0bfc83c8b0715a62994b038760a0f35b0449d8921184e548cb0b882712aa34fc3ae971b14dd3e26a91934f0d2e34fc4fe8a549867590c7b54919879a1f8402787b321c6045448c86591866013c48c865b0cb21ecc42797611d5b) (ReplayFast.packedGroup 6 0x2a8cb608791027e20943148a19143a264c4db859302a619dabb0cab9236a1244bf495911f8e381c50c89bf0d7a06e4bf88387060a571c19c805f07b2349c5588ab72ec22aca693cadf159e349c57c57e989221c1c54d91b52fd25fc6abf93acafd35c9c24857618c165d8450c89bf130e31246a397cd8372017cae356b5ae4e2ae441e97b72d6a271c57c952d2f9a2a4abf2c5cf1f3d32ee2e78cbaafaf069400757cda47e3c5abcdc1f727855c9e1c39726a6bf4d7c77e57279e1e0c14ba187ff24521abca65569788a649d2b3ed0af26a150c6b4b8a9ca7a33dc458453a9959a1e8c56a534f95762e9c55c51b58e02124284dc77f106535f69ff937c99ef4b74bcd48a180e222825adcf210fa6279e4e889e68da3182c9d4449189222afa256d79f14d91246248804f056a2d6c25686cf19ee1e3ca6d87612fd2399c2f785ed109a12ec2989375269e59f484d88392fca1d0461786d1060a35f44058a0311624f4284dc5ed097654a407d9727028a1ffc9ce86950d8e0da4a18909b236a202c5588a0314122aec4588b830e4a40941d68d3eacfb17b42f797cd2cfa0c14bf2534f856a2d6c67b94db009e17b42989375097612442568e67109a17bcbf486cf0ec21e3c7b58a03140222c49a797f12fae1d0454d828f1e422aea147d51716160a3c53d534f8bda12eca6d97cd10721d049a757f19eb23d5c9d78a091706409455d95cf15615fbe5588a6d1b1228dabedc53109c933de248804f056a2d6c25697e92fb65fbc67b57e5907230bc36897e4987b1614ba98c2f187a20e2bf7c5ed097617bc07d885b080a4f84a9491b52e4e37f441c87410da235f440597e7940622c49a7d7e7157546d63ff86c7269e50c41ec880b140624ec54d91b5150933de7ab8a03127633dabf6cc2f10721b7414f83fa99ef17bc07d85ed10b610149f095392fda1ffc02d8dfd062e009467b57dbafd212442f780fb009e12b42f697db2fba216caff8405133a2e443ff86c31072491402b8039245213441b591451016280c49d97ed8d8620e41ec8a9b076a5fae1798a6cafd31bfc25657e582860cfab15c1e12c555f8655e97cb94a62a14ad38aba895b0ad45ad84ad0f1e17b425d8803140622c455d8abd2edf4a5455c506387ee418ab3ed021273a015c012940308fe1392863cabd26422ae2256c2b50e122d6c7e38491009e5f2c2f785ed218e5f8425d8803140628244588b83095a2a6c55d967b287a5f942aa895505f25dbc54744ad8bda59f43d4857d0b0a00cc2568abb2fd220e419b8333248e08fc0f78b5d157950f656d8adf287a4a52bf4c4bb0e825f9e7908abcafcb5dbc56557cb856a2d6c248804f2cfa17bca3b97e1218e5f2abf1cd3f1565431e2f79021218e4e74be697deafc35f6c6cc9245023e5f7e7358838afbb108c42d50c7a18e3a02bedc42510b55f5625d8803140622c455d8abd15725dbe3c89294ad930c945364b5b89220ad45ad87090ed61aa436786dd111625d439e84d92c5b436c2f78e35853e38d25adc49116b61b3c3b586a92ede1b740f090db07f605142f7556790c2399a5adcb5b092217bc96e85ed0e5e136439387ff012220e41a582ef00b64914b64899d2b46559ca3bd62d0af902f68109477017a00e2be5d3af2b46559a486c90d0211572e34b8ab8a8ef33ac00751fb950e29a46778a329f5b13e47d64fcf8d2e29da5adc04f092251dc0278491100628045a78b5b1f9e4ebcad191fb2b965f2aab3cab11572559c55957cb954a2a7454f95678d2e34fa8fdd3af2acd3f3e02784911006280c5ad885b1f9e2a6c55c8ab114da2acc34b82f323f5572e55c8ab114da2acc34b82f31a7d51de2f792dd168617b426c834b168a1ca4396810f0226003c01c820128ed559e8108e81012a10148c9c3511509418e0ee97049f9f55446759021017e0d747e74b5b8bde1ea496e85ed021e13645a28ff489232b0424895cb056a5f2c5ad90632326559aa3ec3850189464e54d91932faa51f28c9d4db060a374c3559192afb3326c2725567856a5f2c5ad8a9b1ed6280c6139566afaf5f5c3ff86dd061e37f401181e4afaf1ff435586ad1f29418e02782b50922572c5ad97cb20c62a6cbea97d728fb200c501947d0bda12ec55d869f0e8a5812bebc04f0922572c5ad82b52f96418ca6483051ba6200c5018c27269e0f64b2d8826afab16cc8108e832ee654ea831ca9b10b61014b0b8f6b1406309c8318a791d7629ea8c9c5ed0a62139464d934e96b7013c8c987bf2b96124477886cf00721aa43ff88ad0ede40cc14981a916b65e6a8c9d19315815f466198804a327013c24886a92f961b3c42d91930e825f44be9d2dd0ffe17bc02d9618afa330cc7b54eef8f7a3bba456c8ad0bd95f3e0c3868aaf971bfc24857c99866200ab21d635247617b43a29642aee7015c2f755cbab960ad4bb997c926fa527c02757c9a7fe572abb9c4912b96013c3df87bd0d521b3c01c97730dba490c5ad97b18ffe06a4bcd57ad85262d6abcdc00f2f2704642f75773a29e1c9c08785f0aedf077c819564389763c8284dd09b15521e4455355f19a2e2adaae5c04f056a3872790c69f1e4151f656f8b0b152651f4530497f89be25faadad14f232554e601a95ca934b215c16794b88923013c248885710a60b3c9ff8e468e6711dc5c4449195820ad4b21804f2b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x391442d5065829a05a40c64a1faa9a239a489d6171226101442d85ef143e28dc83291f12d4941967c08a191436261c4eb8a6d2c86575250fc0bd29b6043c08c86a925ba453c00787ff03521b62489c913275e585c83249139226287cc08d5051d3d60261ca8de4a76b215c42982cf27696016431885717421ee43dd94b910c6215c5d087bb27690c8e1918ac0afd316d42d193bb10ca4dda191c3231571548649782f91cde239c1d990d71dba07f49e15475870e205a9d6c5ed0bde0ffca7785cb002e3a6434384b88adf219440a43238646172c2b793ad10ca5fa29d6c0bd10294e7e1ff84af089614b4242498b88ea14ec257456f864615bc43785510d1115be2e5832289230dbc51b432395821244191856f070e49f405e898b271e4e4c825498bafe22a6a2b7c0bd1036174405e8d8b064615bc17787e79c6a17ba2b7c49127590c8e2488323017a262c9c793930fce2ae44c58ab106d615bc5518af92f1e29d451f8751273d1f9e2488323215e0e54c02456f86d616e425c946d14da182c54d93af0d2e585c6e087e714321d4447389ff0ade33824c5cab715722ac434b898b071a2af49d7875127e31b44559498b8c160dac54d8a6d156628dcb0b898a864751d455b84912a421244558860b1d3e28644c389bf27e21fe4bf58aa9154a29ac62483230ae94fc6305890c89232b04248886310ae2e8405e8e0f0b72205c1b584050f1e32d4c04838707223f1c7038a19142624bc6bd8ab327e2155444b957f1506361c52858098922218c42b8c6b17421eec05e8e0f0b721e3c65a8fc71c0e52e49d78427301205bc25d85f4b013286450d88e713ae60242aa8adb174e2b72c04cacb174e2b32248c4912ff1409e8138a26ad5b2bf457a96ad15fd1f9e9d78a7b15262914b7183df06de01bc6254491956e2b04c04849130222ac430587e6b0230e1c1c985ef26bf16e46f885a2a34f3ca43058ab9150a294c34b8df503ee469c7a8892d126624bc61389b7144e44149af580989221f2cc044491956e51d42488ac0b01f3eac512449189222ac43058ab90d2e24e454d4491a8ea124271ad80d06760cf464d8e34a8eb02f46c544918f9602f440d85d109220c142f787ff301a534c19d974303ba51d2c06c05302860232c05c39510353e1e17787f917032e0419d493994da0bcc49c47e78baa2a6c558836b20820e2c55c86970fcd24e6560890d9d3e28646d888e68fcf2b0c5608f29275e3a7cb0b8a191426248c4738be91272156c8078ec710860ecc1da8a6d0fce1ebc1d38f8712196026c04838707165782c04cab709232a6c5588ac115863ca45598c77247e2ae209fcaf515922bfc53a8a5b15ee5e8c54640bd892204fc05e8e69101a16042f7857d028602445a2974a817b04fc24880bd2ff7217473357f7902612c2bdcc2f315724294529509b884a0b3cb0940bd89221bec05e5055906e426c8a244a78d9e5fea05ec4910e0e02f4248813f2bc221ac41b84a720aa20cabbac5d11f3d59f64348e66a0433de42b940bd89221c1c05e4ffd90d6399a05ec491027e601c05e8ffd2cfa602481085b90bda167c225852d2ab71394012955aacfb21ac2e588372f724512876cb1720b643b27fec0bd092204fc981967d1ffa602ab3ec30509220e1c3ff967d204217b40d5844f08514c0e43597f69ffb3ff4066834315862acc5588abb2eea25acacc8a27012a4c0a7feca9b15862ae45598ab114a62aec51b896b0e863ff4513580b892204fcc038abc817b124409f9807017a3934435972730132a6c55b93f795862ae45598a8514a63f4c794862727ed601e43492fcaff71bf41c386c31ba504fe24886fb158204fc55c51b5970a2dca09fd1b5027e5fec55e8a9b09221d4434b85c5129628644df8d8d0af95fee09f91b509225fec3838ac1300b2ae45369399157a1d444a58a19137e600e6598a52aff75fec09f91b53006124481085b9017e03042cf848108fe4ddc01c800f101e108c808580395822ae45588abd15361d444a58a1915661a5c2aa97eb11cd5c86b908b16b0030b2c10757ff962a1e6458e57fd96061e6458457fba36a5fe65609761957a5d8455c556faade29226c9c7511b2504fe09f86fb092119963568664afb34a04b0c413f827e12448da85c52fb25fd63c197f3812215f2beccf0f2fa6024423584610f1a0a8c1508da1001d5f4e2e2857cadf35be45844bcd95862ae482d8ac1138e43b2363d05b0f222c42361c6c70d862f32bcdc5c10af9567e940800ea1db2c2c5308a9321da567a09fc4910df604faacccbc3120607bc202959b16b94d8e1849362aaa31aa4be9413f89221c1cacc8b070d2e46d458a813f2aa22c743cc8aad0922299405e85b9204256442cf809508ea31fc4e489cf18c624d435e81b92cfa5e6c54b567d870e59f2accc13f2fe655462488707092216e4810859f1d0617b4240847f26ee1ffc40784290d625f64acc4429a99626b205ec4910b72167c23f84811d064084aa897271e1e1ffc2f680bd0416532c397873508520b441768d7d85320a6c19f413f958204fc8da97f51afa5fcebf98ab8afef172c6364d7d892245ec4328d7d10a55fd655c813f0922172cbf9917b10ca31b442987bf084e05a425342d985b22092bf9d1b52fd32af4bb0c9c7158504fe56091b52fd25644bb08aa9154e2a7c54e9553154a) (ReplayFast.packedGroup 6 0x39b45138993146e554c542435d9d2a587407682332cfa02f45ad835d1f032af454d87990ed61aa436b846308a643545588e6d144e2acc4c3899325da30dc51b435d86ba57825adce952cfa2af455c8a9b0f321a5c5588a6d01af2adc559862701ad287e354876b11161b621aec3951d2108ceb0e80ed017a6014435823306ba30741ca83932bc10d7611980bd06ba1f9e1c68e9086bb08cc1ae83931bca02f4076967d300a21ac11985d10bda4e449cf435facf628921aec0ed300a21acb0e93af15863e04559961d2cfa2b0c82d8e6d144e4ebc5588555143d08ce076961d2cfa1f0411987e70bde17b49af84bb30324e7402b80c10046051493388390ffe1d04187835d06be267413b95ff05a20b4c5618abd20b62d6c55d47e7846603b4c02886b2cfa02f43f3981d2a9a2a6a907c475241d60761c383050bde17b46e9980d2722571c19d81e10d9a4514b5e9278aa9b2accc0280ed10d63a54558954d0aaa25acc078a6c9d2b587456147e781da6014435967d2c3a1f9c74a8aae8fcf2accb0e967d01da601443590cd1586560c51389931562155454282f90fce554e04f9093156d3b964188ee522894bb653a8a3114d2027c8494fd7aa2e2b7c522952d1fad08ce11992ed0bde17b4c06935f070e0c14ba195c70ffe074c22786b2a5db08cc9768387060a17bc2f687ff301a113c35981ab06794bb6076980510d65874b3e8ac325da3a565518a9f2aa62aa451a8a83154e189c74a8d2ca5db59f4b0e8fc71586416c7368a2714522af45588ab3157235ec64089930aaa11e423b88e705f20bfc1808a33152221fc976874317922cda119c0ed2cfa08cc2f785ed3036008c9ce98198b72168a119d61d01da60144358ab91f8e59f4af08ac320b660641c585ef0bda3664c0d8023273a047c0b7836305de3e0455e95e304653e065518a9f2aa63e02119cac315622af455b8a3714da2acc2aa8232b037605c41c814507f5606656193af15362ac48138e6cb02f140c3c354658b72168ca32859ea04f409c55958059cce03b2bfdc8691fed0c8e4348322acfb59f40765767af3e247ab0ed7fb01d90c8e3ba883281db02f419180ed2c3a16d4bf488151036168c437836b012a5d9c1c398050d523a0c3ff580595865ec682d8a9b1cda289c4978fd515095d9e0768323017a58742da881b0b465d9c1ac80bf2a755d9e076961d0b6a168c04a8323017a206cbf493bb302e1aa43ff8059062e06a436d84872ecd5bc65c286f0ac3b5bc40768323017a587493e97b11022167cc0293930bda412c7418481194a388ac02c0bd064603b4b7897b11022601443185a3012a58741c3981786d66052c02d2dd3009605654d8ac330273ca454295451afe3f52bd8c0ed017a3082b21d64315815876b78836b01da0c8c05e85b9102a168c2cf8095090211fcbd888750bda587435487ff05de0d6402c800f03521b643a0872710b610145608e019536252c7008a18ac3b5dcc71184e524ce5872bd8c0ed0b72167c23f8323017a205443198052f622b02c02c5a30d521d8c3ff86d900b206a400757b18baa590eb218ab0ade30c8c5d880ecac872adc561860b1d3e286c5098a1d13ae2fa44db9067185a2aec316869f0f4629b454d8be910865e7c2068559166e255c846825719fd587628186d69acf359c7c355d583c25c12945c1db251554863058bf5184e25546a391090d421a8c031887aa7931b6c23192648fcf28fc3f38a42a5eb1554305862725c65bc4694512b8ba24f227c0caa70fcf189c5e740ed81da2b022ecc5cf225503b607680bd2a4217641c3830525ea1f9a2ecca9b017a0c8c07695212baa3e043358abd15622acc5428ac31fa6155417c8b3f144e28a44978d7b11ce27b434a86a10d46554452981f727861bc405380a508f2451c43f92e305ae25e430985d8aaa3172c6295521aa422a6a196c06f130e248c61b908906595486b0e80bd01da5484aa88a6d15861c6c1c585cb10354bd62e792f4aa435544b0e8a9b0baa585c55e8ab115662a145368ac31fa615547948e6d19b2289c51286150c26309c49d90fd268633e446b89072a41587607695d5817a219490e555181da3e0605e8f80a2570e5440f4f8190de4872076c0ed158138d6b7f92430e7924e61ca881681db2a6c05e893901da38262e88393103503b649c80ed070e0c143f34cbf8c162acc5428ac30aaa4b8c65f40ed864603b449c8ab1156e554451b8ab30aaa2aec5428ac30d3e189c6b4493981da2a6c8208e0910ea3a9c5588a37156e182c74f893914321fd44c38cef14d9382619180bd121b2ac455b860b121a24e435487630fea1b5c2298e08921b182caa6893883430e4c6f240ed9536601419180ed1c6a2ac49b781a12c2e3e0450c8a1b130e275cb218a6d05e65754521869f121938d61c383051bca1f9a489d79f142503b6c028323017a2ac471a898127264ed493e891301d203b4895508983724222704ce091d3d44ae536961d0d521ffc9d783fd017a5ec42f780fb1bfa044c18b8b43007206a43df86d92256216abd8d2dd0d5202f4bd886d9229e043c0a6561da75e2af455d8ab3156e1a7c3a286d0a76b12dc25c91370a6a54e442d4e358646601455893b50ba2204448986651c6a1aa496e961c9c6b199405e98130bde38d43fe830b1bfa009401187890bda572436b5813a9b6)) (q (ReplayFast.packedGroup 6 0x1a5455d981f0071089e54d832d15620d7c55982270f9e03b47888e5514da240c04a85550c36164c4c98a272e512d6e4c9909286bf2adc1af832d01da2ac411387cf14da2f3430d8b5b0df6287c55e8ac3154244ae5138ea39af65f2a728ca532b4e2a125adc35f065a2ac411387cf27ed0d7e19680ed1562089c3e7861b06be5ee45ad8ac286bf2c5c1af8aa0979b089c3e780ed0c3621d4536912b07265ee42e88ac3103e1bec5e696b515811f3e11387cf10ba3a8c536917d20aa3934182946f0ffe5d0c41b8d6b1ca145f642e92969d472acc2aa8a6d1c9a36c455e8a53150a588c55d4db187223a8a3e7c0ed0cb61964113861b0f9e36c45718a7f00722c542aa8423292e3eec48181ef012a164c4ca8b8316ba45f45874db181da186c11387cf156603b432d86590c3629b46d88ab6a2fb5d64b934db1870e155430580390846240c04a85931322359e5fa8c271ace25523e7cac114da2acc3e783931bca5fc23e7ca850aaa35a451b422781da1f3c6d88f111caa186c536917d120605d401c85290a6e2b044818fbb060a0e1c5598555012a1c0440d85d10b26325c4c881a5184e0824af88227254945f630d8ab3226b15545618f819e4e3e04513512b946e2acc2aa97668f9f1f3c6d8d80714d91f3e07687011582196432d912b10c636c43e780389b632e8c21382c11b621d043f5512b8072416621187ce9b6357c46d88a191f0355fc4734ccfa52a3434264490d871252da196cabf01af4bb406b8ccf15360cb434b886b0b964162196c6970c361914558831907fa1fdc34a86430c8e24345618aa10e36289c51287071246309c19686852b962b0418c83df12961d0436b86d908da118c0dc81df03aa0cac014800f00be338e089814c865b1c1c2e5881f1d4e0dac55c8ab315820f7c1968a36921b1a7cae5890d0ec62aea486c90d0071333e54d92ed01ae191430d8ccf10d620cc41b82a307b20c641fd81490296338c4358ab10e8236c42e582f3112e25544dd8a251f02205437d980315713e068959297158643348be92b899c721ac41b831910660a8c1fd81490b9644d2667d2ed01ae191432186470c362ac4559855505e60c6456088971426252c01c874119c6243643787010aa2333a06bd2ed01ae2a6c4868ab29b571dac83b92430e712436c138319121a410434f86971b565ee418c904115862ae437e8f81157536ae55886970c3636ac560490db04e1a5c48683232ff63f1a486c31920821c0c18c8ab9121a2b02c13c65b0cb2609c42e869f0d2e1a5401c8abb15721dac3df951510a9609e558861b15362acc56086971b572adc3fa83190c163a7c6d58a19130e264c7d78590b03f609c3e7580f8be6366492250279496357c54c47cf90c61eec42a40d79536409c55887cf01ad338e6718ac2af73174400b87071e9619a40ba816b1d31338ec078aa081af2b0c55e879901ad1f3e97690271562607c32c865b19c62acc5608abd00722174841855515721744bba8ea710322a1452997b906d607240fb8abb0f7e21542028f51125a24c46318891170632cc10f87cf240d60b6354951499c74bb4c0f8ab10c362b0442e883707b22acc42e82f30aaa28dc6278a85252e338c5294c4f989e285ac15c79115994a5e3839296a04f409c54d58298d52609e3b19514a04f4bb4558981f0c36609c17983191582410443492991586409c7955827a5da607c55898250cb6196430d8ac1156600e451b85552446108cbb3cd691509338ebb38ce2927321a43818938b04b1c042e88e0eb047428407c58218a0e154ac0fca9b156236c46e08ab69c3f157c23b8e1eb03b17340c2868c9dd717342a88eeab00b01c43068574afc73dfc9388b5f203e560e0388574a4e31d540e58bb8914b155c93847ab8f562292a1bc313286d49fe87f927ea93b20f4ac1536781825272468c76b11a1427e435909e8d8b00249b346c38d8a1b0ab50c66b0159531e0bb94c6acab1abcb2a54798aae51e28e6c2f723991b1e3e586c6ad1f21b497e4e938ffa3a4a033d08d00cd101e17c84068b4f16cc2d349d393a600a272bc5d11cad59f69518a6c8ddb20f4376509f8b82427a658c47919614d9e1889366aa930c1caa455bb806656eaa63c033298d42c618390b0805b0c6401641f98d4607e25cbc027172d564e1899592a9d31a7ca744d598bee3562b2cc6550bd9506e20e941aa6970bcc9a551cd8ab64732835c38520d536ce3df8db2ac4f589c5bc48b58d4622d2b0ec2f32d41554e0bb9658aa6b0c24a9a513d854644f279bc6b11e6d553632295669ba313b46e854f58632568a8c8c4ed232149262239248a73f2d7c67c8b3703f221ea6e0c2f30c1645746e0467d8aaa33bc33a867d0c52060283accf920ea21ec314968ea6bf42dc22e50778ed641da976c0ed157d07e63ce81f90dd513363cd8b36888723ac22185910c4a13327fecf7315713b0e3d381fd2abd3a563b194f486bb00fc8c54359a2ba3a7a119d7e3157d03b60768233017a59f47fe8359143e0d742dc881b0bda49f49c883ff09710d66b3e80ed046602f47fe835d1ffa16e42d1881b0bda4e441ac83ff209651b40708e099be217ba1acc6a90ed63b0c3ff805906b206a418b435d817a0d74704835d1d2a59f455e92ed16b62a6a976c0ed04660e1c18285ef0bda603426c914506752d6e5588ab30f32) (ReplayFast.packedGroup 6 0x5522ad7c7772b5d609e0d0867cafc7359c51255af8dae1404ad74fd78dea20041138307070e4a2c6fd86ab1fae5c1c0f081e30d9a0064914922124ce55245bc928d1e5a153c2595707a51e58ee3bb846d1c6d3f5e37a8387251637ec35583071fae0784bf192289faf1bd41c3928b1e8a58825bdd81f1002089c33e8b5b10ea609c5618ab1156e15545bd88750c4e417c5138a25132635ec6138fd7305e0e44b1d8d5f2e0e569c517563b952e58ec68b582f8df6205a5bdc87507262deac13c4a728e956be23395aeb03f19f44008deb044d603e1c98ea4b0171aa43b684d91b1d5d9e37e839121593a96183928d251e0cec0f1808300512dee37d8ea496b72d6c976976716f55fc6ae986de96f70fc499c8c2f0efe1e0408a93df187e42c41358b7b085d5d9e97683f1070e129c9459339185e045485852ed8ed64ce267dc6dd01221b6233ec67d156531ae877887d85ea3eca33ecab71002089c43e867d18d62ac45608a6d19f64b844bf905d957a3a563c88aba99f71e3c2aa86b51586189c3d787a31fa6417455d86a90ec63a5492c91750e6e1ce47f2803908a626440a792ed23fe164401d89830dc2451c17a889693cb27943d84c6b86462d6c67d8b1718d6416a67dcb5b18d61b1a33ecab110fa2004113867d1432289c55b8cfb1582182c6948ac312fe2aec97096369d7f00e432d885692ff1aa46b78b950cb21ef44bf84df10a62eac75f873e9adf36cc8f8963d007133ee55b8b5b1a522b0a635c76b0d521bec36b846d2891313e861827493e30c341b0467d956221f44008227130e24bc4c98d7b156e29b42aa86b5207619f456186272126164423a89f114a643dc6278a3726de2a14178836d014e07dc052834f0822451a627ccf1186e02646b749f18df6025455b86b513e228dcbb385d106463694229916a93e3025481d8cf1186e027c04c8609150a3ecc62786a319f519f681d8ab714da2d6c560916b0c16114c67890a1146e60245298c6b21ee2af443d88e112b2428481d8555300a1ad4bf8935f0a7e27c44db867caecf0e5400b85d11d32369425b938908da00d42a9503b88ee40ea777c7410e8a2bdc3548db31dde5d9abf8c6b51f6643dc4a7936f149d5f8e0589266a4b31bd43e74d6f8c123eca635c6f51c1e218c635881724b21ff435586ad001e04746b752598db61b5c7f989750f0a2e54189811507ad43d632d842110ad364617888e696b72174a22487d94da2ae45588b5b10fa2acc5618ab7157a3f4c313925914a6364431386970aaa376423b8479137e261c4c98d7b24e243d4bf1980521265c9487b88a7166e028c441525995662d6c55e8ab1156e21f45618fd30c4e1a5c2aa8dd908ee11e4400822724b23642bdbc60d02ff05fc33b5259932635ec8498c7b012a2e240f78c4f150945866318bf52fc5313e1868d4c90fb2ae453691611002089c42e883302ae3f1c3a08b5b15622acc55e8abb0f2221f45298ddd13762eec9038e5103de0c3420e977524b224ce6b58ffa90fb155442e8707252e3a9c40b8a85146e0dac178809f00de313c43e861b08a6384442b94db175a10149be83510a5624cc25988d30022034a8b0ca6d22c22b02bb3c0392e031084b1e5161a2c22ae2b61cb952c7a5ad601c8db39b660c5408e91b8ac7b046caa0963ca2c32d6c5588abd0ea2458450c9508ac7b00cc32d91e52c1145863a88697137e261c62486bb15662adc3059160ab1717449fbc7073015479627091209b671efc1378db30d5e4576270873ea1670bc48ae4b5b9002089c5ad8c7790d249b25adca6d15822acc9fb8ac315622ae43e58801044e0e8455b860b23ca48fc63b90b302be2d6c4da5385861a0d8c9c28368a3cb15543058cb1247e31dc69482bb23ca32a2a90c845108210143c78f46a3cb31dc313855519621a5c17888e7112e10444da89bb23c93a463808e90a7ef200411392e196c2218c635941525c14bd608d85eea5db1384b1e52e190c62d8495cd58b10ad44d6bdb8ada9887029c62150d3ae022b527c0ca9b14da434c7c0905590d641527c0d2e11f024ae4076913515622acc3228ac1219a186c5508a251276309c5138993125e1fdc82786a30d422a1455e92ed014a21ec441927f0c26185445352ed8fea166437293c29f033e04970c38725493e06076861b226a2ac47c08ab2a57303b432186f510de172c2a8881f24fa4a82952c5cb1301434e53690d310d620dc8a28b991c9a03b4323980ea1a72accae590d32d9644d28bed6c7157144d607686451585434e55880ed0c8a186c43791350e0251d27c0c5551f013e4e17c8f929fcb182c5fa8c2725c247fa6b8c1f70aaa0dcc04f9521125a0d4a113c227157d32fe0f0928b1799222e3b5888b2d86287a5e6c249048a0afc1074429a92e0c141b190111e1610a23e7c6a921a50d7e0fb8373013e35c2113ca9b044e1a7c34b87f70fea03b430d832d06be1f3c5368bcd15721bec50f8fe516212f3634b869510ea2ac45598ab9179a2adc5618ac10df64bd25e6c6fb28e91f3e1af8a6d0f9e217472690551f8d1f3e076861b15661fdc3fa86952b962ac46e98ab715822af454281a1146e357ca90899086bf1a5c34a80ed06be3c4472a8a6d300e2ac455c86f50f9e0e1c1828fbb251642b410447cf8d2e2ae437a8695156e32fc560435f81da196432d869f2b96))) (q (q (ReplayFast.packedGroup 6 0x2b0c5428a6d14a65e8c55d525387de363e1ca870718392d6e41c850b288d024e5478a910e862a4a047cd8f011e1ab435587fd16b61f841f785bd001e04745bc92af0ca6166c272805d004a024a6c7c08f0d5a1aac3fe8b5b0fc20fbc0078d8f0c36194c32b803924a653bc05fc11d1dea02fc20c805d07a256be0a58092a4a70fbc3f0808f0d561ab40078d8f0ca6186c5ad86fd1dee0dac1c58395255e494c9578e230dbe06e4561905f144e53cca9bca8505e229b2a79c9232fdd363ebb985a2811f0fbc2dc83ef0fc2023c3ff8313062a363c30d8dfb29df2b0c93dca851faf294ca9b8aba9b1f003c2cf844b0bd9023e1f78b5b0b721bf43ff8315062637ec77b8815001e0e540478c350cae063406185a5088a1b5c617883124f530d62cf85a30896274e6f885f48fc30fbc3f083071e1e32943ff8f0b13a6003cbb5811d306e30d432b9665007246ec137893f251a0fb426c97070e751f865588d8f07420fbc3f088212d5a182ca798fd70d5e1ac4007976b023a30d4b32841716f2047461a861b0cae53bc01c83d92f4d547614f81eca9e71f84410887525c20fbaa77cdbb15413f5e3f08d8f1fae593a9cac41b00713f5e41096ad1fae1d0496e91b78c3646dc56153058546100a8dbcd172db2284a3f0c3ef0fc22b0277ac30d215e0e347f786532cc91f8698287fd1dea04748db8c3507aa5da43f053059d2a1ffa970c5b9258f1c1c40a415782ae20ca8dbd44709b24aba7bcc30d1bf60e2c78586b1001e1f0c08e80bf083630d463783649d2b0c4c18a800f09c20abc89c8b449b1f329418a8313001e13843548d8f132a17ca6e3c76b2891360623386d69a9336044214c4b989620a2693cf7919dd2d0626f85f293834c1469e4995822a453a1f7c3ef15651ed60f0951c8cfb261c473857305fa0bec8db43ef95622654400822725c2349c1f7867d132a601c3da8801044e0c1c56085551f8e2adc5a083931572182c4e086d1104a286450989bf130e2fa48ff8f7f1a8e115c0208d4914ce292c03692309a93352c55d4d278cfa26546988d27156134c64318d489a4f19f44ca98070f6a0e441f78801044e0c1c55b8b419f8e2d046938ac10c16209450c89bf130e351c02f8dc70679349e5a089c115812d062aa8fc715ea2c2458393d10c165f8c694499595622d043da8801044e19f469894f3132a2adc55e8ac12e7a2ff655d8dcd14322dc66bd8e50932b2004113867d1a620c1c1c393572a4a19f440082271a6210744818095070e4d5c0f78b410f6a0fbca799591060e26b4104805f059a0b14a4390610c360f644ca8d27162926562aa859316e226545fe923a968319f45588b411d2a54d25a0c67d07221ed41f78801044e34c41838b411d2a547419d81dd305e5524012811b29de60340c58e989d2b2004113867d0f6a0fbc69894f32b220f6455c973f157a0e443838e95158220bc50c8a1b137e35ec4f68c49240e4e543e94b419002089c183841d292e2d0413a8293258d2d064008227083a240c18383d729e236645a096d4a9e70fc442e88369a631ed41f78d312b5d409e4208a25184e345c5604d3195860fbc813867d1002089c1f88ab70f6a2ae40048fc7060e4ce43a08e6b2e6a06e40d38e87080a34c4a7950278f6a0fbc81395afab225ab48698ac10c1620945098be91586189c55050278f6a0fbc40082270cfa0c1c1f895af1ad65dec81381152e6a079c1509338a9e7189ca79577b8f6a0fbcad786b31002089c33e83f1060e0e44a8e833b03ba5524aaa97b9301953ce82d8846a04f0c1caa483d5004e008c4a88ff88f6b2004113867d204e1ed4970978c8f6b0c1c3588271306a53cc3da803902360f54bbd928caf1b19f44008227060e56bcbc698371e222004113867d060e56bcbc69127306e05dc6ff92aeb06f04743f0981f0be960d63db826f29e5409e4008227204e60ce5a196c2b04f2174726502787de2004113867d060e56bc35786b113a65ab443a800f21a604746d8972728de2b04c13860b204e60cc3f08c4d1e2222542175833823a0c1c946833309b2017479785f4a04f1554a69928f00be13646a385f51306186c5f48caf1542409ac13c95103ce0a7c49f49d387e2274c98b800eb03f1364946570797361e327ebc4e11b1d274e99c877113a525fe3bb8b6487df0fbc400822712fe3f5cad797070df61ab43558801044e19f4933981f304e0e4cabe8027255e2de429784e4b04f1aac400822729a64a3c03c8b7908da3cb436f850724f1607e08e8307072236f45bc86590cb6213c01c83d7057a0b141205707ab5e1ab47eb8801044e19f41f7897f24ce078c4008227060e04745bc95490cb60cdc02e81a1019156be40082272c6619f28d1c02500461e227ebc801044e19f41f7897f060e0e1c20e935712063f5c35586ad24ce532c08e8b9723460f5a7ebc8011bf6089a5bdc6a9060e076cbe143ef9002089c33e8307303e2dec37a8fd7304e5c1c1f786ad24ce0474abe90c30ef2078c1f693e12cbe449aabec30716f204747979549066601721f7d8312b5e00340ed8baf004a0fbc08a93df189a09ac217803509ca55f2ad7d8312b5e60bac18c02303c62ebac17d28d00520454aa45707b04e19f4c0f8b7b0dea2004113928b305e56bc355970708da153c0f092791e5a5822c17c307251a4a3c19d81e3301a) (ReplayFast.packedGroup 6 0x20dc41983f5288e141c5cc868f0d125cec2e7818887df0fbc047865501da16e4b2485a308ea120423f937710ba218c6db8039083e36cc7408b790f1e003c189952b128656441ec8ab918fe27246138ac1105e57ac91d4db7806a2dfc210963d29b52f163558dd2903b4f6c54044a780de0caa197cdb7104904fe3cc8d48817f0b8c1028246811f02fc076861b011e0fbc09f9807094e20745e2832f17620dac2dc9815012a169423a8ac31e56289c6bd8abb18ba5d545424bc58e02415c5618ab115822a6c55b8a85146e294c1b991a6865f1bd435487630ffe1b642dc832f13012076047813f07de1c0c2dc8bf2894f023c09f83ef017e03b432b8653070e36f42cd8bc4827f0fbc05f80ed0ca6186c047813f103a21a425388371066396c63081451be617ca63bc7031b1920765618ac1156e3cac5128c272f0a3a7a253d7fb011d04fe05f85d5027e590c05f808f1bee578209fc3ef017e03b404795e10cae194c381838b103a206a05fc08f0e020fbc2dc8c77103602fc09f830724fa0e4c3ff84a72f1a120423f86c52e7e5e5c56086b30c36195c01c81ab1e920f64946854f2096114c8408b111a462c227a4c3072e6a045474446c5860e1ffc77a800f023a60dc32b940f007201741998e88894f0e4c18385b90cca1aacb9f800f0ca6195c08e80391d124a34198963a827f02fc04783ef0b721c0440d8c77094e0e5c3628f49158204fc56191bd0c363de28dec5b90e02206c9c785a30b3e0384240847f2096153c8dbc4e50bd93d2663b87010b722ef432986571e9254ac00786ab22bb118c7f94f49862a0474059803900ba01dc3c28e8929fa4abc7118e369d135e841ea4bbd8b46167c059847f24ce4d8400746c587de16e40478701103602fc253839718ee1b1477a8f490c36194c32b915d001e0c5408e80b30ffe169402e869508ea017c7448a6715022a645de8b089d132b047448ab6a2bb1abc27082730f6e46f27a4d38f0b4633ac85e40bf87de16e4047870110360c346fd838728da457405f978d2f2e120423f96651e9216742f6938f09ca13fc82540bf861a1aac35680bea2bb0c341f78ef51e1602fea32800f017e09ca3f9c7f30fd20b0c17350d38c3649ea61ad81f0e75129e5618c35094e0fbc04787030b72363471c8e7910d25cfc55b861b15823de6558860b157206f455d4c3587de023c38185b91b1a3de477a8e3910d22adc5608c350c36194c32b80c31d135dac18a811d0072101416383d5108a0f645128c272f0a20a2061c00f01863a2261acc352c1142068179081142540be414882724761d1ca914f29a80e2ae277ac313205d37de4349298894f2b0c1f7808f0e06363419184a70b72314c362973f0c3630b435a8a2b136e28946138a27130e2adc5588ac1146e2aec536860b104a20a4bdb8cef00de0f943a685590af61f0e010895f08b91b1692c8ca508c64a1a253c38b1bf64e2c35586ad001e1f0c20d9126811f2b0c77a84a71bee1b1400c83ef011e03b432b86530c36578455e8a9b1e522ae44e389cb158211d42dc85a50a0a030c7708cd700121ffc4d68d6b101e39326fbcac31dea1b1400c84a707de023c07686532bc216e437d881510ea287c54d8f291576141423a92528a0b12dc25a85050aa51b1656183ef0b7a3bd4253808f01da186c6fb95e10726206c55e8f2b144e35ec4df97cb1e1e1b12835d4311596392498846c59572320434b86c49bef023c076861b094e3cac5138d7b1dea1bec0d090832e4221d46fb90412dca2944ad38a829bef1aa483b87ff035237dc0f250578726307277ac4a7011e03b430d83ef0b721c1c55e8ac31e56289c4978d7b1dea2ae482b836b10353bd604784a707de16e46298d8f15861c1c076861b176246bc1b58ef510e9415e64084750b4a0254823ca85204f3f5454d4ef59e56289c35a82111dea416c5588923275e28dc54d8a85157629b4c0997ef1e5235248239349012e07ec43d83db11de073a77ad07703724ebca798a269b1b0e5460e46c588ea1694059800f1b1a266a253c08f07de3bd42dc90272bc20c141c39351094e1ffc362974303565242813c5b901720e3460e8e59204d36f66de8bc2894f0e1c253881aa04f41ac05c838d0d8a558277ac3ef1c1316e473c4dbd98de240a40ec59b2ee20d941b387fd061e0c4421682c7059e4574007408f87de16e404747e1871636f2047c08f10ea1f841f7881d1dea5644b5690d3204e2b048db85a31c122ae4a37973ca04f023c43a92c69deb023c43a9056903b1f8404788750f820fbc82b96ad21a6207477a861b1586564482d90269deb0c342cf85a328ca12040609665007209ac10383cf2b360b4240ec38b1039023e3f0808f07de5e5c2dc87e1011e0fbc77a92b12e7e186c32b80c30b4a11d4561905f144e35ec82d8fc70dd15cfe70485a2a5633bd404787e10f820fbc1868dfb1cf25cfc13984191e92167456183ef04e6194c30d80191bf65decbc6880f10666084258850925613d267a481b106d15e3625a844926f55dee20c89f103de5da64478abaa77f1d0441893beae7f37ec186859f089a003c0d881b5090259948f983cf2b370a6c1764e79871639e29c5c30d08324e2a929d59b1a5d3bd655887e1011e0fbc9298ef515725cfc561861b1dea49eab9fc59f08fe003cb9f973d07e23c0ab9fc3932e7b)) (q (ReplayFast.packedGroup 6 0x238a869d645031541ce2178c4e9ff32e649574f758066003c18a8c4e9b7736ec4204c4f989e0f5a779ca7715b62a3c7738a409d4f2b945408a991dce292a749c2690ed21ce26f9c4870d1536f60128ef29a5709941ea4c35806e00d4aff85ec976f29dc1788a8e97372ac45598ab7158629b45428a370c4e285a076c46d288d02c605883ef0c8a03b48bd88650b962d4e5ca893f8a8e1a22417d5911f8e20bc6958ab88d0f0e4c5db46838bea04741e5953a8bb3035c01c4473a4420d8a20bc86f0e06176206bc38b271502c61f780b128160fbc058864101da36f406b97f8841f0c4c8f983cf07ae0a6cba640d78c8216d4a958bbd28ca5cfa058c3ef100202c406b41d9a37a2922058c3ef0b962d4c05840c9a60a0f3a058c3ef019202c4bfc886b01b30fc441b40b1819202c406c820f07de494c20b91a303b24a343c491ab052e24fa0ecc3ef0192076405880d9041e105c561850321a617b220bc6fb060e1a0c356926703424a9408e957d07da078c74497f0841f0fbc93d8417041e11cc946878d00464c5c7fc447389b25cec95791bb085e2eac1638472841f0c1c10786b10d5e003c08e98370c86191c01c91bb058e30d474444178d52602c107876f27be09bc396973b085d03660ec80c901b253cc1f897f881b302c406480d9082d1a0e36c86d703b6078c236982e88bf289445892d91575105e18383ef03424a94a9e8009023a430cabe40d9b0160892058c1d901920fbc2e59303070e37cc4c080b1080a1064b3286430a8e5c9c3e08e9315822b0c1c38307289e2894613958507b20ce419d91270d165f5c83980d9178502c61f785cb070e206c4c09303060e0d841b194f3251a0fb42a69309192e0cf405880d922ce190c01c969b2692117c26a87830a15083ea8a9647085e191ca3841d9819255441f740c987420fbc107868301920764343841710d620dc419944707822e6a0eccea701931a0c107840507de172c37d925301922b045618f75289e289455e8df3184e10bc01b82c72e2a209c1ec893f24ce58f40069595090a469c0ec81150052153423684ae9eeb1aa4202938f059e0b1ca8a873f0e82453c2708115234e0f647ba40c987de1bec341820f0d0e37cc21780c9058e564c18a811d127e56bc02e51a7aeee3a227bad1a7104d1a1e2e58017072a5e0c21780370d0d1a0e1f786831eea5fe41f786830b9639e4107841908361bec00c80390c86151c25b868b0a5a5b9c2f8468387de4dbcbf2886b2ff1083e10786831d4f0fbc7ba97f8932b289c342c99323ad1a0e3428033006e1a0c10783a107de265420b86878b961c1c00b85d9072a4a8434392a6932b1a0c1f7886b1b7a055c753861b29dd1a161f786850b9626543e08df30072190c2a38b791d26003c189929107a25b9c3455291a9421a2a749c54708fa57fcb33499587de1a147ba94fd0072190c26f8b79132a003c745954127b64a424cac3ef0c864b72342c683041e0e841f78685132a105e560917d082d26561f787070bb255c49d64683841e0fbc34180331d263dd49a48ac320b6265449980c4932b4d24ac8830d06d237ec0f782c513294d26186826f1e160f5c08e90119dea003a7bac5cb10d620dc1fa94470a9a428a749c30d2fca0e34435836106c640440f782c50162003c7858dfb2b222b0c82d89959d262b02341c5cb1cf20c343418df30072190c5bc93488d0b55c46de46838b9639e4186838d06c208240d281ad036250da107c3ef0b961bec929820f2b36006440a8995006e4a843418b790d092656acd83ef24a61bec4ca94f7041a37cc01c864316f23dd2a7bcdf329ee56c45bc4995932a0fbaacdc20f07de1bec2e58e792b3600cc0649593062a047402e95af1d11564e9338033006e590c007820103aa564ab21c4632102555430d8ac315425906513963b9326568655891d795662a148eb8a36ab370fbc92986fb132a37cc01c864316f2499cacd95d703aa468cad086db1d3611b4b368028abaf341cacd55a1a3464c12acdd5d716792656a7e80390c862652a7ec6471ef1083e1f792530df6083c6f994fd006e566c342800b062a047474490c307ae100c01284e52c751a16933963d062609ac1e783d70d0a045498286d8ab3700dc354826f2b360b34ad0963d19230c5464855a1ab423a2ab1ed5d71fe5566e13786a9120a0c54acd55a186261a14ac9559b84de1aa47a3873f2b923fcaa7ed08326de083437d886b1be600e43218b791eea265626f89949eeb499ca7e95a12b36118c23686d51eea003aacdc6db1fe625d4acd55a18dae1b6423189752b4153f6b1e86db0dae468ca7e563d88c611b4943800f0d0a1b647bad66d0f111a164ba8f74841f4dbc37d83ef0b96005c2ec8395041e00cc953868516f2032cab0420fa936083c0ea8e9b248e0922b1dc3c70be5566e18983cea9e70c1c62683cf022a04744a89734a9230da4a07d22107ad4f6e08a93049ff30a847fc538f9be610ba9a4cdfb018a0da40d88208a623027c51b52b18aaa225c48f97ee9f032de413582612de9035e06b8f80a4f721ac0ab525390d651125b1d08116c61b5a8f2c2f1269146f652289c71481265696e8b792c8226542f851ab83c63fe28d3ca1317d23f4c42150818db60a8436b4f799ef2046c5bc9541001d3de6019803523c93d261ca8ef69be7046c8d54dbd90d6) (q (ReplayFast.packedGroup 6 0xc2c94080811f8e114c23594e7022600a44fc959110064b1e50191f398c656724fcc34b228a505a47bc05b2546196c32c865513fe3c2447b89f9060a108c43c941293f34b1c47b89ff2b22195402d865b23e6114c230974b29ce003c9228309067e3f1c19d81b903a60dac6a188072b722b6c54789f914b947ce47b9591258e1614b5884bb2fce200a47bd2c70cb623dc8f994e691ef016c41d884f25464b1c32a8f090b0a5ac447b830506d21ffc1039037889e003a47bd2a328c612ec18c861b0ad2202c50188b115722aeca1e903711ed52ee2258f2ca06f1d0c55e48f7a8c6202c5058699136e28046578a031162318c35d8f2121de2be447b8f1f89f213cc33a4c57955a5e7c53f4a6b961e1a6458344a19f8e200c5018955161e2c5457e8ae3299a158429f8a6a80b74b1c78f9429206e114c235974b29ce160402d81130942128c01494fd0caa48844ff8c5708460d8cadd839e98af5634a31839b29fe280c50095b918c62d3ca898ab923b21d04049883910660f6414d829f052a213c62b82d1049207bc6688a2ea06f002c004858500aa34ca535d591100655ac5018c2712aa10dc22d895912ba52ecaed9585206e184445383e107ca29aaa5dd577160e52ec53f54f79cb620e278fd2c70cb653dc22994e71e3e4914735883929fb3f1cab554f7a58e161492796b1029639ac25d88392b223f1cb1854f388465c4293cc70924f153be012846b249d4b1e32d8659258e00e2a66cb15160e1e446b7549390061f963f28a02a7ab29e453d8ebb14fd01ee03d857f8b8e15fa963c9ff258e107cb8852c7a58e4ce441c944707ea11acbcb924ea58f107c32a85690e821e0c73592c706324a8c1838e87187e4884130826b058a04740148369001e1ffc27484310d2a2aec55c88f7a8c6202c5048b8313da280c6318f191a86116c4af88f7150a2af4994c79116ba1f4c14193d4a58f196c32c932929221394a2392af258d5246235850328ee17ca994c00b08c2493a881d69f0bdd3fd696e85ed0bde13640878edb1fe940ce0f1903286ef027c1bb8dc326512eae3de84df1756440aa38d3430e821cdc96e85ef09b23fd2371cc2712421b8aa1bc7732ce150563a089e11581387e3508e1ea7bf1d049edc803276b280c6319316a75b0e141b153a59b662db29c9c9ff157d4e3e2f685ef022a4d3ca43841d1d0e5aa486f537985ca077412447e59f8e1f924a5c93b2ada2a6a371c94b0dc62efa9b3cc2f005220e414f86d8a69f0f1c5ce8838a6930f64ac2533d883e215a5b1d26716c54c5e8ec8ab8a58f494c0075291822a052c7448b6ca4a70c4c01c826b172a0f3a918c1ef16b9414e7359052a3e7366492297df1e3d279e4f387d0a36f2c1c53f917114c944de458934f215f2c545879295160d364e5828b1914c62aac54a8d9314f940deb628aa29adf1d0c8f04c45aab617b2507c36f269527fe4ff8a0f0caa42bc2d78bb3297e38c49b38fbb1889283e4ff8a0f10c621942e290e51ade40dc407946d2fa62d0c855d1370a0940de4ff90e51ade40fc69185c5103615f42308091001e3fec39495749adf27fc2e28d6f071a5f4c23090372e96160281bc41d1bf60c3435981b5036252426dbd22106d135be507886310ba1e0c2e297f31035348e20e8d6e9667196432d884f007208141b3836106223c224ffca0f10ba2b044ff8a0f10c6217459986550b5e51ac6db8d232e7e52fc23f83c5299a00e4007841f04d60c4c1e78dbd236d348e6d98ef5220600e2599d0e513fe283c4318865157a2adc559983315721d4434b8a850b8a2aecbcb8791215629b41788b330afa114c2308d2319c232ac81b800f07ce183c23b856103222d5a855c7510b8a0c1c5b587ff1ca242ac4e451f1937e3122855cc632155440e32c87bd09be440c2fa86af2b5939a6bad818a93ff39a44ff80bd0b92206c1ca8a0f10c621741e28a6d158243949cc8abd150a2ae46c98a529cd327fc73485af2e7d39a6507885d158227fc05e8a0f10c6171440d836b21ca47c455c8b6b157a2a6c34b875114da252c734934a988b31142f751f18b8a27fc05e8a0f10c6219400c939327693f66005800d062e3c2a503d539084e31bc9bc49ff941e218c42e89ff0b920f145608abd15362a1453693f714a60db450390e5157135ae13182df05a127fe50786550c36218c42e886521ca2af454d8a37156e2acc5608a8515720be434b87510b8a35ac5298b6b2c2e29b44a5849113fe39a650c805f137e4c6c2c14d6b8d2e35a42b082f91c3e027c0fb83731ad60d4c4129105125a183c63192309ad728646138993267a3d025b5c5c518a5283e8d38d6b141e4dfc5b5885723e250525b5d37f084a2dacb09885296d710945b54a0f9ad6283c6b78e012aa6214a700c7bd1729283e6b59709141e517c7348a6d15824ebc2b485d5080a17145ea8819274a2af41b58397019a2ae43a895f326963804096803f02b23f62507cd6b2e1235ac7878e6928be171440a80bd10a215f42c08a0f2b8946f64cd959e9d7f52e475f4d6ba8be35ac2e491bd2287450c2be51bd8b92205484197f49ad735ac8d185c517aa5fd440a51aba4ba0f4a8d1c83b106e450c92e85849ad735ac3ff805500b6468a8d3c5c5258d468eb8685849ad735ac5eac6fb17a945ee4358814a2cf524c4d651278e821b5cac848e38236) (ReplayFast.packedGroup 6 0x47a878c74127b641e653e8aab160a2c64b6891d8a06727fc02d80550cb61964b52903293b72ae441c874113b540ce230846f08a62afc00793df27f5276e9268abe86ef4ebc58a8afd160e2ab45718a4914fe2a5c1bb903106fa276a668cae3149229fc54b837d19a1364e6c98b12973b2a9458383df2ded283e4ff89ef8f7e387202ac05500b64b74bec89ee93f300cc6d9811e93df015411a49c395ea2a945208a8f15b61e361bb910880ab27e432a805b00aa4a8cba992810b0a5ac427084d9272252ec01490330cb6196402d89ff24f200e400782630d620c244e14189804a008c4f7878d09c25bb202ac05516d9034e37f945a80ab016c3df89f90b0a5ac4270805f0afa171c4ff81890cb6196406986a90ffe015400793fb20161d045078803140624846ed40d380b61efc32a89f90b0a5ac4a5d939109c2017c2be85c713fe062432d86590c3649e45ce805500a23f440698b1314fa2aac5828b19152a291c1b7875126953f4621194bc9dcf5bec9ec8a30973b15f42e385851e72493c5ce800e941f29f45558b19152a283c5234ddba75e2c8c5368a9b25822b025cec0232e0e4fea4fcd3a500b5062632d86590caa016c4ff857d0b0a171c9d296b109c213640c49753168a0d2a0c4c1890d525fb40a590da831352ec9c8805f0c3649e40c4872f81a62afa0c4d03f2b661ffc3978729107220cc0a583fb109e00e41028d6a81a7200c5008caf169e280c4908b2315722a6c536922d150a2acc51b8f4108f23b9c6af847720f253b202dc05b0c8a16fc2f7910b2ace17b43c180d31c46024401a85470a5a1a2c25b8141031203942c040d3aebe016e4ff8abf1bb611bc02d80d3173a11ac4fc84531f8e56442f684bb1006280c63188b12cc127e6ba585ef0bda59cc4fc4ddb81a6016c2f78b3d0ec12e764ff8abf01a6376c5ce846f08a653f26edcb9d08de034c02d85ef0bda388cc0d80350046584261ec1df04812e7602d8234967b536c0b7885a846b5efc87840d380b6034c11a846f16f20c1c2f685ef0b0a046c5ce802707da1c8459e91dc973b2c7c281971911df076c93b40d3a726016c0698b9d08d611844ff88ef0bd92e7611a80d308d64a34229830700b64ce495197450e820a849c78b25276a202a390c41f2f39034e06989ff00b608d418385ed0bde046c390802707da227caff88efafb6387244fcf81239d1c862f785ed0b0a27fc58f84d1172a527a069c9ff00b608d499a83071f8e0c641d085ef07e24ce47e48585271e17b408d94630e82605c14b82a100be12ec4058279079e50fc5018a091416107c10888b111a657fc55c8abb2b3e350c0c881cd11de23d4483889f002a2a143908adf01a62912390c79117920964390423580b608d42378c3c967b11bc9339361167908d602d89ff046a2c345898b050d321d0c5ce8b190f2217b42f78b79097604545d389d5137e4c6c9274c3d8bde2de408a924e973b27fc5828a7d161a2c4c3a186990bde51dc2f68b7929de045422984611c465aa49a7944727ce1434a5f9487079e2b8454a94f5080a0bc435d8791137632ac5a784771bb508d602d85ef022a17b45bc89ff249e5aa470e85ed16f217bc08a924f2d523f1ca43845329de511c5918839100a1d04963405ba726016c23790cf0b0a171c11a928104762e74b5892670976374ca318abd1582202c55d869f0e8a581a5cec05b046a0c1c32a823b219e171c23792811e125d4c2c2865b0cb227fc43c8039083e499c61e85eb07a20f5c19b8b9d0db930f6183841f28262aecac68a03184e2b0455e841f1d760f6492983cf001e092c7e8847529d508ee237928124ce30f211ac05b08de161486785c71e7217cc25d8235047544de58a8a7b07be2aa26fec3a516e908ee5608abd15761d14401869f2c0d08d602d846f0b0a433c2e38f390be6195432c89ff29c6213c4258dfd04761394005800d0d561ffc18b8abd15762db411a82050f221a7c0f78f59187108ee3bf94f6846b11bc2c290cf0b8e3ce42f987fd00aa5fb4a778f0900461394006831704ee0d9c168839f047608d436d4dfd8cb6196401c8abd1576016ca71884f08de23dc162824b0b0a433c2e38f390be612ec6fe831500a21ffc1b486952b1a280c45887910e4937f602d90cf0b8e11bc2c28f390be612eca71884f11ee092c92e883918f21d046fe4011802256326fecb231016280c45887910e41004650588d31406248459186ff0482091c0dc8011150a0ca45388a3101a7027c06948f7992223da4fcc34b1cd61e1c6fe89f8a15f142c94644a188460da202dd3930cb6196401c865b0cb2128402d846108d63d942f98d99001e0c243ff81ab1dfe20ee946925280b7128402d884b1076200c50188510f1e17542c290af2d6212ec89b50af860e524a250c05b0592212c41d88510f1e19542b485d5215e324425050af80b63f1c425883b10a21e3c32d86590caa15a42ea90af08a61184a73800f09420c4c8d58a03100a3dacb6a8b22a35756448f950af80b6212c41d878f0caa15a42ea91ab09433f1c25088032ad6280c50484f917061ba4219845b12b225a48578517232142be4588c272b221c74acb90aea357016c164885111ef15f42c285c71e7246aa41dc83b106620dca4882a30f0d1286ac888031406309c4128aad14fe0bcc250405b8cb6196401c805b11ee))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x280c5008c63169e3bccaa5965081fb5d14afc8265062601541e782a3053603f21ccc5c7096e005ca998abf164620145018c632a7d0b4e13a906084ef108442d405b846a0046008805b29ce11bc6cc407bab1a30cc8db405b80224a04008807b0cb2196c01c80550dee1eec005800900b6161403f96b10f0a139436f80270a9e520c0f2407b80224a0432c80110cb600e402d89ff0caa004403d80552a4e1614b5884bb1266047a02dc00b00aa549c08e92af062a107c1e88dbd09c9004632d86590072016c00886590cb611ac230800f10765d2c184865513fe539c9518f09031249141d88efe80b7196c32c805b0071083e0f186de80b70044ba9805500b6499c3c28dde80b700442c293350caa3c244ff80552a4e175402d96b10976047c6e98189206d047e55c8abf2b1a518c5018a01184e22c45a78abb15822a6c3a386991a161c8c5428ab3146e0ea46fe405b883e0c1c7e3805b06c60da419982c5079d016e55f89fb2b19004632d865900720044230800f00aa11bc22989ff2a4e195402d8f090312047c55f41898846081c1878368823f2b04ac68a0318c6552c55c40fd9e86160202dc01129ce11840078f650b8e55d42e380550f76196c32c86552a4e27fc20f9253022a09ac982840322aa083c04882e1040e08043f68399093e4a9a008cb6d0cb2015402d86f724ce433c64386db12fe42042e387410f0a161479c925d0be6139400681e50cb2161479c85f309ca00344ff80552a4e004413b811f157e03f4560411f8f76108c06a40fd96465f42008c05505c63ce402f89ff0caa107c63c929107a60e6c17782c500222afa05fc389002e02fa02dc0550cb2195430d952713fe15f492794ef0b0a171c011805f24ba050c2f984e5001a113c02d8277157e1eec5608abb0e5e108c3ff82ef01aa3d647b58a03184e59e44f088230e8e148c53b40d585c639ca02dc5f3097615f42e3805513fe549c20f88f718f2092c7e38abf2b1a280c4588ab915822aec3a3872280ab015432285ef0b7e016c029858080b7016c02a864525ba586402d80550c8a17bc885956716864b7406a85bf01fa114c01c800f02ca1a2c24f80550c8a559c02d8b432e0216fc2f7816507fa1a2c29d89ff22161e340b688ad0bda4fe481f805f1e724ebc59180f7100a0e645018a0918c6309c49089ed13b61e3c393977f05a61f5c89b96f281fb5d7c02a40d580661efc4fc800f0d62062202ac05b023e1ea402a97932c05015602a846b01aa1ea402d811f141e002467b80fc8f53015406a805b08c258621d8c33b03a60e7208fc0d500aa11ac02d89ff0caa196432d90330616020401c87bf01fa53cca148f2f00ba17ac08980291e9e0a8c1508da081fb02041a59145285206346718b4481ab0ec406a805b01fa047c3de97930071047e08f89ff01aa38721d8c9ff023e03544f7805a823f035407e800900aa11bc229805b13fe17bc67b962728521ea402996030b021efc25197dd023d0c4600b92a081ab0154229846f00b6196432d80391b6603544ff83110f190dde532875114c10c4655e93db157206be3a88ac081ab016c32c80fd0cb600e46d9800900aa27fca1480d5157e4ebc2378453164656349ed8a030e82248441c809107b2047c53684a3210d03564ff8abf01fa3fec34a86590cb600e4211831113fe195402d805508de50a46d982a700121184229870b1006280c5048c6312422e0c0d78f59073e3e541b181ef012a48842f9872910720f643758a9b15721afc06a8a6d039233f451740d59006282c4698f59140624ec631924d0d7e29b40e482f3145e035453041af80aa11bc02d80fd0cb2196c01c87bf0caa50a47fd869526fe108c18883431b660a9c01d846b08a61c2c2b482111fa25b545998205012a17cc1b58d6b0e5200a441c812907b22a6c55c880314122e0c50588d3140624ec4908c63249a1afc1458a6d038606bc90381ff11f22d7c43f875320762b7a0d7c28b05e60c9c0d78abd01ab0a2c3a9879b19f2229c48388af113a0e9c00a80d51ec205441d841af948a01d43a98f6e823f0e6c55f882116464f6c3a0883907b250745e68a6d1b965c7a07ec05b20663bc44ff805508de40cc235846108a6016c08f81af2e02003c81f80fd00461e344e1808b06ee16b42c049c380b6015423081af001e40fc08f9701206627fc2e3938d17391e365898b0516321d4483c437788d603f413c80bd029e11bc2298803140628245008c63184e24844f68b83169e32bc4ed878f138607bc1bb878d19a2128c2c0478da75e3cfca0693991df607dc52b8a2f0f1a2982668c1d11b25270e9d7920719a2270c5814d93873609125cec0bd08de11ac22985c71a3642ac01480171b263d5c5018c63184e276c3c78b9d00be4cda5cecf57140624849d78f55173a29da7aacf5714122e0c5018c631eaa4ebc34b974f0d7e148c9d183df2cd5276e35890450e82476453b8aa528e22c1a0d7c11f13fe0154237846108a6016cb61800f0d6200e4a2887bf21e21ce208fc9ff00aa11bc819846b08c2114c02d88210bde047c08d810f001e02f40148b450d6240fc41c93af07b20a6c14f87ff035e276c1cd82412c1e29b4b8f8abf1b97200c50189211c322ae40e48a5293b74cdcb3e805f29ea372a08fd0330bde0154235846f08a6016c4ff811f028a276a08fc029286e) (ReplayFast.packedGroup 6 0x1554153869f12aa2adc3c6860b0cee38146a387a782a6033c6ea478d808e0bbc04a82a7155a27cc17f8423228e0d8c04e838514910236008865b0caa10a4113808d056a1eec55885550a863dac403836b164602fc59990e28a87280c5008c270a862bdc5538a7923962c3a2a1c69f18ae150c3b0c60b1d3d196e32a80110852089c04687bb10be533c8718b23100e2aec008808d0852533c558855514021a7c256c4ad1535150e53a979f154510a655f865515660234a2082b50baa150c2148803083e0c1c3f244298852196c32c926712fe60c441d982e8a87023432a82b50cb6150c7b5880706d62c8c1e680bf1665150e008861b011a1f2c55882a7140628045058bf5195e26dc4809043156e1d8430591ff0cea19dc78f85110a86054c5a34761811a51045604733904a3c7ca13449b940232bc4808ab288531eec20f811d1922313415e928d0a9e1fb428192ae87332b445668acb232a2b4a046c0110162023208fcddd1571023632a80110852089c20f811f0cb6023418387ff0936499a046c61b002219545708ad10aaa2c4c58687910d3e376423a8227083e0e646138c6315f62c143a1940723b21af458c845303720232214c65508522aca397d7391b9a2b8a214cabb08522af22f5c803141626dc5008caf1abe029c0528b371182256c0398ccb1e3e1172214c11f0c3601ec250869f085112862aa8803140232bc2c9809514122e0c182842324620da2214c07b0c3610a4542449b823a324461f94348853200c5008caf120215542c98a0917060ec65e9873316b903ae23b80a7014a4e7c8a387550382350a046c41f060e196400883f1187e4754bcb83391072045404680eb01d26084258411f823e2afa1ccc7910aaa1a7c6ec847708f226444e4904316ba02540f78b891c1a2a5208fcabd0caa2acc08f80111562155430d8803140628245008b83195e24048218095073229e492d903b2abe1a7c23c81ef1712255453482ef09410e6655d85550d3e5e7c54d411f95761954559861b00f6200c5008caf14122e0c20f8901208603f604a8b5d08f211dc0f78b891c1a2a1203fc0952e1e1a7c23c847712aa07bc5c482ef06d22a3203dc011156101762aa8d0308ae34347828bd3199e35bc5a4854080ab20dc829883280230154008864510ce49a202dc17310b500460088b4300ba016c02a87b31fea00e202ed39300ba015402d85ef00224b743d997dd1b6611bc22980332a525c4c1cc85812b1a01fc501811318c6003c55c97810e82476202ec0111b6600cc3b0805b8cb6196401c801100b627fc02a82b52e261ecca9392a300ba4dfc1d8802301125d4c2c0846f09361fa471f8741073a3c0456083d9157e3cfc50a405d8cb6016c951818d13fe195400882a70c360154b8987b32a4e1f2c2b485d5109e3c3c03d845308de1184007830b010237842c0869500fe04a408f811307b2017404a8f2f08520dac55f8807140628045058c63184e32bc98b8ac110522ae44db92cb05161d6c30b8ab3146e165c23c8d4480ff3b6c01482e11e8501ee7878db30caa16148de94bb2d61016e5b6805513fe0ad400897130f6603f41d88d1b00aa00443d9971313fe0ad407e83b126fe549c02d83fd00fe1184237865b031a0e6c08f800f2f021d0455c869700f638fc1718201093e091a03dc07b157d0ec676d802905c21faa0d5c7e3057a1ce207ed3930cb60154008807f08c20e640c6952700b60ff407e83b1023e003c358903f03550ec602a801100fe549c02d83fd08de114cb898edb0052098cb7082a50d2a2ffa1ccd4291a365ea400740fdae261f8c17097810052003c68d818d023d01fe32d8659007201fc02a805b0caa186c4ff82b500225efc9bf87cf0732161203fc65b0cb200e442780552a4e016c1fe865b0caa186c00897130f6627fc07e97bf00fe3b6c014978104c65b8415286a903d2161406a839980be1cba0d5c3fd1006280c61389211bb6017c0a685eb282a5bfa08fc1131f1501fe00897bf00b6195430d89ff00aa0ad43e7858500be5ac403f84e1001e40fc39740fd8fc60b84bc082af00523ab4007405b8cb61964b5a801180b600442f685ef01fa11bc7118035006e047cba596cf1b32109cae49245060a374c0d5833e823f27fc02d80110bda03f471180550a92549c23796a908d612ec18c82b507420c1cafc9745290e4a347e3819103ae09e419c943f06d6084417283990fd903f602d92a3002217bc2f689ff00aa0ad4a9392812ea63f2491080fd0f761ee488b92ad16c612ec08f83051ba60da422781b10d6503f600880fd255a216a07ec05b2ea64a0400885ed13fe015415a8b630022016c18383a12ea64a0495185ed09760c644ff8055056a549c7e380fd0a9230d4268852d001e12cc014928d0322075c132801904f25b3417282a504220dac1ccc741157e201c5018c6311622b0455d8ab92bd61c8c3d38259258a5f1c48540fd8bde046c5c985ef02360c1c7e49281254617b402a8039113e03f494680190a9e5af425940fd860e3e0444f82e32aca542c946405b80b603f402a952708de114c4ff80110bde03ecb67840515822afc4018a0318c6252c53c8f1b14ed03f602d801100aa03f4b5487bb0f72448207ec011290e0e8402d846f08a627fc02a9527056a17b42f78e230a5a1524a5f83991e7203f42028abf2b1a)) (q (ReplayFast.packedGroup 6 0x107c740878f011a36cc5bc80331f8e1ba423a9402851f01fc55941bb87b2148a075c47f280501fe55f801101d6023403f80bd03762ac42aa828f0f765f745608ab71536200c5018bf50b1e47fc3b186298d524b922c7cabb26d62a12147c08d01d627bc14744bf9fca3322147c011011a03ac03f858915620a9c70e878f15820a3c2aa85891006280c5048bf5184e27b425f8af7191e2a9c88283b1216e43fc31444bf9162309c34f92b30e8a27d475d912f154506ee046807f01d601ec0dd87bb2fba2b042aa8803140612fc3058ab915362a1417c86b6837f06fc40141bb80f61554046807f002203ac1538803140628046138caf0b1e1efcbee883b097e182c4518b03154a2a3c93f81bb05b6189445748a39006280c2c486971bde196a25fcaa315ea2a3434b84be907716244018a01160e1a5c4f9458f9006280c61388b10aaa3f1cac889550b1e5614412973724765b04a91879107522ea22c7c2a7161e163c57e407f811a107c03f87bb10b5196655d88031406309c55b8f29158101fe2ea801101d636cc20f807b0cb21ad42aa82a71006280c5fa8c27107601fc91d8b0f1616209441483b10eae1d648c086298c521894488407f9006280c6138bf50aaa0e8403f8b152e6e27d44148d47104a4604190889d8e9a509a03fc555100628046578a0917061a7c5e987911b4e40ec03f483b9162309c57e8af91dde2bdc782883b25b227d41ec824b05de0f3a03fc555100628046578a0314122e0c4f6851100fe164a41dcafd15f23bbc4134659854e01742c78b0f161637bc580458f9006280c613858f162a501c581458f9006280c5048b83184e1e445ae92b3039a2c1a02ec05d15f112865d781df0051110e1a686ee85b718a48c74285959a2b3c40187450f22280c5048c27116227b45c18dcd2bea3c843e987d12076183c30882850a1e228a0dfca031402309c7038a6b13e503ae0088589054e023403d8555093620ec05e822701d61ad43d48a9b156e2af455d88030d3e1e445018a09140225544f68b83195e12b417c903b17a62a1428884a081d7023424d8abd0022162403d85551076089c0468803140232bc5018bf5169e28245c18a0b017a0a9c01985d505b61c2c3df97dd15362adc55c8a850d2e3dfc17c8bd3113a0c6442d84052c5e294c0758629117225cc0df835106d61964a3141bf8c521a5c2aa858f014a1bbc2218b3a81d706fc30680ea913b2a1417c855514da2c8c8b08b3729da432a16dcabb0b120044113880314122e0c15382db156d226e40184ad140120ee046849b00f6155415385d51b66107c55b8abf157a2aec3f188030d3e1e4435a8a09140227b45c18caf17a6369c81d80fd0fcb144482147e380ba2aec336c80314122e0c16dc79116ba2ae40e6c803141227b45018bf518c64c843a18d0d03261f4c109828305b6220448b909711e2073202ec803140232bc5048b83140622c46318fc715ea017457b428f9552200c585869f006600dc0088a03140259ec336828e8f5300cc01b87bf0d521dac77196e12946440a336d7dd08460c149ba866c8f4f0c14336c6552ee60da232cc017140d110e22b84428cab0c141b0947d06d117ae18383f1113d144631488b9166e257c9af92f30cda555c80f449b90be399a21fd39129a110a66fc940481d715544018a03141228045058cbd17ea2e0c65789b721de3c7c6a390431202357c66a8677014e11e40998dd501d607e47d9408d811a2db2075c0a508f211dc0538b3b100628245c18a0317ea155434b8f7f01d61e74903408d802202c404641bb854e06ec40183b18c16280c5008a0b18b22fd465789b71c0a351c48090430cea19dc28887a683772ab40dd8a96837f200c5008caf120211dc2aa8a0917062f4c82180eb0bd506ee17c88030aaa280c5008955195e1a8c4808c43208502360088655011a36cc153861b044e06ec03d880315822adc3058ab3140628045058c5909362fd465789b71c0a11e41d88d46837702343c6808d1b66195400882270cb2186c03d81bf0d2a1ff435486af0d624b54401800f14062824500803b18c62fd44488b83195e10a42118ab715662a6c55c8901208611e423b809506c63f441b58a530e1206ec21f8a6c837715547bf9097037648da21fc3850ba60064bc644298022186c0468db30caa089c4018a0b136e28046578a091706280c5fa82a7156e2acc55e8a8515721554480904308f210a20dfc07b011a36cc32a8011044e0a9c30d8803140628044908caf0f520d0c2118dd30fc62adc5598a6d0aaa2404821847905e611d404a818910461f940dd8b371c36451c6738d89037e407a0ddc803140232bc821809514062fd484b890108f2155450589b71412224449082a702a6027421f8a37121a294c7f88b5f20ea226c0dd908490470daca5b8f588fcb15544018a01195e00ec66a800f1996114c4cd47e3811a36cc54d47a98022186c0468db30caa089c4018a01195e0a9c54d87a915662a142aa904305f202940538b35228d1ea6008861b0caa02346d982270936200a3c6c85f1fed0ec682187a70ced01fe04a8c270aaa01fc959869f16ba0ec40f78e0c87630ec454b465bacf62aa2214cf7f01d618346b98d46811b00440588655156619540088429044e186c32d808d1562200c5018a011416316424d8caf136e410c55d847917ea) (ReplayFast.packedGroup 6 0x1ec0468ef080f72acc02e808d039a01ec35480bd20ee1dac070c6d708da58b203dc07b00fe52e402e808d00f6200c5048b83039a038405e92dd090a08cc55c899d0f1e3aac008920703de0da405a85d30bda4e441ff84ae81c3023403f80e080f7017404681cd017a01ec354888b20ee4ebc59181b9100e280c49090db07b25b2203dc05d011a3aac13b81cd00f61e3c542880314062fd42aa8a01195e28245c189ed141a2adc16d8a9b05f22af455c828f129e40ec90381fd17121a5c7bf8b372e36019a13bc1cd00ba01fc046827725ba02f424283590d5236aa1acca85002201740468eab039a02f403f91570bea101454d82f92c5e20ec5294277811a216a0e6c1cd00b908ce03f8038846309a439d41cd80fe02340e687bd041f2e547bc8038839b023403f82772bcd044e1b8872881d704241dc405d957e2acc02e880280f301e4b15405d80f6155410781cd011a02f402e80eb1406150c11895050022309c7038bf5011a58e46ad8453022508c60088c271c0e01fc0468ab71fca1aac35696df0bdd083e02e8ac08227374c93385ef0bda044c2688785041e00a20e6c0eb00ba01fc0469487083a215c43c87b9037f238c01c40eb802201740e68abd056a08c455d8ab3156215540df8ac10d3e2adc5428a9b0c1603ac17c8741046640841ac8e4b08a60a160f086de84632acc542805d00f619641d0807f011a2adc5608abb0d3e182c142836b1646518c18388e300723a942688230850b201c1198a0305e22fd46138829104a460444e41cd802201744018a03184e07343978adc839b004402e87cb0baa0a1455d81cd156d0a16564828515a507364018a03184e4acc2918a9680bb2afc0e6807f011a017408ecabd24062e3ca5c40fda4061f1202ecab3011a01740e6801100fe175407e850d156e01ec2aa8803140628245008c63116227b45c18abb15361a7c3c8903b112e0c0417f8883000e21ec4b6895f199e33fc9af824f179634443048cf881fb1f2c3e280e1a972216a02ecab3002201fc0e6841d0f960234a4394db023a1f14286878f1006282450089ed170632bc81d805d15622aec6d380fd2086038435a84430a2253a452940e19006282433680e1157108c63ff95f70be903863a18bc880bb00444018a0917061f2c03f808d290e1f142958535061a10742ea8ac900ba5c3c0f7935706d2110c1cf80e101c612dc36784b0823b0fc47438c3f022a047432a8231035a0a4e149827488871bfc3ec41cd839a2afa1cdc1e1071e0ce20e6cabb156607341cd807b08861a7c00888071406196ca6793af1a7d0e6e0e6839b28822a4a1cdc1cd0736110e59194cf15790e6e03d8ab7100e28245c18ec30aaa201c5008caf05b628245c1869f2b9e0bf417d9147088616520e6c1cd15750a3e23c839a839b00440e68ab31562200c501828f150a148e4018a0913da1e442aa869f140232bc5c18bd320762d7450182db03fa2e2459b904311e214443a1932122c24ca2147c69f051d0736559862507e20c1c00881cd0d6a2c9c4058a031412280450589ed170632bc4698ab10aaa1f8c2aa83f1060e1f2c5468f052b7e5c3c34f903b17a6476c0f08b3b23aa0ce402f838f246a28fa0e6c7cb0022175455888030a4628245c18a8515721e445ae81fd039918965918807141228044f68b83195e189435a807b0aaa1ea43f1ca850f221a7c81d8b5d17a607f45c487e48fb3216c2988b790be2499caeb8115185d1ea65468a750d3e1ca61788d3e8c4b0044591880714122e0c2ea8ab10fc62a1455c87910bd707f4903452380ba2b2224dc305016a4eb2214c2ff29ad0e6e3128900851f2b6455196ab151901fe00880b100fd03ae5608a8505f24fc203fc07f157d028600580ea80ff200c5008b4f1406309c046852301420a3c3df97dd073601fc5598e81080a01ec05e82c100662a6c56095f10e825e043f695fb091e025405994632afe464a1cdc08d051e1efc0508e1c851f200c04685eb0f765f7454285eb0a46023405e87bb002201fc0508ab31d020b042028ab11536280c61382cb051e2b04af887410fda0be4b178ab714a6182c74f81e10dbe127c121428f9006004479940a1811a126c55e88a3011a148c24d85eb0f7e5f741478e81080a0b2c160807b014257ec21487292bca136404680bd100628045a78a8505f258bc529834b16460d4404a8be10736168a050c08d0f7e3a041638405017a1ea4bee8033006e1ac49fd94050e8204a43ff8f0f05de2adc5918805140628045a78a0913da318c1538a85157229b41a8962f23b249c407c8459110202843ec48a38a462a6a1cdc5bb092e091c1a5839a90770ffc9c8843f279e12ba394c7290bd910a63df885b058e10a22f5cabd1576200c291828f14122e0c50188b1011a00dc05e85eb1b4e11d42f68be10976388cbb99267198a3c822f5ca03116202343c885ed09765dba291c07f083e148c3dd8e811565148e291841f011a527a291c41f011a36cc03f82a7006600dc2f5849b00f6148c1a19487061a1e3c9ba82c9113e4d5c1b48c9107ea0fcc1b59401001e064441d8807140628245c18ab30ffe02e4a958695157a0e7c375821103fe23e48468ab922c229b241dcaf915ee20142f6952b140612ec7298af48a4702342f58b23100e28245c1828f16f2148ca95800f2aaa009c3c094488a47))) (q (q (ReplayFast.packedGroup 6 0x1d7c397c6a712a91ca62fb94dc8e4f5f342bb46d182ea198a367c029185e2d92341c7fd08a119a623f847d0cc7198c0088668809f0044027466d8aae155456b4645801a074c9458ccd00721914240937a8cb72bb457c920115bd150e30e85428cb31d4417c86970da1195689a8ae48c8b003c065863f83a6080c12246258016032a2f5c37d05ee4d622e9cc63258a070c3a58c270d3233a46858fad063e0f9c4aa88a72012185a2a1ca031402282c5fa8caf136e356c90d867508a6483a291c8330a0e1a4a26dc86b106510a6183833b251e02249f5437f8c965fa215ac55d236509e6555934b14f90556425884d02f101662cf85a50cba197c02c800f00721efc77c40e1af5a528a046c0170dfe32fa03dc15502a60d4202ecac300230044058805c80cf2a1455c8a3705f201ea02ecabf01c20174322808d27020384046806700ba191448c8abc82c32ee455c41018ed228443f5406781c20234008827902020584b618066839b078c36c4161a6fe3afa080c05d0c8a3b4c26d803902e60ad2046c05d10ce2af4070810109be2eac02e96590a1a0044335883d0baa02345598a9b1562200c5018a01184e32bc1ac89a70a8e3ba423a8d6302c22402080c05d10ce2af407081cd06fe017432284bf10c2348c0088ac115662a6c55880392992200c3c78a03141228046138b8306b240ec08087f7085104060088ab1100628046578a03184e01742aa870b0cd620f42ea89550d2e2ae4bac961714da4bdc080437f80ba191425f837f018200e2080cc2721fe15540808358897f1efcbee41cd80ba219c0708abd150a004402e864510c25b0c05e806706fe17b4270809515360be40e680390f7e3a042028c6f058258bc5298b5106d62c8ca3182410166507a0e6c05d0c8a07321bfc05d056b16cc63240679582019c5424101934e241c46b893b12aa1a84351887b2316435c8648101295d019e5598a9b1562155417c8803140628045068c2712aa2d3c65790ff06b2083c35086a310f602946b1806724720ad2070c0e1157d0ad637294ed06ad038602e864506fe543c1bf80e100ba191415a8e471da50ad655d8ab3056a03841bf80111d7e2ac42aa8a9b150a0be492b42b586fe038402e864521ea144415a8ed310a600e45d696530a622f842db89d2856b2aec25f837f0a46150c15a8abc8a870dfc07090f500710ad602e8645056a152c3dc87e90fe20a7434785ed0bde0504a19452380ba191428883a100221d145588ab3150a15543c888031406309c45889f51b9a3aec10792d905e204f413f918c8a23107442b437f9576017443384bf0a222af2196ca5306fe28da107c757232d05860b0863e81c3017432280e1065a136c1078abe89b758a4769420f89b60044107451199921d1402e86451162551c79044db80ba1914070933c897f09e4560432d806e2694bee4279aa9a0172070cabf01c20174430886715822af455d87450d3e332402e9605097657ba070c01100ba218443380e104f212fc26d832d14f9136e5609569157912fe02e86452fba0b3421180330f4d09e602e864501c25f7416682c9084621844338033061a2de4830935706d20f5c32a83d906d6025407d8115080609e455f8ac1156600445588555100e467c5018a0d184e4f548e684771576309c4fa882925ee0bd48b240e1957e0044070820f95662ac454285551576200c50180fd93ea0be454d40e195662a14008805d10ce2184558864501fa2de49339633011a2aec59188071406155410789f501c20bc49f1420f85de0c1c59195ce81fb200c5018a01184e3f1c2aa8ac101fa4d244a140fd85de225a070c05d0c8a28541ec889e811b01744308ac080ff1eec871405d802202c402e407b95662aec5ba86992261017655f805d011a01ec9ff8e8100fe03f40708be12952379a08cc7790fd90386046852d0bd901fe046805d00f6046402e808d01fa01fc03d80e11d02215c08ec7b910f1038604686832a56136c07040fd80f62d0c008807f1f090386046960880ff01ec0468ef1011a017403d80e101fa402c03f811d0bda38ecb2b411d811a03f403f8475100628245c18abb1b4e047207ec07b00ba023407e8119a7fe54e474040fd81c201ec02e808d006a03f45bc940281fb14d429686831d01038603d805d01c2137cb2c40e180f602345c797d50bd901ee046807f007201ec0708e4507fd038603f803927c2023403f805d00f6083c05e8e8101fa046435480e120ed0466046805d00fe00e425f805d1d021e3c23a8118837f02dc8374119ab962f9207ec7270bd901ee046807f00ba00e407e8e451d02215c05e87c50fb601ec0608be10b4606fc23f84890bde267436f81192fae0da20dfc05d011a01fc01c807b01822f8423a8e451d021e3c0df407b80ba023403f803900f612fe60a81cd82da17ba03dc011011a017403f80391c8a01ec74080fd15621e3c23a81bf08fe31142f785a3023216ec007958d0cca280c5608c27302106fe7e38be481fb01fc0df407b80ba01fc04680fd1d01017600881cd044e01740468ef100f5110e084819507710d6687f88e524fd01ee02e83590d52004403d81cd011a2acc55880bd158212fc55b4359811a01fc02e835900f652e41ffc85b2392215a1acc011039a09da147c79d0bd509de5598ab10aaa2a1455c823395360be47b9407b80ba) (ReplayFast.packedGroup 6 0x28da4c6cab122d237dc55b8a6d156a2a1451b82f10aae3ef44c1898d112e24a48f283d9106a1d943ba8fc69b97318c5fa98229b67155c55a4dab99de28da6d0c0b11fd536661788d269b2718846dc4d898b8252542c090c52d4d085610a90429907320c95a4d75860a0e1c914803302e608247dd4d7384e25e926b5c7af081a210a695c5fb225a3a5a691c6a1200133f623780d2895f11842574cf78d12393441985070f0d33a615081e699c7209458e4cd18c422b2256bc60115ad333e0bb8e26999b043c2f94cc995a218045774cc5a24616a2656c01115ad3246336883d1ea62ae47178fa51e55323e9f7885a990b0e147f74c659a062ae25e8c8670c9621624fdc5cd002e27ea5c2d20517a24832322c47f0c8922f67018b851179315e5618c4580222ad2621c87f211a10cc2bb408d871e023261ac017200a02e46ba816b271130ce38985e08dc71bf477b839114da0dac4cd8a851e920bbc3fe856f22f630d45618ac118862acc6198a9b11ca1b8c60c4c33a2f62b045368a3705de1ff418a83131866003c55a90c5088a2ac436b86db0e8206e495a8c851b11310e77b83910dfa15bc561917b1582266c7a48a3706d62a1404f8c451fa6310a622ca6d0ffa2a6c81386e3125930d677b86fd0ade2b0c5428f49146e0dac61a8fd31566027c62190271afe558a621cac3186627e455a4c35a77616943268cd698670c4c18a800f218a02c260fc8410576211260ac6ff190d2ffe01c864f27012fae2da917a97c347945424bd39566294c5e5c31915722ac40e492b0976b572c4734bb3b0562b3a5d5d53910aa14dc42b4b9d831a05325c9ca271af65f825b1c5090af91dc687686c7158644acab1445f806e10ba214c3870675020606c808116c64ce43b583f1060e10a43a080d910d221743b8980d07aa313412584051586416c22f884296c70c1c99c91d50d961ffa214d33901b20fc45b18c2f0efe022421491d510221b542c34b63810203625a8c57d0b02142458f49b98d561ffa3b8c3f1106e0e4c1f883070676020c0408c2f26710206434885d10d60c1c1f88ab7158602041c99273067602c4558805f156a17dc31085571fa632b2040c85d158621ac55b83f116c62d4455a933901021dc41c38811150a26e45bcc0890b0126e642e8ac310d62adc3108b451fad1dc618383f106720cec4dc8951011251347434081860e0fc41c895352d9a0cec214808101121dc48588121006605bc13a8e8696a30fc44358ab710ba2b0c5b1933916a20e4421485092fa52d461f8886b156e21745618b6316f22acc31385c52672217456183f10b0215f40448509168a10a47eb8b5096f34ce442e8ac307e216bc93a8e2d0a1202242148b45070e2a14b9f861b1fad2db67a5850496c70c1c0588ab1156a17dc310855716c619d429d8b6d13062fa448e919c96db15cc2ba845300be0cec93e880f102212e25b1c5570bee0c1c4d989b112822fa48ce4b51870e2a125a4c7511d2d269682b85bd134a02e424c85a0968f3a845654b438c262cd63a68824928f0ca41928139051a251a599cf1f0ae522f61ba88bc94d707dc532cc8d0f5a14743784a118ff21fd46c3883f2c5d283e3b586a92181057e5008b4f03ee0dd45048b830dd61fdc1a9834f02be1a8437890f71122027c052914710f6444c8454a078bce13c441249ffa0ce375433b42d58bee155c16a49fb8aa21c1425b49f9a41a18c47f149f3a5a20a8c91e49ef97d6352a4f0c81910361c0c43a49dd8b3e169432b86531be200e466b8e8893b705d45da80c493a731840449152939b3164ac646458b76005c1c780b70166191400749cb95aa182c58e49c3860a42b24d3c06d0ae922964528840934b0e4c1828da91fde05a4869499b87163bda4a5c4c50f4a1c723b4c4690b091a966138bf50aae474c4128573051a04e427d8cf911120084462895f13ba252c03983210ed21a944aa494b80060104978476997ea15cc27d90a10ed221ea499c003007e51e44d185190995249e313861d1532004454549198b82160247cc2b5148123de56c8ae30bf62b5a028c9ad00a2459a478d07d002219b2471c405079e2392336c8e30cda2b12472d0cd1535238e3368e7491832b04456c6011561228e8668f50913f1c0c5f9489d8c961a22445d34b153520ee861938707a11fc60a4816503151f8e412882909e204bca1347db8fc6186c5d980951c5a017c8238c1f0fb51f8e2d789270fc51f961788a848fc73cac513892315821f6e9d78a6d064e0f7c54d408b8116085e2379274811749d43838d8d0b5e2fcc40d838b234e1f6c0458bc7090221745d9886b08ea085c3338171085611ac23087e3288e5d423f1cbb30c362f1c23a87e2842f186c235885d0b5e16043f286571e723d9410b87e395863cac5138d7b0fc62aa46408aa48fc7433455c89cb1579085e74a9447042e3a24217408b8e0e36342d78bf310360e2c23087db0fc651ac246808b004638b49a0925d29963b8401982e9290220e43ff86b11cd5022e3f1934101151f8e2d781750fc51fa61898d2a8117022c71647e5939a16023f1cee10b011f6e38188691f311d4e3a993068fb3078c014417f8bfa05fa3d4c43308f5084e5dc87d326460a0c1098f5a8f4f2b2c57485f715e91de675c8af115fa17dc569475f8c925222352c69b0d4a1d7a3b4cd2105ea)) (q (ReplayFast.packedGroup 6 0x3fc68a781151fe13fd63b58ac09fe317cc2708feba50e32927f2c55518813f8e0088e891ae6574a3afc5b30ebd3f6e310905e8ad71fd4412856b0d753e162c4866b0c3a3e14a9641c5865215dc87781c49f4b1ff41b281b124510ec650083b117d2307a7cccecb116504d609a813d0ced3e2e04a93249f0b00445764f81810e58826c9c5fb1b25366e178869706da366a532c1f711fe24b44e48a25043e46a4b928a652cb93de69ab841d10ca215c42a86510c9e4dd26bfcd7f16e53c061fc8f009ee70d8c07b80f52f0602140c54f6f85e2447a644cc8906493d460458f509edb25644af8907115e21ec010827b0c4615947e24f618afa1604a73846b163d3d5e2e28c8a9eab424457f4c659a7a31946974f5190ea3e62632c61b08ea51aa191c3231509249e5468927151101ae03580b0938b445455d43fb804a39ac1a5429f82960a7c19b83fa80d701acbe9974b17f501aebe98abb1ea221ac55b8067157a0044561806b156634b451389bf08a6539c08a8f5518c901ae55d8067157a02045368f5110d6022c2d792751c5a294c03594e700be021408d818b1eaa3d5c55c8a85039227146ee4f5781720e3440d84a501ed3d562388c2f28913d460589143106e1724a238ff92345015e186841d0a22215429b94db0f8a504c164906107ae0fd402b81209e7f29b41788f3e9e9f0b2c1064f4980ce2af2707c6f51c1d3cfe529918715753cce32588529e5f14ac34441d983b2292a794cbf91e3728dc536837914a53c2640a91b110313c1632e93cc9dff29246778ad29df71de4771c9871b5736ac5584bd397a62bda5fccab1146e29b45fc8ab49bdf2a3452d8af72a222be2648c7bd2d492f4e5e98acc97d72f3c56144918352587a061c00d001639ec2dc847f0716167c2d28175018508de7048c91046d0c8e2488a6c846f022c03380b10dfa2fac73d85b906461aa43b590770dae08dc71a846d27d23b82191c06725c221744728cd11cf60dac2dc97b11576513c04a8323144d34261c88e7a9923022c37e8d8d288a34246488ab09a131bf45f58ab69923022c058808114da324455a8fbd146d324604580b1156a019c64886211bdd33469708c9190ba2b0a5e9ca4315d63ef453c4ac7a5b22b32552c0b11569223e0f7888e95173344563498d94b2155c52a491f911e2b72434ca890aba2a2a2b8d43115a90c8e6bd93bd0b49019e380832310d234243b2926d25fa019c40b881506d6247c2dc922b0ba22a9441e8571131a2f2e5368a5315662a6c1798bca954b019c43492fd102e342440a85d1245616e448f836b24da1d941918bd300223f1c5528a37156e29b45298ab115362ad417981c905a92f4e5408b0916222abc34c8bd297c345b477d807f297126366488699015a2a9a48fc869102a205c1b580671a1220dc1ec92fd24da1d9419194e10b5e2ae455a8ab315761a642ae8a6d14a62a6c0e4979f123e3862033c869234e21a493692fd25322f84033808f064626325cdcab712733b8c558406780ce21a440a85b50b8202c433640679a1221a4936929917c21d9440a881706d624e41918b9b0b6a23940334b9b90d220dc94c8be11272205497e83d90b7217145cd4be190d2205c1b5893925fa49b494c8d09106e0f643b2945f17c13bee9118e7324052f8641e8e4f11e24ebc1918fc70ff623a449488eb1562019c2028a3724062f8430d8a711abe29a2033c0671535324684e8a76931b26345368c9115853be642a817710a52e8601c86630f762e82552ca77154a2f4e1798bd29ba305dc42a40bb8176003a6d9cdb3156125be54e8ac5150e39dc6b445198a320964487896f006218dc6e8497f8dee25fa778cc27128220a42f183d901f60f4a777c0952b3138ae9c1937f1c553ba65388f6d0c4e00445404ee38bee2ad2770cb6d0b3d3afe1fc8c2e83cb1ab40f24eada5a20fe4617923c9d57020c1c2833a80fb01f400747818f020732739c64f1ce53a8642e8e9990ae2154a6d8e958a6e198a740c6f528e91f663ec83389ceb1aa43b18fda997f1bf465f8ef709461b6a367c6fb0d9d39ce32880389ccf1b342c24e53a49214c439c4a23828a550218ac6a91dea32947f983151445322e40d88190e0221d24d2c305071a3fbc9aa8c8b1349392e43597e49c8f44b44124e458b9621d271dc79b29f61f42713ca4515262b7c04f8b8488bf00d422f4e1d860e0f52706c3df1c4935b617c8d6c9c0f106c54d46c58e7214c439e41e79c0e0c1c01b826f1d120f3c20c82cf1be2383419f833b1dea1ffc36281e719d21abc2d780271e9e02c427146c5806e0c1c77a87ff0b4a079c67486af0d8a009c2718f4e9c1b0c1c74480531e164042703c3071c1a0ce419d8951079e0f540b78e070071383618383871c3a2544138833f0ffe1abc00794cb00a60f44706803902ee6062706c0351c1a10ba70ec3cf07aa376c0b78df10072383632e93831022168a703c0530286603409085af0ca65c9c9fe4dfd866616026fcc419238930ee01a960c890b174400b87072ac23a640059389006a1214282496d8d2e115c22c8d7b0aae31ec3cc8c8111ce21040ce8a25128222c44d185e10096145c441890b12da132c3a18c3b1752337413d4213a4e21d541094df785ee0c0453a8081154537beb6c89829bcf3f4c92a4ddb87aa0f3c0b7842e9bb32acc5368a8516de) (ReplayFast.packedGroup 6 0x217442a401f803e084a417c821105d2f2e78d8bca80af004402b405980220162669c99d1f2932e64e3923e99131fdc8a64c858d2e38ea59ec0671d412c8e4ce96b29003200437648a38686228a4a5c1711679208e34f894a8587208c59141ab858606aa596c1171ee929fe1828eaa947b0044a0d4125861a37e2088c3051909003e088800e821b04340074117822e003a03bc077001d014e029800e807700ec007400b80160492090c00b0241031e00580c6801300240924a2380120482093c009024d031600480c481970024065466591822ad203cc305190a02e49aa8425084652c4332820900f2003a467c4810b761682445c8611e5e460a371c64b10f1173e01b80330cc612fa1fec01716590c5e31980a7208504fe047876b0ec61d04872831701522b0455e8ac30f322ad455988c10c6236e2054c7410ec61dac047813f01664394385831701521bf42b788651bc2173c3f0815986462fe2054cab10ef202a40ac88251432261cc04866d0aea2e1c7748cef14763ba4677861d147905665788afd0c3a2b8a054c7792dd61de43368a19130e02a453f98091dfd02a650c8987157a1de433683fd0aea02a453a806f301228fa054c66d068628744db86750a7a28644c38573143a26dc78f86770aea284c48e8993156a2acc72385e3240233548778e130996056405488cf12e50ff650c89933012568218bc76b158202cc37e8d8d0e821dac047813f21ca0c5c5588a6d156a2adc2ab8e971df6286218bc0b30b6a1d8c3718ca4861717ec56042d7946e0ad455940b3a1ca1dac560813f016629b20d4d0890af102ce5588763016606a404787410d522ad430092b51436284c4f68be90e362af416b8dfb14a10b5e3cc83430fa60b5c16cc8d50e3632e48ef884084db017c8e840b381662b0a0d4c76301661dac09f808f229e1d0418581a908a62af41368ac114da2b0c3cc8ab51562294c5428db311824ad420882f103ee0db46dc93a705b2286435186a11bc6261c497887f0af200f4992426d8ec61dac09f80b3229e0c2c55e808f0e8233620d4c763157a1d8c3b5813f0166453c3a0830b04da1aa437d8ff30db606a40d38317080a288c47143178e821dac0478cd884db09b4b90430b88de265c2e28cd3072d09b65618ac12e2e209c50987992af502ce7248f3d1e261bec09f881b072e0c2c3b58a6d15825c5c3a0808f21ca1de4675836b1562346c55b86a9275e32240dc86db08a6356c5598a1d136e222c02f83fd229e1db42318ff9006e1efc271873f0ffe09b41638059062e216c24680b30c36456c0784ff99c7a3fe442d842722ae05a40a64ff98f7a3fde0df80389e7b1bec79e4ff18aae2ac279ec6a90ffe04fc354831322ba4a1a791ce3d0b3d3c4e87285b90ba21bec3b5808f06161de409f87410d522acc794952b1fe6114c5588d5b130e2ad455b8a191d2e2b02724c13f0d521bec8058ff308c657a26b8c05f012a03d2675d71710550c2e4328dbb06162ffe9bf842517fd0c2e4329083027e21942e591ae827f04fc1858aa98b961bec2b7430b994a0c143548aa9061505563df87bd02aa00e2185cca506120c2c007914f19d602243b44ceb83421dac65283090616003c183830505de04fc3b68763003235c467586fb08c6412a713ca3714a60dcc5424d7195622af45598ab714a62a1454d8ac11ae228da6f0c8651b76108420f8bfe9b77219442b88550f7e39ca6c4c5731561346e3bc898714325baa675c5530a5254e4a4c4cd995861e644218a25184e2b0455a8c5fa56a2ac248ccfd3158504fe6f5813f229e1dac3b18919155721d45ea4279a40a2aca09fc76b011e1d8c3a0813f060a23945618ac104f222b455a4aa98722078465f44f594b6188452c413f8ed6023c3b187410d525d9c09f8f232ece04fc40b92a510e904fe1b5838711ca2b0c5608279027e180455a413f9c9204fa13ccfd31971089e7138aec811f00447f884f504f2089c6c4808e844f09e43548dd3044e09e43548de10cca003c2318cea9397272c57f4227809e2aa413c80110ed61d8c27a8ff1229e1d0435482271b122aac0ed928b0db60dac2298807140628045fa8c2717d2546c41296d329392aae35482791bc213d47f880110ec6003c27092dd1e163c4c7888c5e844f089c2379752955300443b587631fe22c7458c9685163a5ffc63a42798ed63fc413c8ac10e825f2213cc0110ed61d8c27a8ff10e821aa413c8b15162e2c4c5548a7b011e4d0c056871114261bf47a88be92a5a57b480595e884f3453c13c8d1b01622afa13ccf3d00221dac3b184f51fe21d04058822715a22c6458d8aab15f6560453e8a470f32182c03783df1b764c3c66c82790c36101454a836b25ba5f1279ed0e5157d13d688584f49b131c443548de10cca003a27ac763157a362455f876b1fe2453c02e888d15821e640948741104e13d454e8803041e28245008daf13da2fa43e887d31e7a210a27ac741104a1e6487f8ff709ea47827fbc79902521d045af8803141228044f68be90fa244642b8c8411bc6210a09fca9d159e2b542b88a8705f204fa388c4e108d21c426c4c76f1fee36240584ff7a29e3fe47fb80b11233022448c4ff98ede1db458f891901613fde8a785ef0c36190480580b123ea246402f8ff100221dac3b18741158629b4af688e50646289c445892f2ca1)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9eae2833a8a4717044358819228220dc291909e8d7f318c5fa87270d7d24ae2ae836f05e24aaa185c30b15691b1e3638b16919f0c347858dfb207e5694ad681250be6456401c93e11bfd222e18680b91fde48a47d282712cca233c5d1852f0e7d21a603e961490cb219474485ef0be614bc01c486582362df23cfc79325291da679c883a8a4f1da419e44b58c3a189c62b435d80ea00041ae4225a3d248ba0f2c46f0df6171425c84b50a4e07920f3c79f0c6a319a048c0b100222b0c2e28091150a324c73c86fb0e02391cb654091816217140088ac306860894513892f1af6024455983c516d6389c52981f711462a6c18387ff0d2a2194380881b1bfa277423a8c5d1576433c0f348659fa6361a112c01115860894b94409180222b0c058892f13260244bcd8ab70c4e4cd451b8f411abe2dac1a18a531c4e07dc4fb409181620f14445892f068600445618a37013e11ac2e284610052160493295c510d2075c54d88652e5a4f0c19c92891c4e07bc14d80910481222e0448bfa90d30c1c1a1801108d64a3443481151fc60f42434c30706864a34014914b2a6a099451b8a531c4e238c04f9284844b30b479588452a42101411284d90ece17cc15795ac90cb0dac1c9972d146d10a618284288ed31da49324859985e02241fc85850daa11a4a7248518d5a3bea3e2c307267230bc3bf80892a1a399c3ff47bb8c3a3ee490046878bf65a2a312c0270efe4dc22d3c85310aa107c71e456f9ce64ae2266c9cd144d127635595c2884f19945fe43d382960f4a212c0cb2e610dfe30388a686ef22c42ed8f2081972aa406541af8f3a1332065c37714da109c43285cb10320dac83e80cb084a39cc3dd837f157231b40d7442790ca172c06584251ce60b244288651084e1a1c18383cf251a52842a68692884f29b41bbc8650b9620641b580cb084a39cc3df8fc706fe1e3c55c8011093a07242b787f90cda2bcc4e4837719ee109a1bbc01106fe0c6443285cb10320dac83e80cb084a39cc3df87bb15722a6c02a83768adf127406584251ce61efc3dd8ab90ade2a6c55e82f30b0f429455d456f893a219406584251ce61efc7e387bb157233dc2b78741106656422b7cf6f1509127683e8a52884f361c43444258196109416785cb10ca2064915907d093a1f142b78587190e109cc0e83968b0f172c445937c8adf109406585cb10ca48ac6f0893f26f912762e58865084a2d4c43285cb10320dac83e922b019610941bf8ab90022127464381ae893b2a6c9be837718da54e2212c86510ad0dde55997eb10b1032e0658ab910ca42242e58c6d0ade20641c8922b06ee0dac0d7437790ca42242d341af80222a6c0d78405157a36ec5298ab5150a2acc55d855d2c4506be5298ab5150a2acc0fb855d0d2e35b2065c8650b9615bc8448701035e015443285cb103241f421281af04263be41cb88530c9610141b5856f210a2ae441b923d07b21d045a28129030e052c349849d0956161c0788ab1012a1894065803b06ee38945364377949a293c1a8892b01f106be83e85cb0ade1c04432881906d6421455c801110a6192c55e8a6d035e296452b83770d2e157484541af90ca422454d81af1c1a2b0242cd5911f8e2fc2212d08510ca422454d8ab90b9600446438ed31f8e15bc40c836b0716109421188590c962acc380959117e329b4845855d17e22962845c8971376600a212ce732022109449f8038a10b21948449085275d422642a8853083e39ca842c8651ef3214c8718e729da752cc77c90e300712fc65788aed17e22baa67bc865083a3de428888551da60e343288e730c9e0b248424523a88e161c07385228f8b020443285cb18da2eac26d80671ce6214c67b87730f894216186940f2825420e1f0882ca0fb172c383856ea0f3318c83ad6970d75207e43785c1103d18ce2ae8633013a164a7fbce3d297e3fda31fc0170c7e15442e68eeb097211147a2902901e912be23f84aea0df1924a5f464d8c9a4a7215cc6ef05721ba2714c38522912d864318b611e0a38a2829c0912f35412e17881c91b362992823c1c701e941161a48954808f18742fd8a031402282c6138caf136e20a414689410aba164c09a867712aa178c0a9804719f20eaca6250378e9e34f48078ec51a5d3b3e3038ecea067219c7208e7310a5409e1ec919a9ddb1fac77687c88d4b1804352472f85f61cba80fc63b25f540767928ac0a02339cc42c5001a00205b45115001ad3205b40904ffb991a1eb48e04c29900630a497b4ff98b6e2caa7f9c37105e246a27cac69718c6309c4aa8c491eeb0c7c4134f3d82e60312797c5c926253c4e5b987f71b0d321e5ff8dba97831bd45e041e588de60842a98c870dbe009c0f24eff938658ac9458efb8d5657124f0c8632531227e1c589e08fb716bc0338c77113e0c8c3ed496d8c4217dc2ab922f144e261c4b6857284471874300822316913ba62e4881a8dcb1fdc37283529d5726746524ea18d2e3dba677c1c319de348271fc7051c7d39269aa8c11040a448a723d72700d538ee30a8df980da3392604c8071406309c30997651811378e8d295429b1b18b48f7867682fb18b40be46a597ea1a948e84c35871216ec61a4d1b85ee01a41944cef8fea1fe480e4ceb90c22ffc9bf8e7310ad3366353871e821b02ec086961499ab3c842eb88248427) (ReplayFast.packedGroup 6 0x278c4338c2726861d040b3805d157e2f4441484fd00222ad44aa86a715762e1c41086650c9e39cc9bf924913311a9e353874f16d92f463d989f51575059e61383df1052278c4338011127620841798665156a15742ee8ab3076a192c2d58c17080a22743468bd10a96059c6054c378d2e2b6a5fec55d15652fc6354964a96db24ec801871516d92b9e2ee9009032a58724f1c011184e0f7c41089e315ce0c2c4144999a9ea26625c3c73b0496368c1d94b6d81fe0ee24f1cc2707be2f7c55b40e1851652940d1405d81c2309c1ef88211586017441480cb06162ada20bcb7303ee5bc2070c41716da03842e08921184e0f7c18c8abd26863aec3a8874115762ae486286a913c61c6c37e899b0db20c8c0ea8c8693c70c645df81b90db21bf4b40441796da038420b825b1571105e0708b6d10de170449083df05e6105c52989e306f20db47da8a84882f21bc2e08319082e4a64191908684b717045e040e1956e038449d8c2707be20841798ed1268620a43a084fd04b61ad45c381b9051638dc73a88ab11ea02b410881cf0616065484794e6970f096c1ef8b6d124238641b5899684b72ae461383df17be2ad461393431e4a0f7c5b6892105e6096c875832a84b7309c9a1874107be20a41578f310e1613f47688bdf12760bcc0e186b91156222448788dd231603ec2f7861b170e2a1481f803b021200ac207825b2ce92e1e2058f932cea01345c34b9386de373a070cc2701c25b6c55e4b87874e2df6015810881c3309c41093430e820f7c4148b6d07422adc55e8ab906163aec0708aba96db02c455a8ab1184e0f7c8e94b6980be0cac0dc8cfb0dbe1aa4ba541a38d72068a579c43720f52bc63038c2a95d70c149aa91e71fdd2aa623093130b0529ceafc8f650be50c8619093188a7b14f430f867482ff05fc04c939e94b342f4b0a4a4f984e4bda50fc6d721021e224e2c69d131b0bfc44b47958a7a1e546b7477182963334270961489eb00343588bf089231d3481b40e18d5233ec07084f509221ffa27ac5af0d5233ec71a80e11536136400884f5131a2b0c38d8a6d03c6076c3b8498d83aa077c3b8c0291ffe17ba27ac6a919f638d426f80111e22490c96d4427ab5a17ccb99886485b35fe40e2c42709ea07144c684270ee22ec41cb8ac320b602c45368ac106862af455d8ab5156218043a28dcd1432284c6bd8be914a653a416c498d8ee2109c00c81c50df62b0c4c680b1143e271453d8a6f14e229cc9f18a79243e32dc95a4a1f95e22c545718b0f243e289c4c389932ade5ba4760877908a611d48fe49c595662af43328ab5156228dc55d8cf116d2487a4c6c0b1084e089e37d813f827e1aa411344278162263437d81c5138a109c50f8ac116fa2bb2213cac1084e2b3a50fcac10c022ff455e49e795d61804566498d8df607144c689c5a8ea3914649498d8d5202cc37d86d90dae078c0ed89c508da00a4231845f131a4a340078c4c931b1dc47138ac3131a2a6a4e2c0b124921f1a4c6c8e514a62a147e98fdc8ee3071437d8af30d521dc405980b10db21b5c2368463301e2fc471a8939a48600dc9244771838a2bcc27ac6a90df602cc058822797261b620e2c6fb1586089c05886cf0ee230840e2893926de29b44e284f5149e26345a98a5e938b2af45588aa9157524e637d86cf1842416c2dc8bb10f02006455b83971272261c6bd8bd3157a0c3434f86e908ea2db42d094a9096e14141ad853b0a8a511c1e789750db21d044f393be9273289c420862115d6289c7478ab4838b2b0c37d82270162308482d86cf0d6a19b47a98a1f1e36271449c8ae714b62b2451f8ad914ea2e1c92a89f90bfe180c5138099130e248c4c981c518d630da50fc0b10d9e1bec1138c21143e36245588abd0bee29645758aa914e536266c48abc943f1b3c37d8227016230845618abd20b6287c6c4cab115ee296c5548a7498431aa483b876b172725d436b8e530e79287e9b785d101621b3c7a986fb1586417c5138a2b130e264c6bd89b7156240944c5cd5b08a619d44c5890090fb28ac4db8a271326261c6ad925f21de428443e8f76938b3d4c3368019138a2b9c5648a3f15b229d492a8b6919e127164208b691082289c5158993136e2acc33a85910a7611d425984531b111e0637d8c208ee3089c54d90410d9f1bec435921c844f1bec0408227143e01aa113cac301021bec6f782270ffa1ab482a877119260e1c91485b9012a19b47a98aa1144e264cb0d42278df61e0436783f9044e347c0408ac31bde416c5c99562844f1bec0d081db29aa089c1828c93070e35d491485b924dd089e82a86fb010237bc0d08019138a089c56149c58b7211fc770422791ca089c7a99641138937be35490770ed6378671a86d7249211b4231803724862fc26ddc30d0b0612e479c8549107604949ca4d6d969247c450c442980be10a267bcd9b1391321e0e38580984b05bc5114bf18e721cf429884e2884b2f6c2124ba3a28602c25b8d665079d2bce5b8856915e62a925bec0b1084d2dc655885d1219d2d4e1788bce95e72b04300936f157a17449fb8bfc955301ac55a936f00d62aa456186210422417c5b88a2695530844573855726de37ba4fbc3911ded03a637d846f184a03a48e3409d813a026459c49dd92024d6c4c8492b95b22a345738a75125628fa49fc38d1dd1)) (q (ReplayFast.packedGroup 6 0x1a9e59f8927108119ce3a88af48c33184c7be4015a17e0052308c58508e211a48a294e48adf219c8198e410f7215ba2b6c8510b09129e37f81e106721ff49e44443852e2d421efc043180d0ed61c186ff1dfd0e0637f89c286ff0d744ce43798b92401c6d4816b1cd10d76230857c86ab21740e2432ba0ee1dac36b8e350a020d2a145c4610b05073635481cc834743dc0f88c7d0a3e11ea084cc5b005101d618d880680c318642c0404d89c24a1a021c1671586309c030821100864bdc02640618fbe309c1ef882912420c64b508f59015a01840d140438fbe309c1ef805d10524d0c3a080431276248417983a10422013430881311d66181c1da961d06d60df4a7a8ab5080a065451b8ab1156e013c2e1867315660cac1aa8ab8809b309c9a183df105213f4021828b12760bcc44480e111ba2554084840f00ea013400084428213309c1ef8829008624ecb3a956d032a1774026c043184e4d0c14583df105213f4455890f114e23cc44488dd12760bcc0e78d0b23160134084802b02b62e1a1aacb690b010cae145893b184e342c35c918b12aa243c2b0855f110d0a06108904083473acc1798043184e0f7c414934309fa03844aa828b0cd62484193856d00ea185a030c043184e4d0c14583df105213f4016893b12420bcc38c880106f655b41938eb324c6068c2b6806080eb010c613934305160f7c41484fd13320dfa030c5dd0c2d010e1798043005a309c1ef8829268613f4490832b00c21ad409d80750d4d068e613934300ba24ec17989550dda1c54b3a407592420bcc1ef832b184e20a409d93431c32059c02e893b0502413c1dc815b007e068c30084a70212236c49b83551636102c03a435592420bcc1ef832b184e20a409d893b26860a041dc803f209e056c0d1860102122364253874f00861d0470c816706320dc47ac9501146e15a4410835d158619941aa902319622aca1aec60b0ad210144108aff0ef22bdc1579023133a506465897028347248417983df065624ec613934305020ee407d804300c21d040d1805f1c320c643ef837106fa25547ac8695150a2ac437c86d90dae0754234899d2c2a40a451b40758dda0e02021c06112420bcc1ef832b184e20a409d93431c32017449d83a10ada010c1ae874f0502413c1dc815b0bba042446d88c300ea0df41b78b0d15a22bbc54a86a90e2243521aec0430ada04ec27e8889118a0d72075d5c32c29018649082f307be0cac61388290276386402e80610ada010c075835d80ea0df455f40eb984e0f7c414934309fa059c49d82f3117e231446b88891e620a048278b090772103c2ee810880c3248417983df0656309c414813b268613f470c805d12aa03ac1be8061160a1a6cbc340eb85e6255461393431e4a1c2c49083df065620a409d84fd005a059c49d835d1612498c140904f077200fc35186a1110a221c46e88c5121e03ac8e9807486bb309c1ef882902764d0c27e893b05e63cc4690888911562374462890f06ba462c3008b7c83472af4016c05d1276248461383df10420bcc18c83a10f964d0c4148ebb21fa1d0427e875115ce15a45df8607005a3864195888911562314487835d06fa0de4a608b0516da298a016cbbf1276309c1ef81670f963aec87e8829268613f430388ab121e278c2ee88f505e625540d1802d15852efe5738569184e0f7c0b38829268613f487e892106322f445df821106f64104759866b0c2d2efe5e88bbf184e4d0c3a883df105243f475d893b182d2f461d083191042309c02e87cb26861d043a883df10522b9c2b484fd21fa3aec49d892105e62bbca608b05055e1aa402786d903723864195813b111222ac462890f06ba0dbc86a8a9495cf309c02e8c0b02ce1f2c5688359120e235c97b8b1b15ce0f7c414934312762484179802d17a20cac2b6806916fa255407583b498172b9c61381670f964d0c3a890fd07be3aec414893b177e302c56a802d182f2f44098961d13c606548e1890a97a3309c9a1875107be20a427e90fd1d7624ec17988891156038446e88f5121e25540e789e3009a2f42605cbbf184e4d0c3a883df105213f487e8ebb1276248417992f706b222ac46b890711ea278c5be832706f6073c0008bd1832a5c725becc2725ee0f7c414934312760bcc2b6806912aa04240ad8b7c977f309c1ef8829268613f487e8ebb127624841798e1906560df409d88891156229c462890f06ba15b403491f912a903ae206840f1dba03aa5bed6752ada2df476e4ae7984e0f7c02e81670f9620a49a184fd21fa3aec49d892105e617548e9860719922b5444488ab114e2314487802d13323864195837d06b9266661383df1052181c9a184fd12760bcc573899882cf309c1ef8821002220a40b38664970f0e9cb3a419995da474c567416782ce2af461383df02ce20a449080110fbe2e1c759934309fa2efc14588ab121e24ec75d819913c70f7c17983b52c3a0acc1d34199984e059c9a189210022278c3ef8b87177e0a2c1ef88291d660bcc27e85690cd6185c2ee895503321a8407f4b8787be20a49a1874110420c647ac8abd0cca3aec3a88abb15722db63548c14933303844aa47df80ba2afa353c9f524c5059e0b38c2707be20a49a184fd0e82278c433801112760bcc55a89550d2a2f443538abb0e72092c4cc87df0765266617983df1276) (ReplayFast.packedGroup 6 0x29b4529886b10320dac0e48a8503ee0bc463d900d139109ee56085cb22f61c1c5298ac100ce2af4212908504f62aea212c5cb210a4c0c8bd870724f6109213dc5cb260645ec37d80cb0e322ad4561866b14da421c17a82f705e6136c3a08ab90f2637744dd8c6313a227a43cf8ba9098a131c260887f110625e4485854104f61f52843c0cb15861e4c2e5917b0df61c6455a8ab917771d0c6ee90a5137615742b185651776274463f90f710460faa842c0cb10d6172c40c836b22f61c1c03383970102393454d88e521032aec55e8a8514a60be472248a59322264c5fa8a271ab615d422b88a496db289c5b68a2aa0fb28944a08a27130e180c2ba812d0bc52f461018bd0a0f7233c7744e8d8a2a3a3267bc69719ee361a82cc17718dd2da61788b6916e54156b159228a09f2e0c8345049939227a463f894f190a0faa823c1a5041140de20e8f46a0632c645868b130d3e1e445d250079a2a216a7f1c6ab2c653f7635584470dad0c2618492e89b37366c57c4cd58e8a275450c8cd49f7305148004fb58d5202a436c4f99a4de532a7c4c85710a610843dc8d6e90cb3b0c8a340a39006282c4db8a09249a2f2478f845b01462562026c8cd022a44e4026886495db052c1518aec9f0b2c245889261162d0a1e23782871bbd300e1bd8c029efb0e248148364971b20145c686c0995b2b8c56d8adf0caa2d246564f6fa9562012601c1c9180505960b2816d01ed3db63c88f2125b240c43e98f6d20913d2e00b83891e9600a49b984610532080c81490468533091414c82469e9711ac2a284b882d73d2c368866302d603da31fc7050c7d394e2028e529e7b09a49204e2583920bc41b683251c4a24843ae8a649dd317141868f0b164640fc24094652b86199c019841b1dd12db64c3899316d93c469fa88429bff1ab46ff4eff90de43940e24efb92ea4eda77bc23700ce03a40e243cd883a41641e681751dd305c49c246838d064a1a68ac0370066198a5bec7f9177632bc5be437386e62dca4e9c9d31a293a064318e808be3186c2f88f529dbb17044378c6c9c8f426c7234999861e2662759c99d2b8648a273ad5c51aea49ba737ce31109a213c29c4e67aa9e132a729c78f0f32084c5614e47a88610b2722d1b52b4d1b3e8b7866681d3022c03386cf03ca03a400c4e3781962cf442e80671ade4df477c4e298c6622ba706c65d297d37fe35590291f49373e1828e289b6f10746db8c789b5357345a24da3815e58526cdcf8515bd23e657488f9151d3626b2f979c9adf198c01c962910ad03a607481e48ef71decb124527810e0e3c0f085268eef11c43bb40f1a17a03c2685c6f907063bfa67dc5ab1139335e0f086ff21b132de3548e350db92e8e4579124941f0a7c36e493d88de1aa460a8a0e89df02140a6434782ea335a051c8af014621ea155cdd31f820da41c182088433086434f8799252621045138a251af622c437485171e4108666398d53127a0aac96b8163116623ec59b87991e424b642778a19143635ec62c89ed1a3a20143e98347033608640ff44ef904e209409e827f09de2d7a155c69f0f320aac5149115055a0acc5d195d085571e644f68b830fa60aac68e4c178f32282450089ed17d20ab43e94a738d561ab47a2477d861a33ec01c47778eee1b7a369d28d1d11185e09e8616889f00cc08d8cb7001a342c3698307189e05dc2fa844f0ffd1b4e6858cb7001a046c3698a730af91b4e97a86d30b921df46858cb7006a388c2c28c1700464c4a369c6d31a1732dc270877c8da732dc006811b00661b4c1868cfb8836313a369c011023643843698abe99e330146168ac2999b038c06d85828ee3046c01990c307a2313c3b88402996f046c2f78cb7250e05dc0ba8c6b98d61df265bd28725ea05dc08d83d7181a2cb2582cb191a162c12644c2f12b8131ae08d83d121861364aa087710051305e006803304ea1df42c2916f09aa511c9c34c0baa563fac5964bff88d23faca734bd184e25f025dfc74f0e9a33e2577cafb15c254c430e801115dd2e8eb0589e8970f17a42f290090bfa229a1bac7f714022d3c1ba815f19123e625bed33b0b292db64db898a96c72ad46af8993156e2d8c3f14b1b8aba027c58d920096d3366c4964b6385e215745e7809f056a2d8c4fc89910d2e1e6461389410fbd249e4da892696c71574954895511ce104c4c889b3144a0ad4493448595863d4c5508a27132619b45598593012a239c24281c52b9512161ca848496a30cdc1998248903f208434b881e9637264c3f1c99f1432289c2f185e11e2e1f8a40fcb0300ce2c1a381c7030722207a57fc69725512bb65b1802895cf2dcc529409193c602424ffd1331f11278e55b84b5156526661b28f3d06c1256e3d9937f17fe404249bc85507ae05c474a43bba4ca24da024d47b0051011649d82f9167e3c5c2058fd522ee46a42908f9700620124022890f12aa39bc1dd827f216924de7a2833a924f307c70289fe91e72bb43008ace91b70ecc1dd812f21ad221e9b291d0851749942e3808705152216355876d09ae38d2400c85510a6545471e407f80fe38f2324c64918211f7e2fd8e97105217842f1828d09e204bc9314719816217044358ba2850f1ab435582868e2b10d44ad895708ba1d1c26547119ffe5852376c42107a23a2c78581168d7300cc01a8b711bb5))) (q (q (ReplayFast.packedGroup 6 0x4455a8ab70c160f6447188d92e2e2ae463c80fb1346247455e8a13169123661ec8011156a236468f48e387b207644f18011156a155c55b860b0852260c48e85e301f631e4471971688530f640ec8011156a155c55b860b08523ef49b78a36885315d42148a6c8a37076407a89e300222ad42ab8ab70c16474c50c8a13143a261c4c9891d136e178c28d898b112e012c4c488e312ed262635a89e303b2004455a8ab71f7a0bd44c491ff21de3c7c7d9498b8a361ad40ec80f500222ad48e98a1d136e2adc4f1860b1432264c4c388e312ee3ef44bc8989a6de28ea4bcc9011f5e35624bbca710df6262a471c3871301146e0ec8011156a2adc220851b14da0e1c2ab860b23a628644c3857500be2364ae3451b83b2004455a80f513c6155c55b860b0882474c5098a1d136e28644c9898706322af44bb8dc1112e2a6c177841d0a36238a4bbcc37121724046ac86971f5d238e1b180950aae182c8e98dad1432284c50e89bf130e264c6bd891d136e15cc8509805240217842f1853d1e3e10d461b8adb02a249c49cf451b87161f7a220c1d9079a07644318c6d002215a441089e11f3e3ca207ac1d9002203d42dc851b13c2218c1e68c6d0881146e0ec85b901ea146c0088ab5156e15a473c87df070e4d4446cc1b9114b2af46b68ab88fbf07640088ab5156e2af455c8a6d14a607246b644419e36110207ac38d183a16f405c8e571cb203d228dd36f0a3607640088ab5156e2ec41c3838b157a28dc53682271f7a2aec4c38a19256518a62b980a90c511f0e5e28eb28e1b12746fd451b83b200444318e810dea205c826836b079a11062b4882117f10f3643183cc83b315a45528ab71586182c2ab862103b20e843868be9123a21144208c1f1d8e17842f1851b020a0ebc59b889708821a8c43f470d81662adc3058983142620a474f83d9060a1c320eccab7158618842ab80b30686182c54d832f061a260c509882907b20764536870d870e2e020eccab70c1615a44c1855703b202cc6d5838d1d210cbe5f4891d108a0cbc42046558c422fa448e8845183e4c7c2f1815b19510cbe60f85e10bc6056c28d8ca883b302cc55b85690c161c344f181d901622ad433687c30caa1f7c512832f184e250418687e59052409c2f147df8e1a278cb9446559586208440e865515422b0c3058abd138e21f23e1cac30e1a07644f18ab71042182c202949d157a271c3e1881d10fa19523e1c8210ad202cc0e288750fc10cbe5128c270ad21c34058866d03b22adc3058a9b2bb6410435486fd25c50766410856905b215a438680b10cda2b0c05983870632278c55b81d90dfa0cbc4e141d98e1a278c55b860b10421954ac581d921f62adc41086550ad202c43368ab513c602cc561860b293a34a42028903012a424c45297fc8e1b25e470480b28cf310d43e14373807e04b408340b3956e2b0c2b480b1156a18841b980b30cf23c9c5598cb9157119e60598ab7121625e43e58ac30ad202c455a86210aae182c54d870d1432284c50e8be9123a26dc4208845183e2ae42f085e30a36056c34b8b3711ce23640258107003a04ac74686788e1b02cc48589790ad202c455a855723a61c343e58ac31572274453683931d211c362b480b1156a2adc56191d307b202cc305966906e618844bb899514da2114a908307080a238c1e88269301a490209fc06f0d4902ce1b98ab7121625e438087cb158615a40588ab50c42182c09f870d14da1f7c4ca8f2b1082211461683070f1e101492c80b30d5207344828f4304de0b9a3efc5690e022b0c0588ab50c421f7c5b68ab28fbf3cac6f58c2c827f25e43808ac30ad202c455a86210c1617440d08ab316da04fa1b9cab7121625e438087cb158615a40588ab50c421f9435a837320ae1f7c09fc13f18591f7e3108557144a309c4a08a8514da2d4c3ef4373950a1f945d8890b072e2adc4bc87cb0e1a2b0c2b480b1156a18844c48a9b1e56239417c8a27146e294c49783729313188430583a1060e26245128c27104a474c51389870aae41f42b984fb284d26266528c2c8fcb2ae455b890b0fca2b0c2b480b1156a18842ab860b0d2e262418c8a85146e294c3f18df5130e18642ba867d00da229a4c4c697156e15a40588ab5131229b23f2c9790e021f2c561856901622ad482b8ab90d2e155c53689d123a628643f288e693a31a5c1f28a8514a60bc41b681c912aa29924bcc56910420b62485c90b12f2562c4bb490b8ad202c455a855712f2242c4e88a27150a2ae434b8d9093a32adc561856901622ad4310897912162a8455c869718ee26262ab860b146e366454249798ad202c45368ab715862ad4310958b0e0e182c5f985b9146e2a1458d8ab29217602448587cb0e1a2adc56185690c1628dc5428a6d0162342433689e316c62aca386c6b5156e2b0c2b4860b07de2ad42ab8621146e36ac542806f1306261c1788c8317d2247450c8d2710821c343ef4977863221ae55b860b10d5242ec048821156e182c43a87811b6221ae4f18dd8865f182c34a86a9065e417cbf193e2844f004411347d58d2e1d444c18989130e225c5bb8a1918920c7c4164719a9ae25da1e6c3cd0a21136e3108c711e2d051e0a3818e884b274444b871d0e3e0bfc26384c1049e2d5a13dcac110d6019c2e5917b0df61c1c13d8cbb1c962af455c80cb1586) (ReplayFast.packedGroup 6 0x51c0a986fb01521aa46f08fb484472adc0ec8011156a01a407089e30aae182c1c985d11bca5db45598a19143a261c4c989b7044d051e0a38177951e088c519414785f24eac5208a5d06be23e2063c0e100d207641d089e3063203d40088ab50aae2adc3058569018e051c0d081770ae6475c4c88993184e26d470287332be9051e070905d01ea278c03481d900222ad42ab8ab70c1659a450c8a1d130e264c6bd89b7028e17441c993f7204a089e90085750cee025402f817b01e5051e30596690d0a2862063c0c701c201a40ec830701ea278c0088ab50aae2adc30585691e1e089c16a814705fa15d42b9805f08a60cec920833f24fa009c13482a10e764e449f497f7087d0bf607080f503b2004455a8ab71306261c6578a1908822d2455e42279bd601a2063c069060e089c65281d9044e1efc3de8039084215a40348f0f060e03d44f18ab705aa051c44a83cf018e3cf20a3c5690c160f6417e8828818f051cc068179018e532a16ac0691e1e0c1c07085d1157a0e4c9fb89ad00be01a40ec83a113c60c640088ab50aae2adc30585690aea261c50c8e0522a2474c1079426844f0384410806903b20c1c07a89e300222ad42ab8ab70c16536c11385d103420e4c3c196691f8e3c9440d90d314324e9c69592a7130e12ec25284ab0a164a347c3422781c201a40ec830700222ad42ab8ab70c1605dc2ba805f044e0e4419e81b903c22292113c1d900222ad42ab8ab70c1601a40bb857500be15cc22980e11042278c00c8227109a2e5c16a83732a5639747788991136610a633a8ab30a76354448043738ad2278c07a8ab70c1659a417ed63b14310b562b480f513c601a40ec8011156a155c55b860b0df6203c7e38d670851089ea6d83071d3235bc5d6852b0a6212cc25886fb10261e0c857833a82ef15a44f180f508e5038603481d910c634c4c1287011c72006411383071f123904070889502ee4a341f68855126e153c3f987b304ea14240068f2d0965089e0ec88631c72278cc1280f500222ad42ab8a9b02a632d43d98863175637445d0415395662a1451b8abb0d3e35a2070c8631c823e243808ba11d2a1524a53406994da054c03480f503b200442b4882101c2383c5b085bd02b106063df8f2281c3054c03480f503b2004455a8557156e182c5d8836b03020e5c1088a8505e2089c50c8ed1104a28dc69382d5157a1d5c070422783b2004455a8557156e182c2b48ee283032af4c0482271e7e2a120a9cab703b2004455a80f500d2054c0c08ab90aae182c2b4869705fa1c1c2dc837305e20bdc5498d6d0faa33840dc91fb16aa0e5400b8129179a4cac8b1437383b2004455a8557156e182cbab93a685fb03d40ec8011156a155c55b860b157a1a5c3a88d6d19124e9a0c0c15300d203d40ec8011156a155c55b860b05fa06045b08e2e85fb218c0088ab50d2a3f1c65a87b30c3638f42d3880110aa0b1cb8b87410e7e20b425d912c830307640088ab50aae2adc3058d27304a28da0a9c0690b1203d40ec8011156a2adc5348fcf14ee05447278a7a82a3155c3058b490ea235b450c8a1b184e4e9c67081971af627b45e482fd08ae1164003887f190a41244b98b370f22188c2658d2a80d303d40ec8011156a155c55b860b1042278c0a880cd030213b43e5851b00d229a47e78a7716921d449d58a191436284c69589930cfa2f245be851705b622ca034c5570c1601a450c8a13143a261c4c9891d136e15d48ff90a12402178c33b90ef1216054c4738dc11f4e0dca034cb4900d1146e5448a71195a30dc85944ed82a22af4c1281d8820f0db40834181956629b40a889e303b20604c128abc83031ad406681d900222ad455b80698aae182c0348bf5184e2504527857321fa083c33c85e080d3155c3058991136601a42ba89871432381487e897c80d3182c4d98677132248040a9890108ee01c4034897d03020f944708f9b04a111ce4c18caf2b41110647c8ada88532644ad0415181ea21aa083c2f11c3e1a5c8cc81c912aa237c3fd8897204211e447f899113922ddc494898308b20b6c68d9805246d03d61a181d900222ad42ab8ab70c1603d44f1851b0fbe218c08384291432286c5098a1d130e264c48e89b70aea178c33b8ab3157a14f401f81511c26410c70d8a410ea22f22214c1070fbe07644318ab70c165db2083c4410fbe204428d80f503b2004455a8569020e0c149b1842923a60f6419d87b5245235d47cc44298d6a1f7c0ec886301ea278c0088ab50aae2adc3058a191426261c48e85750ae617842f18abd085200fc27684351f3a0942083c6b508821f7c408880d03b203d428d89e300222ad42ab8ab70c1611cc50c8107130e18a2239d1d31d3e0f64186841d08e631e23efc1d901ea146c2b480111042205c1b5838707161f7c1138bf9083a0f3474c41078aae182c2b48a191426261c4c9891d0aea15cc5e985e10bc600fc276843508ba1a7c0968fb312b2239c46b82f505fe28c45389219020d1f7e1c5838706d6076428d8569002220843ef83cd17f1205e0ec851b0ad22adc3059297102e1bec38087df26a223640dc9727105d146e2e8844084a3155c30591d31b5a28645098a1d130e24744db85750ae617842f1853d1e3e00fc21a815108ba3ecc4ac88d712d222bc1b984cb0f2e09445d244418a36076407a844113c6)) (q (ReplayFast.packedGroup 6 0x4a1c213444198b2077c493442592aa0c04212443f9406250461385fb1d2e30cc023441f8d2e31f415c929e85b3181416c42af975638da026c04d10620aba20bcf211046131c7b64373936a28645138e050cea20944148efd29f10a1e2e3828686bf11c499a433d8842107c01c87b90eca2e3c297873b077e20d218ad4c725de0da217ecf051c850b664cf8a19140d0b5656b8ac484e729cca69425b83c233d4b8242518f7e38f2113c2f11b85088e0418a73175d082e26085ff0bc1077e50589b714022fa46c640c383be4362030c0c3250e1c1c40a8875113e439477a824d3002117c2158039285e0b8c13782510e0e507489e82430fda124c24f967f0b0501760bb831900d2208455b8ab103b21714a2f87011586017455982230416562c06187db044e0c2c0308fc90b0243a477a967f2d4e09cc2438edb2909082e0348ab10b8a076402e8ab302ee088c542945f0415089e18c8069156217141119019150a0bc4410945f1eae0dac5618ab7072e030c3ed9287044e3bd4126840508be10ac60c8039184e09bc41483d904a3593474486cf2d32168a126c7690b01089e0348ab106322aecb348ac314262fa469e8e8f0c3643a455a422380d22ac4a2f8ac310423d5c2e28ab70632227c1c69041153641ec55d80610446309c10642238b8a433cb344061861601847e4417d8c1e2cd202ec069156220840bb81d928be3d5c1b58ac30b8a1f2c55b84b500ba088c44f838d14a628dc8678ab90d2e07240be8a27144a28ac4df89231af6309c4db84bd24225c94bae92bf1a8905f61a18a9b096a323460f88451a7a32a455d88cf156a0c2c2ae817d0caa26c2111c17700d22ac42e281d928be2b0c55b88211eae0dac542820b150a0bc425a958b146e027c70f8223144e24bc4c991a1264a27fc6af422380d22ac4ac58a37150a12d46468c1f10823b2445790e51572088c6138ed1257e5e1a111c09f125a264499286e71e810176561882106320e84820805d113e2894795420d93922894632420b82ee2b0c0568a9b14a607643e5806915620c641068223157238941f2820a84471bd418a420d94a607dc1b68ac302ee2aec7eb8e030c36278c4e785a3126a3e2a105c36d209507660bb8ab710422af40ec8ac300222ad4185820d04162ae44528b490d2e33840e48a1908a6294c4c98ab5156e01a45588e792b162a1451b82b524ea2aca106c0690b8a2ac2105c06921ca2ac20ecc82100d22ac40bb883d15565b2a0bbc82101962b0c0a3817717b65b2c2e0899b01963bfc5ea4185970635ec5148cd520bd05de0658ac3028e1704542818514a60db40bb87cb04b62ae471283e5209505de542818505e2032c56181470b822084b65871b1536054c55a8177038343147f541a984e23a2c6de84f4830b051c2e080cb1586208491290e52d9505de55d8fd3157a06143188177156506163a2905f179e36e41bb8a2482ef1a7c30d86370c6a33542cf8d7b11ce11d437985630aca2cea0a9c5c12f362ffc862952b2b59051e0348ab0807b00f41a840f784de5de207ac185016a03da063c86f1e1101a62b48aa5104201a42e580cb01ea2f042b480c7038a39e455e8ac32b1618040a380c302a63a7c6e68feb1575054e03480cb104215a407a86fb0b962f040e280c70c02562c536855713020dac50c8a13130e248c0a982f1112e28dcbf7869500de06a20a9c0690196172c07a8bc10ad2071473c8a84828f29b451b86011566263c54240f580d2032c561882101c32f6cb6540c798a60b62054c20b041a3d3c1668f4680d301a40708abc80d3031c30d8ab701521624070806901ea07640088ab50b72314c7418a8514a6051c0fb8ab903421bec00c8ee1194a11d482e8abb0de235ec66a40c782a6033405485b900d2314c00c8ab703b2031c2c480e101ea004455a860b150a051c55c8fe30df62ec47708481172a05dc1ec928d0662094423686950db505de18383d101f6268c4cf8feb1d45054e51b806903b202a42c480f500222ad455b8a85028e068455c4151984a0f520a3c69702a1031e54d8ab701c201a418c81d900222ad42ab860b0ad2051c06680c70cea14f429f817722a234ac50c8a1b142626fc4c389d7123a15d42b985e31f8a10d4082810300e6054c45f88c50d3621ec44481c10d7905de03483930ea2379455c414795362adc07081d900222ad42ab860b018e19d429e853f028e286450d8a13130e275c48e85730bc2178c7e28435020a040c0a987510446417438584cb12e605dc01042238aae182c509891d0bc604142f08a19130e15cc21a8fc50446457c67c869d12d23e3426542238aae182c509891d0bc604142f08a19130e15cc21a83e102ee25cc2658cdd287105de35a860b0aae284c48e85e11432261c2b98435000e07044524153886a11747d9895912be25a4457802109961e5c126875919b1051e55b853f0a762a6c05480e100d203d43058825220a5db487f8a850f9a2d7c68482f90b721beca7680191c4e294c25b8475082d031e2ab89b51366261c61389410ae62094b1c976d0bc2114c3a084bb196d02a65598223156e07640088ab501ea03840638abd153602a40a38ab90cb205da0a3c06907222adc0ec8011156a03d407089e3157a1ad425381e107b232fc34a82508153088c55b81d900222ad407a80e113c6031c55e8a9b0aae) (q (ReplayFast.packedGroup 6 0x82e1868f0b1dea570a0dec8211586134cb6584d304162b0c55a8057074208c4197851b0c422ad45618f25291e289442093d115762ad42fd81bd1585146e7e38f2515ea083457b432f956a278c7928ac306860fac5098be910820cbc7aa423180ae08c423588210416146c02b8f570b8a1c041c6946d1b7508c602b851b104214c4186820b0e023d5ca3385c5127e51b4126841b083250bc01c8549096e1fb49f4823105cd14c602b820b156a1d0476d83eb14262fa4774830d1e162b0c4f19521108a1ffc00784050e560f5a28dc20b1042015c1c38f5687830f04b0a44d3a1ca015a254ca2713264804559432f8bf62acc2ae832e87d73a5c55b420b82ee082c53680570b82266c1c38c930d8637ea109c6312ed1082e1058ab8841b41e4106420b9586082c43796c68417015c2e08c6d01af05dc53640578852208413d8ab71562082c1098f4900ce208413d905d0102035c0588ab50bee015c5618f5310822acc4b6887d038a29da109c0b10416208413d806701ae2ad41f584a90fce146c1098ac31ea62af400c8ab715621e64269451b81ae0064410827b0162019c55a841d15863d4c7e98ab1156e134e4d88ab2895302c425484190a3512a606b83eb0fce0064105882104f61e3c058903f01022ad410484a9080a106c20e8e5f00722b0c7a9852b108e12cc5138453130e4f143948ab089530c341b480b1061a14c439887fe87d702c410580d7156a37ec358815710ba203c5618fa507d602542028b8515650fae06b80b1061a14c44f8826f04110e2e2fb8ab68417020406b80b104160e2c37d8c208717015c10580811ded082e2c4882104f6019c0588ab5041641747e3805715862adc310838b03222ac42fb85571082289c5128d7b11ce25044d185e100962ae463f851708760faa1c5c20b00ae16e4410827b01ae02c4a328dfb298e1acc334866708922cac2949456841716e40588dfb1dea1abca3295c31646120410580330836045c9c2420b904209ec01c866710ba4dfa06bc38b1cf610a4058853904160c3465284292b1615149108095104209ec05885390416055c73c880d1562020403380d707162ad418685d9080a4cb476c83d105d24c04a238b67094612a42698b5b0072135c05d45d9958652745c28a2714562b7c56c89b713651516214958b104209ec29c80b11ea6082c0ab8e79101a2ad455885571586020403380d707160c346a6836303de101420d949d0bb206345138a25130e35ec4a086fd09a62d145b385450aea178c02f80fb0299151655a85f70f4e31ec57c44d390720fcca2392472602151426984a316b51bf64108ff50d52234436b453990ba055c02b4429828e2b02105c30d156a2b0c4108067010209ec82e87c1139e1ad44cd82370dfa54ac7a986610cda417c1058429159a2b144fc8095111e3532214ca2b136e28944a08a271326261c06b8ab50bee178c2f085730cea03ec25d84530a761df421484970a71082e033905f144a25045138993130e208413d8a7515ee2b2456c89f50416562c4808df705ea4f1423b8fb2939f208413d8ab7139e2ac24e8d323082d273e5618ab50c42019c82e8841138f289c51589b7157a26ce56185f70c420e2cac587071b1619dc5598e1312da29024d8c5f724aa289c5158987132626dc6ad845308510546033905d00d60c3441c874102a2092c38f8aba82a305441e749958ffe11242be8f2f0b09015e033885d00ad263e42886108f5b201c0e18a011f6228045f485630aca21fc5618621183621043d6902315351b561828365264e48a2308c5850c2211c436a834a93171e6c9eb49898ec61aa46ef49838d624cca379d14705ee1bca0ffc1ff0336001467f498184220e7cb3b403d808200f24bec5a903de5eca3ecc385060a451453f87d8808b2fbc17c804500023e5a366c8510d9a3c524bbc5ad19812526238856c926f1ab45399029070a415249acfe32d31249e1838385083a29fc63c900106c5244615c87b118fd242e04395b6920b3c7c22d48ff9a2a5f7219ec7b310be0cf442a48f985ee220a471d09712f91bc65008b4f1a0202542d446a18dd61bc4350847a91c30adc65448d7814242f2462c5c7084d22fe3cd89488a7f14fc80b48a588224b9a44fc60f0e9a36d2435c74f07c22852431c57d0ef120d65a58da6905f4184a43826f1c7920b617c9250902f0514511481388b247623efc1ef2425109e1ae842681871bfc06147db838e57141cf47d586ba5aba3dac26f0d5224123cbd2d1247a16fc57685808e670e1461f980d23a91c6e1868b710deb3ee41eb46f38ac22552154c8051406318c9388a09170627b44588ddd0e86498438e87d3190a2f2415491908dcf3f548d0809716751b3e1789176805b00b4603469b808656aa342cc312d5d0d6688c88af06b119f63058cf28cf3200c5018a091402309c5c18be9220a37b432ccec70c531a5c7fd8de2811b1bfc0f08273138602322e5ce7310f1153e09c918c8a630f3c1eb83f52001146e18682c9059a04941e78fb906d113d67dc83ce89db218467580568983480c5c78e30862b107418687b91d2a1b440b88314897b2ba40088b08896b201c5008c4118122442255c3132f85129650c8a13125e2fa44228ea6846b186c11a8f5289271cf439c94430a624dd2239c6ad19f9109e2be858108d65ae2026c157009a) (ReplayFast.packedGroup 6 0x171456187a31b26433c79240818166013402b8abd157629b455b8081158201a43a28ab116d602447288143156906160d382928287523c4e440b381662ae40c2804d0166050c0338ac11e4a2d845618fc7041a2aea0c2c14300ce10a20a1c1850b5e013482e814300ae2a1410b8ac1010208dc5368cf714a508de0598ab8842f085c02681430166015c542823700222ad455b82eb16022c0c08f8a5c85d701340598fc7030a3c9411b8011156a3a5c50c89bf20e908de0599760842f02cc0c6c0cb2ec209ea0c2c18d0287061453681430b5e314a0c2c143011601745604143956202c455a804d01663f1c02b8a850aae01a4560827b0102050c53c8af705e217dc6938d8f1485050e0348ac1028620f4668414380ae2a14034827b01622ad42ab8ac302860bc47f48bce828701a4560808114d902ce10b80b1156a013402b8a85028602cc065827b0b6a2b0c0348bc1159a39dc52a8acf275206146c340b38286085c058804d00ae06340338b6115822b0c0598a8b0fdd06360588ab5009a015c542905d0852020453682f1031a2b3c5858a610aae36120c6cab10aae3cfa0a1c217046e10a208fceaf1b7e569a052c09f0149025e529811f1575018651782b514ad0136030804d04f501860308ac1009b01a40268ab080c30134058806102862b0c02b8a850102019c04b8aa1144e06343ff82ef016202046d988e70d2e06f677b8ab8831b1a5453682f11b66239a0a1c85d0b4e38041288856812f186c0a180971585050e0268da080c301340588b9b00c1041e1c58ab080c3041c026808100c2015c558812bab163762030c107009a02c4040805700c229b2083c04d0162186c7a980979c222174700885680c3019c54282f100c2217404b8ab080c32ad456180611a46289455040978cda3f7c55c8a8515662adc0838a5280c33d4c3368ac3150a12145508323144e24bc4c98ab3031a164c6588b88809b3bd404b80610099025e7858307009a11842c2857d02863cba026c04d012e04ac23097d2831b0d4c9888ab2829b14dc295868a82574a1c6cb964e812f01347a3809704d2171421340c782f200e2052c55d2276164a04bc04d1e8e2fec04b8f0b00a60f5a04bcbfb009a1ff418392870e7e111c2be85c926263ce41e9404d809a0f2c7858ef500c3014c5fd404d9dea015c0638f0b0d5e0f24026842b01ba1cfc2239274809b031c78583c9077a01840268ab5080a06f4291832f1ea60294291832f1586015c4228a251282289c49789231e160bbc3578431150a0e8446690db029a13bc02f8323156e025c536832706520a240c6873f0f1e04ac559418d89762ff42f040a582d239a42e4818c812f04a40a684ef00be0c8c55b8ef306a229b42fc8327245a0ca414488a71106029404b8a3a837b031c78583c90d5e01840268ab5080a015c175873f01ba10840de835c85d7031c78583c90d5e01840268ab5080a111c26e8b950afa06f602b8ac315820e842e085c913c612941f58741156e1ce42fd8a6d0f1e2acc343812a818f018420292872c9e031c39a83d5071a0bac1ec8057150a019c291832f288e2b0c28081bd293a16141918a2700be29b449192fe871b4a1cb2780c70e6a0f5417594470a0249d2063c061018e0b4c197c85d02ad031e063964f250e015c22f82eb065e00e40b996552d4e2d1446683bf0e750cbe1638e8916ce1cea175c06105a72b04126c05d14d9031eb278695250e0184026840500ae1e3c39880dd07aa10ac21081732caa510c1ec8ac3038e019c560824d0b82031a126cab5125617ec9874061860e3c2c02b8ef52c6637ac9cb961502e6018406e824d04d20efc920424d9c3a1ceca08928c81bb32448dd40618e6a387494685010b09013602b8011089e10bc02682c71c3a4a3426c85f2809b3bd40268ac10022015c22f85ef0be613847f581bd00c217040bb80c71039018677a804d089e004402b86630b5e01841cb8f5680af037446780570b8a433c06e824d00ae0e1c1c685c51ec2008c16993530b010b4e1268387071a015c2e280dd1ec2008c55495a8849b037403580570022265c2e2881b0e021e0c8298f568353008c0a282d281bb0374a33805682a33d7455940dd82a21074186853901ba093481b8e8b2a8209c4648814529e2240c98281a8849b015c0a8830d01ba3c2c29c841d037a3294b9385c5049903760a8841d0196015c18682eb0ffe0cbc06e95c3089249d206ec3cd2d32488422480dc879b0f5c8618c4f1cba401a197c15100ae0c343ff8539083a032c4818363071a1da41268e2d0b0a2044224851110aa2cb474a42eb82a20f3420e830d05d60da40c48e9b270a05144a58a2285d7054429c83cd083a015c18681e926ae3eec1c6876905d638b406242eba9b605d4a4341e9835a1bd474d41bd8b92321a095c6210aba495451588ed0bc2178c4db89f90cee19d40958fa309d642ea0a8c1bd158205442698057061a1ffc040806728ce17140f4842700460bac4ca86b285d70fcc3b98269054a36241754151861a2e4402b9467037a09ec5618ab5156e188419781bd158202040338ac30a3628940a88c632a3a07b455c8a53157a29b46ee8aba83db1ac42554151944a22c4040883902a21dcc35881ed0955146ea90905e82a33f1c03388391cd60542197c30d2a4908c6560806715865464a818225123d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af2033c05120ba00f40268a9b14a6019c53682f30b0e2ae2033ca6d0ff22ae45dd8aba80bb019cbba958b00b9019e0338081009a2a6c0588ab50cda02441798051019602cc5618f5315622a842fb8a2711ce1a5c7bb8ab28167019c04880b3017a03cc3f040bd809a2a6c03380b1156a19b404882f3010228dc558810715721a5c69340b3809a00f40598ab90d2e2f2a059cab100d22b0442e804d153602c43368ab5019617dc1798fdf146e2aec34f8d26812300f45364067a8ce019c02e8fa880d703fc070405d807a02040268a9b14da0174560885d2081019e01e804d15363c6c5598a6d14a60bcc02e8ac100c2004455a885d0aba439455c869703921fec41b89291ab9018601e8081009a5782028c0671582093401ec03d00ce2b040308146807b01441e2805107263794a37803d1f8e032c040804d153602c455a8ab100d2155c560885d158618847c98a85134a08c482f81ef144e2f0c4c9809521262aca030c3c500a3014437d806b00c20e1ca3a89970852019c1aa406b80a21bec1c88b6b1b62129c0f08ee508510186028806100ce4394214406180a200f403090e5038a21743c0805680c32a140658ac100c2004455a8abd14a6047c55d406181022aac0e24051807a3f1c065804d153601ac55a80b30ad201a42fb85571582019c82e8061070e0c1405e86d500a206449938fbb133210140b98091085a2b0c153862115424ee451283011cc225044d185e1020610ec28b8b38817b0e1c0348ac100ce2ad40658081252e39ec42e8f531586271c5504061807a01ac55a80b300d22b04033905d0aae3f1c040804d15362a1417c88e7144e01841c88db11cf621743538ac280c301ac55a80b30aae00f45428fc7009a2a6c17c88e911d6237c5c188971376239c4f580691582019c82e80cb003202f455d8abd15723e8403087430fa21aec23a85b91cf901ae01e8081009a2a6c00883ef00d62b0c5b58f5706d60e1c54288e505f22aec3d197551a9102ce01e8fc7019604ac0a98ab10b8a31b464987010166217456095910bf623644158a19137e429c55c40b3807a41741c385d51f8e032c040804d158618845508a271af61bac37481ef08ea2f0c7dd8c3b02e6199ca3580c50165054e0958387007a2dac94b8e7b159a10a442e8ac500ce2b0c9d489f91dde2b3a095c5d5007a0204026812b07222dac73d8a390cda3da44b7412b94a62a140fb804d15360be401e812b11ca2ae45588abb28be417455e9207041a1d0c4e485630aca24ec45892951752208c2ef83a5080d04ae713804d15362a1417c85d5007a2dcc4988b83017a10a40a9945f210102f67e3806720ba361a01ec12b156204ac0588ab5017a05dc214818d0e1600f46d880b108522ad401e855700ce013454d8a8505f206840d3861b1a9e083655c8f7b14a5069e2ab80cb0bee013454d8a8505f22ed44cf89b50bc2178c33a8abd0a7a13ac0818ab90d2e237c8108b8308ae0a3c73341a1809a2a6c54282f9156a032c56188e50c4221145da8a26807b155c06585f7009a2a6c54282f910ba2b0c47286211f26136c422881f144e28ac4c3892f136e15d42b988a300f614f401e8439167502f609580b1017a05dc214818d150a2ad4040804d15360dac5588e270aae39ec6d8885d15863d4cae58f9282ef0c14026812b01622ad406580810852019c0bb866d031a5c9c94b885d15863d4c5508a27130e35ec25480951802240c0f78205085a05bc3ff965500be06845598575159e089456541a1956a17dc3d38c7b159d063602686fb1bdd05de1c38e7b17625c9a0a9c04d11ca2b0c54d8a8505f2389c0658ab50c423cac6bf8a5282874994741847f068e2f1a095c5c51e1e1f5205ec3c5017903ce42e8428817b02f4c138428817b0684ac59727017a2b0403483c5156102f602688e5150a02f454d8ac301020e4c0658067078a2af4a4e80b1144e28ac55a866d1ea6261c4db8f9320d630dc2fb8b851a8e19dc04a805f02f6174407940bd809a2a6c56180810726032c6ca85bd134a02f443a8a8511ca2af41e282f901622ad43108f2b144a24ec4a0812b168a41ac2fb85570bc23e4c25d86950f8e1cdc39e85371d06092c4a88d05076504ae01180831e0103865c385f90bc9035eaf18ab88197020455b40bd8102019c2dc8c8a81670c144d68e752451029642e8fde81230e1c42e9012810309ec0348ab1009a2a6c0658ac30b8202444378081102a20641b580a51dba0e4c472940b016624bc5138f270c3602f489440b3809a2a6c54282f916e63f5481e8ab2814b035c13d4091a1ca0632040c5c12449015e026885d055d0136052809100ae2a1404082f1016601345598abb00ba2adc5298ac106da019c55e8e511c8a2e0c2028a29167a34b456140a58122015c0408319016602940588ab513c62ac4083812a814b17140488057150a020417880b3009a0384560806b156a2acc4f18abb0d3e050c1ca80a5146d050e026806b156a02cc559855d157602444f18057150a0204178881910ba2faa070c05d01010246040817704f50206048808104f601a455885c114da20840658ac30e0627dcb654091810202cc55980cb1586015c0268a8514a607dc048821315690246040827b00d22ac441080cb1586054c0704081816629b40488081156a019c560806915622adc0268abb28be) (ReplayFast.packedGroup 6 0xdac135824b156a334c1cf91b7100a112455c8ab3140602f46668d410aba255492d831f020502ce0198037083a0c34008920928260b2438d4091861a004420e80910166303406a40bd9f8e201450188b10e3e297c580917114f102ce62780df09e90246025841d061a00441b480b30406313c048894b1a6606a40904091861a1074025836307060da410180bd045e4b3c2b78091298e38f418a80e90cc502f63c58ed5019102462b7830d083a0d8c1b5804b00222ad4a4380911e4a0fac50c8c59100a038a048c091160d02ce00a830d083a0d8c1b5836903de012c00882091f8e06b474d80b307ae0f640b894870f1e02f45868e71160902f67e38c3880971074186804b06d2030c74d9061058a082400a804b061a10741b480c31d3641841628ed504ea009c011829101e60614125836306d62b0496786df01162afc3c7846f017903ce186841d06d2082496784a10d56302c01c87b9290e03a629487ec81870c3420e804b06d2030c0d682c5078e313a061c01500220c3420e80e907ae252c05981450242014c06182a30f1214241ec804b06c60dac5608585023d030e00a804b01d20c3420e80c3259e0f5c1ec836306d60da45608011129602cc1048037282621e4885811c818703a4186841d07ae05141ec804b06c60dac1b48ac101e63f441c182291296100c04586df007214dc29a84530b52030c008883d11e2045c4038a03184e20a40cc8ebb13cd045e00a8b0d162633247058ad081e70054074830d083a0f5c0a283d900960d8c1b58369158200440798117129602cc09093752826014ca4386630cfe160408fc103157d047608180e2822f10741868011006a00dc059820881e70c3420e83d706d200444a580b32e560054186841d06d24dd4a0986e3290d03a6186841d07ae0514025836915821e140798117023a082471e81a523d603a436f411d9582012c07981450f0a0c3420e836306d2062416682bf023a1bdc3f686df1e86121c2d2411d86623bea08bc56f061a10741b4811704120b3468a9486822f0c3420e83d706d2004435681a5016605c48f586d881e705143c2856f01f60f64186841d06c60da47e88383259e08a436f840308a603cc0618011156a20f475c88f1105228645098987123a15cc7b485e281e738f4074c5a3091216a2025c41d061a004402586f5079d012e025841d061a004406f82c9290e03a4819870d1a2903a600a830d0022107402580df0592482416280e907a20f649ab836b290e186c1258095158220f443c867f0c9603cca4b883b206216044788807140628046138caf1052164c16a40f3802a0dac00880f3205243148188103900a280c6138665105103ce00a836b006602540088ab524de0e7cb579031100a280c5008c27195e20a47ae82d481d30c3402589b92d31038e00a8abe81bf313c13a80232001012e20e830d00220354135804a81ab53c405940cb98f26034184404b8496012c7399487061a004420e81e926ae032c05a80df01c6053401c40cb8496012c2b78e73290e0c34008841d03d24d5c1b58ac129b6032c51e80c4819700543c78abf017b201c5018abb1162309c0088ab52c6e18044798745158d012e00a80bd290e144402580c1023a00e2025cac1017a521c1868011083a07a49ab836b0322025402588071406280461388b1195e035456e88f7019503563c7809500222ad47ae920115ee032c2eb955c8197025400888291b9a0f6432d8c790f7205b401c404b802a004455a8b0d15c23d345778afb0aba3d744c889931282523c2f185e10e9e1c4c4aa8e050096336a05ec015061a004420e81e926ae0dac04a861b1c7a2afc0088ab5100e2804657815081670f3c40b83d6816308b411c9356814b114c98a4091802a1e3c58c836306d20dacbd5408b802a21542e5885a810309bc20c80d480d315442e680679ce61a22030c5730aea01b48af405d8c3633c202bc0152b1d015600a8ac31fa631d455f40518b8e433a026cdfb061a0134b0a95ad022e00e420c836306d252f41628b7100a216b42d14051802a199c2d58dfd073d013618681b1007b59941b44015809a2a6c04080cb007a0154542805100ae08445368ab313c601741918a37013e005455891a717262b0c0088ab510ba480456080431321005604f8a1716de01bc30483db07ba005410a405dab16015e030803d05a60154542804d00222ad401e805101024ebc42e8057175635bc77c878f1566294c55c855d1ef5015e0288055014a015a028c055150a019c529803d14da0db40288abd00ba16e40ec8ac101d22ae45b48e5319ed0176033805d00220154542803d14da2ac46d98a5300d22b0442e878110662ae43a08ea080cf014402e883d19a200f456081d914d9017601e8081009a2a6c820805d00a202043838f5080bb01540268081007a2a6c8208d8f016201740de815880bb0144026803d157a015456188e5275e032c0588ab50c422ac43cc86970aae4ee202ac03d0102013454d805d0b7239e4820806700d22b0402e8051007a013442e87811c560152033cab128ce00f4033808b009a2b04028805d0b5e032c040957900222ad42fd8091157219c434b8b8b19c1024602e8081127e0de424c8d9e8117014402e85af007a02044cd936f00320792033c05d007a03a402e808b00c201740458011156a2174715806700a2)) (q (ReplayFast.packedGroup 6 0x2e0c5f48b5d157605e40c197bb1586004455a83630aba0bbc1868def1ff9060e1068e312e5105e653688031406278c5598ab7041a05e46d78e31158501de7ac820d02d6080c536837d146e30d44f18ab3156e01dc56088031406010c703817995820834613894100862a6c1868771156a0c2c2ae87e482d729b47ac820d06fa28dc61a89e315660dac0b580bf02f20d9c20281831c6200e4561807708362b0434d8a9a83070dac1068f5914da0df451b817902d6005c14c8245186a278c55980350a92343c2e3818303aa200c5588555140628045fa8caf0b2211d4259845308c611b46ad8577133a00a4083805f0e222ad20c1ca6d06fa28dc1b5820d1eb205e400b8245053207ac187836482f305ac05f8c35012a02d401c81038a922d344f18ab32086040c2e38ab082d7005c14c8247186a278c559949b23da200c01b890d1402025465790430b2e2ac423a85c70a0905962fa8ab480ef08341be8a37016a00d41b5807700222ad43c6885f1c6252b42ae8abb1df20d8c0f7869f0f1e0bbc6c14077841a0df451b80b5156e00cc7ac836b158605942e38ab10aaa01dc55c869710062fdc5018a01156a3eac5f48a9b1a96106c55d8fc1046101de63986f9156e352c55d87cf08da1be483b81d50f9e1aa405a84a10306118c03b8e9c82cb1c1405f8017046e2adc61a8ab302d6278c4018a01141632bc4db81030a76152433d803902f602d4bc1816502f1040e00b8705020612dc01a84751b92343a11bc705017e005c07a85511dd621b401c85330d1108c618687652d1a00e420d8c6a845f02e46088ff9224608144868229058e0b3c3fe899d08961cfa034c705017e219c034422d8a6a4dd43e482cf06d108a605c838906c9089635586ad2b85023e047982c842f2c546d78152842b570c1b44015802a2602109c0150fb5083600a95a283d30054b4a41e5802a0ffa027c015009d076600a94c0838b005485c41bd802a50fa0d4c0152b01069e00a902c834b00546ce41a3802a0e720d0c015073d066600a887083230054531418d802a2bea0c4c01510ed05de00a8b0c82db005454a415d802a2c4a0acc01510e5054e00a8b1882a3005443c414d802a2b820a3c01514f904ae00a8a46823f0054384411d8bc2179c0ae93c0822f280c023948e81bf12042dd859e81933d1474e40579c7a213c754402b802a1e3455f80c900222ad438587cb0056045c55c8ac10616015c18c869701be047c55980c3100633cc18f811d1379047e3d99487105e38f41ec80811eb230aa06fc0150d2e004455a883d150a53d41788c2b1b6a20141f383e50eb6280c5048a0119f2229c4aa8b83169e277c80481fb129e31f428f8ecb0f61015e08b805701922ae401587b300222b041858cdf00222ad41d08ac10616037c3ad875d19e6200c8c68a030272047c5fa861b23a2216c5588e0d1729047e4018c591c09037e4f1880314063164613948f1c0a037c414411d8eb6011a08bc057156d037e3ad94268057032402b87cb00222adc1858a9b15822ae455a802b150a037c2ae85650ac636cc08b8805185636d450483d92e2e0f8c1f0929b0eb62e0c7858cf9272e258443d833b0706068c52940df8d2e2a6c55b8011156a20f438580df1562045c4028c2b1b6a280c5048a0107c60f843ad894112aa2e0c4e28cf906020eac4ef887b0bce10ec2618910822f0dac67983d92e2e4a6c78593970675037e34b8803197a19f47e58a0308b2115c1d483ab074624eca2e402b95721a5c54d8011156a20f417c8fcb15721a5c54d82f90186162455b830b15821c2c2b1856505f20d0c679880307c60f845018a091402309c5c18b4f1d2e1d6c67c8b5f118e277c43d81fb129e31f428f87b129da00ac765835728c202aa061cfcd1565015e00a80c90f66004455a80c310ce3ccc02b856f20222afc54d8ab9150a2acc17c86970aba255450185511c7e577a02bc015157e037c5ca8a9b0f66219c7998ab30f6603240618867080a037c7998011156a15742a88a8505f22ae434b8955125a280c02b85cd02063c7457341038e0a0c42079c705002e173495040e9802a518c55f40df8f66219c3278852819303a443386a90f661d8c39b80c90022537c2a5924901be60a401c842127d9037e06f87b30ec61aa439b8011249214bca4c40e98ec61aa46ef87b301e60324074963f10b503a6079833d00221de441e80e911e2038c35487b30ec61cdc25d8ab50c361784663899e81e71aa43d987630e6e032400886f70db224e43e740e98f661aa406480e910b62cbc3d980e910b660a43b186a90192490c37b86d881d31d8c3d986a90e6e004432e924901bf1bdc3e740d58bf62ada064c76317e1030e433895a81670c34b4187688123012c20e830d0022024401980b306d2062416283cf07ae34cc0a281208167024401b804b083a004438d82c5059209ac9ab948706d602ccae18dfb0b36192c22480e310c6327a059c015157e00540258091002200dc20e871b0592521c68a856f2b2202cc33f861b058a4d5c1b58095061a030c1c289db1b6e0f6406440c3802a02440258011006e107438d82c9290e34542b79591016619fc30d82c526ae0dac04a830d018656ec1e8883b07b21604064c399142a019457140c3802a0c3404887ff00963f1c0088037083a1c6c16494871a2a15bcac882c526ae) (ReplayFast.packedGroup 6 0x34541a3438da012229a035c7250bc2095c2b1806a871711dc21e433388ee115c4ee42ab870a0c145018a0117ea32bc6a3859300be0254b10836501de08ac82341ad80c6457a0b7c423292e00cc01b8305188a1efc9fd87ff0d5e570c7598369058a3a1c39d835d004a048c41c83332c29035e06b8abc82ab38f41828c451c560554785903f272e570cb0a82ab0b5205bc718841d109a14b40918023191d05566758e2b060a31141c587bd19222134909849b01820d8c1c1904704121ccc00686b1035a1cf41ae8025031e00240aa438b9c7a216c7188305207e1ffc35795c3090216a21bacadf15ba1d1457141f988f6258c4b3887f03f222e218ecc470b5a3bd4a2384270ee620e2131cc451c1a311c2d68e31084e216c3b98e3d2dde098c1ae86af0e7101fe42f807f098107062d581c08597280c2128a0085871bfc36f42b98dae1b7437f897485334adc401422f814e0dd20c3c55d140610fc3a6948e80d31f4c27b87d6809f16cc89193dd0071001e9aa82cb022100065368035041a3d641be8a37000e013c0008ab3045e304405c831b1576186c32582c30d3e2b0c20287a31bae2122000c035041a3d64536837d146e001c02781a716421624382801713f617342a892a108fa3cb40348ac30002061c5588b4d120100062868a3713f614b429a85510e0a061c55885550001061e2e697cf0531000631d8a370b9a013c4018a0914022e0c6578d2f0b2a2aec04a800107fa1a540c38f3481eb061c630883280031bbc15c929f0002386a027c47513f5001e536837d146e3d64106803506d6001c02780f515660c6e8918c1081eb173400b80f500720e2c229838d063611bc5588d631ae2332a18dc31d06362b0a18ecabd157239cc18e878f0f7a4b3455d438d88a6162455e87f50ff215741c38c45062611bc5618ab91fa632ac3a18077061e2aea1c5c5890a8e12c425c853508fa3cb437f8ab90d2e0c743fc857d070d0c7655c8697157a0c6c561948702d62a6c560979f0ea2284c9a1431b95722af45a58c80800f083401a8a6d06fa28dc2e68abd08ea3fe45598007063a0c6c2be431d8aba162c6d78c568637001c2378ab908a61a5c53692cb06363f2a003c20d1eb200d4536837d146e11d47fc8ab308ee173400b8abd1562200c2aa8a0314122fd44f680070d2e1b843518ab90dfe369425b84530a7615cc66587d12aae13f45ac4007957a083401a8a6d06fa28dc00384751ff20e1a003c20d1eb200d4536837d146e11d47fc880314062fd46318ab31562155423b85cd06d6005c07a82f705e60bd418d831d000e2a6c2ba8ccb12be114c27c845d09623124990854d0a8e2b0455d9447007209bc0c8438795662ac42aa8fca85931874164401f8036007a08ec7f902390e063fb8b7c86f3189c1d841438b5a050a10cc745043108c635582308017175400540098baa00221b8c5d51445049e2ea812682431754090436d8baa139a1aec5d509c5048e2ea812286af175433043558be62ad21a3c5ef15690cf6b6e8ab4865f56b455a432b9ffe2ad2087c10f1569045608a8ab48237046c55a432789aa2ad2191c65715690c7e3238ab48627190c55a43118c822ad2187c4df15690c2e3298ab485d7134455a42d589c22ad2169c4d915690b262fb8978858f16ec5de42bf86e21b3a157c60112650a9e410902e82870a2c0a142998b8e3d2a149c2cf1c8d09ee692814c84eb38c4a0941098b7e0422135c6f9094100460088926849b26747be410d933a0432123c4fb0e2909161c28aea84730e1431f4237a246120a06fc65d01bd08c6932893684530c4c5e841eba87613b20eac6a9065507361c1838083230c345b8418b8b5a12ba0c1c383138502fe38280be81a71ab4069408d871e02320bcc76f039905ae4308ed282cf217c5f0414182d25282047cf590321013e1068f5914da0df451b8035157a05041178ab3040a173400b836b02d60c3454d804f1586004455a842319d612fc2ae83671582186c04a816713221662027c99d156608147e9808f009e11841b39747156105ae1068f5914da0df451b8035157a05041178ab3040a005c1b5948d15863f4c1b0804f880a0b047308247009e1bfc55a8aff1571023e5598205157a3f4c2be8ab11ac62f946d780950d2e18c41b38ab9011e2ad20a0c14108ea20d455d4141957620d41068f59006a29b41be8a371ff22acc55d869f040a0a9c1a1836b100628040a08ac300222ad49ab855d095905065f484790d3e34f4807863b0b165e7c6544103a832416411440b5ab4a2ad203bc5ed156900d6536837d146e3d64106836b186a005c55989e3006a013c38286ff156a2af455c855d1006280c5008a0b18c62fd465789b724e2164c04a80770b8e0dfc7b94077956e2ac408388e2806b3d641068a6d06fa28dc61a836b02d6081401a8095016a00e44f18ab3156e040c4018a01195e5eec9008c56806b29b47ac820d06fa28dc61a89e31566005c55b836b00ee00d468785c71562050440197bb1586004455a81070a85050603b8a6d1eb208342a4837d146e30d4559801713c6200c1b580351a1e171c5588555140628045fa8caf120211d425984531ab615dc083805f063a2ad407788970316050434f8b41157501de0b58f59041a081401c820303de29b41be8a37186a278c559836b00ee2af44018a091402))) (q (q (ReplayFast.packedGroup 6 0xc1407184a501de0cb40058c45299e1ffc34a898f018e126424395c508623c2c06b8175083a38c42868ab7157a2ae45598a9b0456030c17f89e3014505d61b1926f29b605d442d40c7988e1282005c4a1018e311c00540c78942129401283f1267220dc630818880170dac16f80e301de0cb418284a509421264235857d004a063c013824d080a0d7c1b396fd1f82080cae2800b0ef611440c482e9092a125c5a888368017009419384cf00160d5c063435f804a02549ce822b072e0bac3688346849b278cac4422b93c612a455940ef8942129416f830506d63e040438dcf06be074c2c28465205258543f880ef04560932254cb4d1eb9129e235857e86bf12841af82df1f020c14043836b2e8112962508025004e0422250c0e305be0c141b591451b9e0cec19c8089005207741964499867616142359144890f080c4cc448581120fc4bc59339106e11e4014850308ca52d403b42dfa54603a211fc8e513c641fa11ecf1d01c501d64df8c5911ce01d435e420182c64be20e8c1d11e720d541a38501296907462c085850cfe140403b41a58c42319a0c5c623166d050e55c80d70d75025e2d68c470286036c8a281dd067e025c02d40db8f0e121204bc64b1c1a311c2a980db023e06940c581d114da025c07141d1ab8a451478140db988e16b406d8487228a07740a1818b08fe3c1c11e833880b7311c4308e0d10be154c2d685a30b3e11fca65820101b6074495191452e0a4ff4a6d805a8403038c42f85ad0b46167c23f94cb08ea3f1c62382011d0645140eb8f03037a0dac1ad885b0f1e2f9a100c09714d9036e0118499090e168c49294cb002e3fdc06d81d104020b7c11f449988fe2aa400b8f06812f3dac5018abd18c6025a243ce3d05be126412f8486893338f4427884b2aca121ead98d32890b00a42c0814b1071120e32f8e3d1c1a16b4b77825127f6109a151c833106e0a8c03b8e65068d11f61878076850b1be414242418e0a090223cd26528b25712239c7fd0d621abc393445d85a61cf2227d6450f09112608a84411e6e0cba223cb3b11664f0c46580aa88830b54357873683fb10443d781fd1e2110fe02193c6887b0b4c3e3426f84de1efc39c44398f4215c2216d6ff00720c7c03b442b805e18f2211c4230e6d10a639b8e9308470b4c01444218d761b0434e82891eb50df60148377822a0d1a1bac30f062601da1b7d495010a454a194ca0117d218842fd8440842f0b4c03b41d98f32200c5f28fcb1b5e28242ac85550ab614743168b8303f106365e489d082ff1e648f1417790064c849268a031412070c0e58941116227b45e4841682db155c2fb898482bb04541aa4135826a0a3445341538c3a05fa016c02d01c504ae0c48836805b04ac81c802d08de1bfc36d81b91652017c53688071406248419482ef0ffd04ae37f846f005a2ca48858152805b00b4885898f0256054e01a80e2825700b423990390d565a9c617883907b21bfc23786df0372263c02f80e31a6a29b2016d01900a211cc095802d221640e45618f3902a61ff435594cb02ba038c561905b100e28045f4905f0c3654bc6cd83470432495456e415d86d6038c4018ee714020d8c5f48405289d054e80c8051025640e479c802d22162b0c37f846f182a449c50f85030be2417c10b8a27144a31646138825100606342fd8354829b00d4403412b8dfe11bc2b68b28805b311480c805114da054c1b7812b005a157456e8adf06ea201450183771b6900b6095836f203229b40288153029a2a14048802d084226aa016cb0b005a2a9a0a6c2f113562b745218805013e2804598919f169e1b92095d01914da01440a98c4502ee0574095814d0d3e15740ec809102da0bc404f89f511ce264466a8f5c83b340640a6855d02ee1a7c0ec436fa03229b40288153188a108c2ae837d02ee04ac34f836f150a02440ecca9b122607621beca6d06fa5bec5218a4501221a7c3a28a9b12264d0a211c14d06fa28ea210c2f31535054e622815315c62c3c524855d06fa26ac17882f307af2a5c0488aac85db0c341eb811b065e00e4069820705da0b42201c541110625ea1ffc5b307dd0ff60f083832bb90fbe37f83bf0b4a089474295c287bb219c1ee43e5865e0d1a1eec8571ef21ee471843d3994e154437b98310fe50f363a08d18833b067475b8c5c87970e1475243c9931a535a170c3130d150a4614882e11bb50f1e22590e68427267410996d6825b155c2f089a3098e1174096910085c70cec19f81e103450b3e34f883d288a062437c83bf078e186c1918d3d05c6289445883c910720d54a2384bb1fba13fc39292870fda092c16783d687930cbc41c86ab1b02511a1e3c6f9077e0d1c19783c59fba01da1dfc6ad1a0d0ef6159903487671aac23486d687131be40f08ca70d9a1b7a166c7c507e20cec19c980d0751082620e87ff0d561ab4814836306d20e2410482cd11fd06fe80285a3037e235a18ac85f09820c5490443738c420dca1d8c4bb00ed0ea670e8e8903090e8e01981850d710e7e1f88e87187e603419d833f070625421cecb3712ae1a645cf8cff087634ba191c323061600e21ccc69904ae070c0fd88b681c318344d3406b928222c407085df0bba01aa070c94112760ee438b825701c105c60b88122872f01dcb498354872b3d947119749068d0e4e2e38c5a8723) (ReplayFast.packedGroup 6 0x186c07280e2832337cc2cf41538b46186c0a940e581ca2b0a0a9d77d100903965508a2718b20004402402381c6002c00480230b7e15f4230858106fe2b0c0728085038e04240a988cd168a1ac4133829f092606da0a9c5bf0afa0024885800b0046114c5618175090e289c4df835681cb039408fcab30c625eea072c58100163ce4bde8346804716fc2be846108d61604885837f288e20e401182b5010a071c0a980db0322125c150829d0a8e0c4c03b868b078e039c07284b71cfe047a011c57d08c211ac0118f3902a506ee08a8c2e832320e4221819081eb495455940c597da097a01bc5ab0c960932004c797018a170c004886d0aa203d43494009818a00dc0dd800901c506ee7b18fc908c2071c0428c470052170c15a8b450d62099c39e87390d8a0d741888347288654a2004c0c5006e3d8c7e48461038e021462385c3037605d400481d0837700a4943944704ca125c1e7831108be139403b403781c62b0c06285c3001608348858037052e0ad49d7911b00be02140dd88cc856b0e4c6d49448852f002c5364037818a170c005820d05ae002c06285c3041a446c1c9857d010a511c06d846110720a5c94381c7100e376c24b8a01006e2fa471182b486b70834afe43579f8e050a170c78f25a50b5e24a8174856b01dc13cc61b20bd03162df80c510da154485186930292224a062c0e30b7e002c06291531e72074401189cd144e482c56141d1801640647e4846108a6311c1068f8502a62394afe4153a88e4a1c06d911d10710316561800b2b1a28040628be902a616fc0e882758b02008e79c802302960fcc9a98426804723346b98023084d03165f481530b7e002c2be858108c23ce41aa8347061e186c18f80392e4603149438e8882a716fc00582752216054a13ac57d03d3160479c81d682e3201c5008be902e10746472827882e3379c5594153ab1a28045f4820d090e2a045848b1115322b9434c82f122e50316a2381d1173244fc86f835480330ef45d4400b803245140b78019228a311c00c81e902e20314a678c45228a0d7c27483f101c6002c2b48ab9146e2adc54d8ab313c62af4403855d1412280450589c5170632bc4db921b240218cc34b862f08ee054c3aa80a2818b0c148a283f910c248f4284850719f6428c340868f0c9e194413a926f018a532c2c24171803245141af83f101c6002c0b88c47056a2ae45618a37156e2a6c55989e3100e5024207840d0aba280c50089c5188225046578b372436480404c809d212a10ec44b83af0bd10ad60b88019228a311c23583f101c6002c2c2839705a60e52145d3f3162d097e58b920515bd07a600c914501c6002c0f48c4502e2311c04b417182e200620f4c25f00320fc407181e915862394ac68a0117d2306c55b41e983d200648a283f111ca038c16980770c36562212fc01903d24b241f880e30016239411dcabd17da2b0a0f4c00b01c600641f884a482eb0d5c2c0417187f20fdc0844097950a202c5008caf02e1016e51a82b5153d006600c88cd011220e43a090db01c6002c2c2845308c2499419f81b9171a2ae200cc0e30476006404385c705164cbc0dc8fc70b06114cb004019803208eca67809700b60c1419f81b901ae1194071409780b6006411d94cf1072161423584610f0e49940f4405b803208eca678837107205d402d809682eb006441c823b04be05d455c8019299e4b443a080e3001608ec4058a0913da2adc5018c63141626dc5008caf17063f1c62286bb146e2acc55e89e30456294c319898b1e3e43bc4b8815282eb20e41828837299e0e0c83184791ba61e1cc0b844d02ea141c73742d197fa255212fc01925a2038c54296a3195e31140b8c2d7156d00669518018818f4954420862115b1006600c93f9018e038c41c85850e821184932817083af0d547b2834680bb128455b4019811204ac0448019188e00a42d680e30016274c7e487d508c2075c93283390f820b8424b84990c9a41bc01c820704be20e414e82d106b601742d1449993a6002c071910b1f92114c7c288e5099a513a24bc2650fd21ae41b842e19f92311c01485ad06220d5c17087e900ee37c43af8e228033038c0058019072b2b0c4ec8806825704ac63088388033038c00585bf00320d5cb47849686af0e5c1ca857c803316fc3ea800d24ca022499c943b10b212641ab801905c21e1c2848507023e12e2170c2650fd21ae40c896e706e2151c17044998016038c99c8859287616fc3ea808902120034932802704ca1fa435c8ddb06e200dc272857d00ee114c30d84991f0905c67e38171067d07a619f81d703d11296472942a83d30cfc0ee81e882e306e40b844a18c4230b224ccc0520bd125e5618495980a121e55d8ab3243e2af2242cc1b240a2b62232cfc702e3350c55c40c7906e031c0c4416f810e129a0aac16f02a9013618285ad1e164e5c59195c309020134b0a81710b450d7e8a283f10efe11c44a48a0f0b090d5e96883050706418cb8281d3067611e4aa483a302421212174c6850051016e1828c471c1a1ffc2d687871c6216043ea8297053a016c0d8884b05a238f216fcf0b272e0cfa126c5a326ee167a0c7ce0d0e422e5471e944a81df38f4a4593a110b5025e41b85ad0faa025c0d18f02812f533c04b40c78eea0d2c308898f1072009401383371e75002e2b4836b05be)) (q (ReplayFast.packedGroup 6 0x320464284590f5215044b2897a813b2ae41f88307013a445451389bf18b21af440281b92b0d02761f8830700121014743808504964b644ea89bf18b22ee440281b916490216183808480eb027400480d70742038c5618ab300ea2ae482d880314022fa492a8fc7157600041548a6c80eb416c7e38b0b159e2c0ca8b8a7b1962000403a8d3f137a319c4ea8a2705ea072c31d92d9077a403a00cca031412280463188b11a4227b45f4874b0031028e0518acc813b0274071400b87e20c1c005409d813a4ce20bfd0f31565027604e8ac28017475419c838f001502763a08fc70742002455d8abd15720e1c40190c702fe280c5048a01032e0a0c04e418d8c3608720c0d05b18e905de056817585a60d2a0b3c0ad05aa3aaa0a9c1250071053688887d6814f155c22c8d1280cb18ec053806482572d14211410f80ee0b4c16a944700520f9408a8d7281f71aa43b58375107210b4169944681b70c44056834705a60454a2388cc8187155c31a8fc30c0637e2056c31100ed028e5a38acb14de1a6400088051a82280c5048a010396070c04ec8b113da2fa400c408582220e7a02ec009156100ee1b080b9034100b61bb8c2e804706ec99c40199aa644543c992df02c60062005d799301a42c2004c0e300460024005803500ba31145368ab708de20145018a09124225045c1802d0ed63f7c354893d21a2305415c84bb0372294c39c878f19221efc42690f7208e028c542803b013a2acc4f18a9b0aba40ec04240a3940624840af8c951566017c4bb402d8016008c02e8a6d188a2aec34f802d15360bcc80c80c2805b002c00480350046017469b8abd100a282455d802d1706369c23a8b5d03de394418693570342367c104409d861a53c41b4405d8012002c5368ac3013a2a6c0568ab7006a008c4038a0117d2028c3108f2b10823f4c02e87750df20ecc75540a3813a2a6c0048ab71586002c5368035100e28045f48ec714122e0c50188b1124202b410882f30046028c3ba86f910720f646b5931f064a22cc59b81b911f6255c83b86d91576551434a87a31a3a102c0ff40a3804600240c48fdf04f20a8a04ec009156e2b0c0058a6d004651140c487751bbe0a1c3548a3720322aec67689ef156501ae0dc907680b30bd447c40238046038a01dd03f0b5a098c128929d1921008e55c800b001200d401d802314da31142b4806b15362adc1798697100a030c5018a0900fe318c490894111622e0ca118059157a2e0c4f686971576035c0a1818d16b9016681f85ad00b2098c23f818080d7002c00480350076008c62293af0d2e20140618a09170601ac7ec805880d7002c0048035004629b401d93af100a280c6318921284628245c189ed15361a5c4aa8c451a4622c44a0893b141a2a1455b856915760e64761809d10be20dc1ec80a30c3e1e94411874900d5028e2b28fe7080d027655d8697157a035c20b814280b3311462385ad1c1a01641ae84270ee6120cb7785a3279600e202cce0d188a311c1ae85ad0d621ffc0d980590e7e11d46ab40858bd217847f685f901fd00ee011803b063a311ca238e0d0b5a510462280db06da063c943846108fe1a0a01dc0e300762aca029c1c3259500ee55c80230012002c01a8807140602745368053010a31145008caf240202542ae8591141626dc2b48d2101f6043c186841d06d240fc78581ef007618bc23b80a317b221fc43d88bf0bfa1d4a087cc450aba54dc7b340fb804631142ae800b14da002401a880714063484a208c63140232bc9008095141626dc2b48fc712aa0bbc17882f701f610743ff836903621acc218887b12b224140a140fb9522024c0bb409d8046510455e4085900e28046578a091706280ca208c4515ea2b6457c855d1eba164469080950d2e18bc23b89a105de0bc4546841d0ffe0da40f781b12e1e2f6476c879d118a027451f40538012278a011cac301c6008c0058009006a02140298a6d15722a6c1798ab70b5a1a5c3d68f6e80a7014c042800b001200d40118c050646186c7e484610b5a16040ba88451e561014591837f207e1674a5e821280a702147e484610b5a16040118175188e002c004834701f654a479c8053163e043c80286b104ce04ac9d788e5280a0f643c78a9b03e639b2042c00b001200d44038a031242008c5008be913c629b4042884515722a8434b876510720f646468a9b15660bcc811979f1c32387c2b081c310fd0216004896a80472b0c0718023144e316400580090299008e01181670c42054c2d68009001630b4042827482cf002455b4153804600240058035100e28045f48485018e0aec6578a0314da2ae4559855d1d82080469086970de5008e004800b02ce021401185ad03d23f22011c00902ce054c01140858b8e0e4c2c09447010a04aa011c0090016008a0b3c15703121d9441c8103288d054e005861b068e0454095944708d608d2081c2d306aa0396224811b285d008e01a96868013002c004802302ce4b440f589f3247a33ac72d80290f0e052c2c284690d924352011c023135e038c005800101ca114c4038a0318c6008c9648ab915760f3478c40e5804616144498e211a31008e004802301ca02e42d5857d165611144ce864d0c9200e48a981c7040e0d941b5968308324014081800b0352054c56140e58046454c00485ab0c9a4f94005857d0322) (ReplayFast.packedGroup 6 0x319c55d81631412280430d869f17062fa460886eb1ff6030c64e40158006239401193af002a5c840168a992c5e299a016c20d17d90056011820d00064ebc00c800d002a1aa43b585b300121bfc1df883920ee1b5c1ec8e5b053e06e42319367029200b40e2803b150a20145008c1317d2406c540403b959e29ec8c28a44805b005c07840238032000c00a88e503aa1bfc11e823a802b000c4728023002a0d6c561402391ca2b0c11e95fc802b0064006800311ca002404680e9002a57f456a8a9916222abc2ab9454802b078404686ff0b660024188834705463a0cc068ee505c5000e00c80030ed61aa499c8075288600546fd80dc802b01ac07d90db0d52511c1fa846d0c4a0dc4aa04003803200b4042800300463d62001c085001a00b40018ac3061a00544028bed141210145c1969d03de00ec1b44015a0b60c345858a61100a28245008b8317d20a2c42181ef080a00f400a4003810a006400685b3005a023c56183f106320d0c1d0800920b6000c5f68c67080a186c0888c3f301a0c246e9849d0b45000e82d858916162b3c5308557100a319c5018a090c3618d431b89f517060674a748d2f006222e41818967000611ea042c019001a16cc016808f0d6a002404280a3018700040618ad516221b1c5408a4b0aae1a7cb858ce713562f942ff82f505ee03162198fb28187162482d8abd15622aec5368a370aae1a7c4028bed2e1626ac5048c6703ce058c5f282f7170610cc0fc40a3861a506420c831a811f0c446fd82250b4500b600685b30032023c106802d0479023e561808f001a1624004905b157a2ac455d8a8514da2fb434f880505e2104c5018a09140226ac8ed8b8317d215647fd81f90dd1023e00685b3003200b40478a991622299c3639558811f416c55d8a852ab2294a016c30707e2002437f808d03c20b8cc068c3f1c3a3a2422f8c5112a6042c01c824302e6168424680d321621b7a006c0e300320034047802d01460004354876b06d6027419687d9004a153423688ef0a1646fc26b902906ce0a4cada40a381c60004004809d15862acc82d8abd15622aec54d8a531006155434f8cb11b5e28247e58be50c762e0c180838a813b1bfcb1581e12baa052c7728c2f1065023e0168019013a1dac0359339011e3d640d38146813b038c016800d00320004011c30d06d60fc4042833b06720cb404183a903b60e8c1dd8121004500b6071802d158501ae354876b0dfe2d946e3402d82e2027400c802d0ed620e402783d9228a2014501892114da2a6cb408e190dfe01aa04ec019005a1dac07d933900ea1e3c4028a0117d203d2016c009005a2ac482d8abb157a2acc54d8555100e280c5048a0111622e0c5f48fe5243e445481189570d3e26ac81d83ad19fd00b6006801915762af4559880714022fa490f87c1005902161f895d4805b417ca27861b080a00b499c883907e6511c2a6846d0a160c9c17583e505da06d415c400d8032003410680e9011a08f2006c00d01c5013e2a6846d013900365618c05009e239400c800d2ac63cac3c7861b018a1aa43b587390e6e20e41698295005205141a3404f809e2b0a03ac6a90ed61ce415c80ed21b5013e0068019023e03ea006c01900122ac4561905b15762af45598a850aaa201c5008be9243e558c0068a6d003f0bc44d5400d860e0fc4011933907a23a24858877f18a2117c00684e502c90066071801900ea16cc2c48009157a007c1b58ab115862ae400080a3010a3f4c0278a9b0d2e155c4018daf17ca3f2c5018a090a3a18dc18086bf1706115c0fc40a3800200245588a8501d23c747668b451fa605dc99c86970aae2a6c7db9562803f2af400c80750b6616243358009100a280c5048a0118c627b45c18be915622b0c55c811306863f4c34b8c8118f6007c23a80db1536446455088431ff6186c20785a11fc2028c05c801d018628da06dc80514022fa41d080db03ce210c420812b82c62382089cab915860024558801900ea20145008be914122e0c5018abd150a246459f8a9b01b6155c4218697208a31ea087c3110b3d021618880ad0b460b5481f95c2807b0c3405c875f0079013e042841b0832013a03acac301c601d40048fd315622af455c8ab3153615544018a0914022e0c5f48caf138a446480f869718fe451c180838681832d140958027069501d603a80e280d301a40a640a3966e22bc5af8753102501d61d0801900122ac455c8ab3100628245008b8317d232bc7e9925500ea0004536869717b25d742aa8843203e044c470409d85a6142a03ac3f1060e4ce44668773022a043c7448895062600e200cc009003201d40718ac3013a2ae43358ab120b62aec55e80d7000229b454d86991a822f8c4028c6724c2070c2898a0109e6115c38c8540813b2ae43358ab120b62aec55e80d7153602745138a25145226fc62c88b113da343469d88050f3e2ea43e887d30a1e095412785410436246a04ec66b2ac6445488c8305080a103c088809d06d60cb41b194970182013a03acac30032038c004905b1f8e2acc0c0838715362f9420782ff060210348a340199586035c004807507422af407180a315763f1c55c905b000229b415488050aae006204ecbe324c2145422c8ba280eb035c03a905b157a038c7e385890cd6002404e8acd1602200c5018a0918c627b45c186bb0fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x240018c45157a01742ab925105de200c5018c631a06115c99081b90d322fd405383f123aa2c9402f94730aea2a3430191db07f64ce4919800b14b5009600188611c9a009200dc557140628041658c6317ea25544e2801b0c0634ec18080610aea06e4bd78a36804b000c91e87412d1e19ac6228009004a2a6c035816b0f1e02145658b010aae200c50188b11f8e0b2c4aa871d003a344418082ff098e3eca042c78f188a2ac42ab8803140628245008c6317ea22c44f689c5014e02143e88abb24a2340c94a830108ae13142014085988a2fd42ab89c516161a6421289550036180c180857500c2350c02f8a4503725882035cab90006311402e8557004a2a6c55d803d905a2a12012c86101b1008e2fb80248007038c5618023007a1c2c001800915622adc0838803004b18842ab8a031402282c0ef8bf512822fa44db80850ae6178460f88d5086a399a011c03d004600940358ca501a61aa43b2899d08820b543db873d1c6a0f0c83b87dd17ad01ae0718023007a0094035808f0d521d9400180351536410437c83bf0dae25fc231826b06560d1c30d8ac314422a12047c6a90eca39340ea81751e19009601280e280d7008c01e8765020600f401187652891009e0728346804b00f401180030012030c0698ab115862adc55c8a9b100628045f48ec71ad6009401a8a6d05e6036a012c0090006008c01e8697100628245c18ac314022fa47fd8a0b136e280c55b8ab106861d943e58305004a0dac013840501da2104047878f1566110403597c5065903b6202883f2d7d00961828023007a2b0c0018ab70012200c5008be90d2e28245c18ffb141626dc5018ab106861d943e58027080a03b4420808f0f1e2acc2208f0f2b860da40f78c7d08ea00942d440ed880a0c144f1883f01e1009e011803d15861d9483f861b01d900963b2834b05a6009c069802528fe0b14a1040c18a422792012c34b05a6009c012830508820304a3f86b1042a3452078cbd903de3c3c3ff83690d5e570a076c2170695034e3b280e502060494186944707a20f5420d8269007200a4187815c81872b0c0018009018600d44038a0117d22d3c06988e5275e2ac455b8ab9150a29b454d8697069e5e7c763931f2849034e0048003018600d44038a0117d200f40118ab1156e2ae45428a6d05e2034c208841301b71a5c4038a0117d2280c98f8cef235a3f2a069c765108621143c7861b0882260c1f240c3807a008c001800901862ac44728ab715722a1454d88030d2e0be40fe907f1f96280431586270c5a15642ad8b4f284a111ca30936881871d9499c403d807a038a042c609166500f65618085007a3efc55d409d8aae306c2fb8d78810b2aec34f8ac30186021400180d3013a00d44038a0117d2036c616861b2bc2008c04287750df203b41e2899c81db008c0428775068e1be406d900b0ffe1aac11294a9091e0cac19e822d0fda38cc41c40dba0160c346fd86ab044a0cbc1f283230832530a04ec023010a0c146e98231044a027430d8323185a289c62c880706d60cb41028364813b374c112900b0eea16a42d186f7013a12243e186df066220e2069c00318d1030e561805d004602143ba80030186034c01a8807140628245008b8317d230b45428a6d2a8a0bc43d188e512aa0b3c5088a5281a7000c042805d0186008c3ba8a850f46034c54d9563117a289c5298c59194e0784ac687fd14e64d1a069c7a3150a008c042877500060c1c1f882cf164e294c067c8072a0e2822061c9e3150a2acc61685551382289c5128955068a3152042c0e3010a2b0a035c06b000e0c8a051ca0312aa28245c18a010702476c3978864810b0214b44408f97d2307c6578bf50aaa407c849890112aa3dfc59b8ca906020bfc70d8c431d1a033c33d408580063fa4004803d0c5618b47e38ab115762ae43d1880317ca280c5048a0111622e0c5f4955f2a8a0adc6f4807519520e741d682571f1d01d6a12904480d74d5405c897c807b000c55b402381c6008c00181891fbe008c0018189158600245588ab7157a2ae47e98e4d006a29b4633880314122e0c63d8a0117d21a5c316862b108607641a482b705e632a2011c0e31006008c0018ac320b606245018a09140222c45c18be9156e2aec55e800d2a8a3f6c82f917f0d3e369c5ae82b7288a186c31684751bd2558c54d80312952255c1a188fd1ba60a040ff402390063f1c0018ac320b600245018a091402318c4588b8317d22ac455d8abd1572035c0a1802320be2ea494a90c7182e1bac1d0819b04fa1462011cab720b62aec55e8ab915361e544018a03140222c45f48ba91d8e446442183ad04ae2cdc8469250801b2b0c82d942c8007038c00192c91586000c4d7800300123f1c011800d1562155cb47889a80770164453402d8aae180cac140239006000c4368a0117d230b430d82a280332b3434c8aca802b046c18f8346801b50ec001c0e30032000c00a8023001a1aa46e99730801b003401180030b6600ecb908ac31eb2416cb72880518ce00b4504403b8046003400a85b300322af401e832d1586416c01d403d8fb209143bf846d11dd00ee4028c6714122aec016c61b17063adc6d34023802a000c006801900121bfc04e80230ed61aa40b3907707fe20e471a847f0902396c1ae40238d6a2b0c0008abd20b616243358bed100a) (ReplayFast.packedGroup 6 0x4f435e8fad13f901862ab8060814704fc501406980065fe2017c02f055a01a203fc07f01c501c61f3861500e2312a013c1291d9e3b6c188802680ff01fc55840a19a424c746138f31234a010c4a086311d9e481467c8de31ebe21ec21d93b280a7157c2b08052812f0f9c6118c2a80a7008467c895f10f6116c0294095900628245c18a0117d24c747fd8a03184e3cc465789211f96348480f82f105ee451c6f18595083e386c0e4837b2421024e08a8edb01c901fe03f8ab8811f0c442d985510d165b9c1a3407f94da000403f808580062b0203fc803140633bc34b88031406309c7988c6318524c3467c90151f960bdc8af9795259501ee40186a5140501ae18885a280bb027c906401180222a1a02bc007208e4d5201fc2f90d2e35ac7e591db0ab2111a016c323005900ee3198ca8805b11f41a3811b0071002e5498a7b05e23d9a004c5571dbd000e0718009005a34dc00140098016000c5368001005a1ad4622800900ae19ac4038a03141228045fa8921128227b45c18ab1020e2af42ab947320da15cc229803b150a00fc55d876b0d52434436b81b900d60c941ec805d153632dcbcf83db0976348c3518b59221a21fc85b8623035d01ae01682ef194900fe4fa87911b4e0bd485b80c480770024005800314da000402b866b100e280c5fa8c451562155c0838a0b136e2af429e8dab20da3ef45008caf169e00b435a82f113ea2aec3b5803f00d62a6cbcf8d2305921a8c43f803a80d7201c5018c450aae0bc44fa8abb0d5209bc5fa8a0b136e280465786b500d62acc71e82c680d70bc41648d3e80bb0c3420e80b11d163bea02bc00b000629b4000802d188a00245588ab70aae2184a228a9b10120bcc50189f515761dac91e403f8c4601ec33b403b91922cdc0558226805b038c02b800b007e00d40018a6d188a00244108807140628046318bf5124232bc02e8557005a2adc0838ab91efe42842b9806b0d2e372c5aa8457157a5e7c70a803b128d01ae001800b14da2fd4622802d0aae00ac03f84c10d2e0c5430d895505e65e3c17b97910bee0ccc1294057801600fc0018009104200d45368c4500ae2ae2030cd2323ee255202bc80714062fd4558802d0aae248450080a7156e041c54294730ae60bc434b8dcb11425e7c4a3403f81c6002c00088090006002c536803f19d607ac54d82f31f8e31140048a031fe2255201fc00b000600044308c45107a002401f8809140628245c18057275e0184a348f3301ba1e3cae589550aae333c8348aca80c320244788a032b96255202bc86102ad00fe005800314da00044308c4500123f1c030864b28d23ccc202878f007e4ebc9358a87159635dc504904f00d500fe001806128d210144308f330c963f1c0058a6d00023114004803f172a14d44048a0318c62fd40358557005a015c4aa406b8de22a1a030cfc70016000c5368001188a20f400488f100c250ec9d78b3080c33f1c0008809140628046318bf5003e00b444b8057976e0bc417b809301f1007e566801f150d00fe42f82fc807b536c5bf40338c3e062a00dc64f1ce638c4a4b400b8016038a008ca551cee2ecc8c4400b8016006c1828ca51006000c005801b006601fc00883051d5a31145018bf500ba155c55b85f70aea15cc02f845300ae374c35582252c2a252c09183f9067e1b2c41c40339006282c4db8a01195e280c4a08bf500ba0024001883d11e2002c00d801106863ab4622803d0bee15d40478a9a80230c14001800907e21074008906118f2032c1668733030a0b1449a83688037000c00586b5188a006c015876b0d5201742ab80612c66200c5018a09128227b401e85f702da32f42298cb70976329455e82ef24ca10c422585e10bce255430d803f014200cc077878f216e3e72030c003188a01742ab800b00361dac75680611006280c4a08ab70bee32f42298cb709764d14559406180164bb400dc8030036000c622805d14062aec2ab80fd1509006e0018c4500ba155c00d800b07e20c1c69c8b27100e3394504805f170647540f097e080af0c2475f88ee807b000c0058ead156d009618b80248037000c0058ead0035009634f80a2801700f40308305004a000c0058c4500d601742ab880314062fd42ba805f00ae38ac0aa88310ee62d1419d833f14fe0e0c9848ce92426049c5ce405780ae01740018c450aae01ac005803d004a200c5018bf50aea282c4db8a01195e250403083430b9e0214047c9e3156608ac33b89a30f763282042c55714062fd42ba8a0b136e28046578a9f0c3a330c3dd817b055628d202bc025156d00f655c803d000631140048ab10aae08cc542403d9572002c00183f1060e1bb464880250056311402e855700d62adc55e8a85100632f40b68a031402017c6318bf5169e475419d81b906d602142d380571286216c01c84050d2e120470a85a901be025451b835105f600f2042c30707e201740128ab70006002c0158c45157a05b402f833b06d601ac4018a0b136e14f45008caf14122e0c2ab8a85012e278c55980cd0cee0b6c099828f1ba901ae00180250037311400481068017002c03080090006533c55c8abb188a2ac440180d70d322af454d879100350186182800300120fc420e8011073d002e00194cf00162ae201ec0e10359002e0018c4500ba002c55d85570079002e55d8a9b004a)) (q (ReplayFast.packedGroup 6 0x32e0a6802314da00ac09087cb0266201c09f8081988a0204075855d0d3e032a09fc8071406309c62286b502aa054c1f58ecf00961d3c542809105e204fc2b289f4827f0bc4801887b17fa1cba099c085004629b462287cb026604fa0abc5fb159101be300806e82ab2bdc56e85fb0c3a15744038a0318b2309c4a0948f1c0a1a1c2f084f124c5054e501804315462a9c54f861d030d02c620d92268047038c0588023024229b404287cb221604fa067ca3714a6033c6b28343141228045c18be90245033e5298a85019e2aea09fc80714062ac45fa813f23a105463c286f904d61aa4776414f900a36d46158a0914020f8c5c18be91ad612420a3c29b052102c605880e2824f22c41d8871c81632b0c5368085028e02c41d0814f1562201c5048a01024e2e0c5f483430247048c55d412794022fa46168a03184e4bdc5a78a0917062a1455d954505e20afc5a190f913ea3b140938cf8828f008c0908147016103ce2a880f282471a7c7fd8122816302c4071414f8046053688581208293347456e4147802a1aa43b1942f0882593a058c80514da02c404240a386f22aca048cbbf257a33e2037c80701463392011c0e315862adc0a381491562021440381210d6a4d345368a03184e182c41483d9051a28045f48a0b136e419c0ef8bf511620e84527832106f22acc0118abb2a8a1a7c3d18e8f0121008e50589b714062fd43e5870b0046498c04984f709f635cc33a857b0c36017c0378165146e0b549438a58829305244038a03184e29b40a687610109053606d80431539049e80a81fb18b902464fa8091024e32a42ac8969056633fa0a4ca7501b20f7c5514147828e038a093ced102fa049a048ca031402309c5f48ed10121051e5618ab7024220144c4808514022fa46168abb1406309c0be8a0117d228245c1869f0f46403c3748a6d2abe3b4487c82b71d89050e0238e96812343e40be809119f104ce80c8120825721ac44f8b5e824f43e467c4123a01e34f40958d1c8243002c071411f802a024c1ba815282374e0c2d38b9504a203ea048cec90f562104421862b2d21000e00180908097000c025408b8006022a089c0031959042e001901c820f000c4e5410380065b2a080c00319c503f600188c081f7000c0f240f980064f4a07bc0032c6903d6001916a81e3000cb4240ef8006326a076c003033103ae0018b0e81cb000c0ac40e180062a5a06fc00302a1036e0018ad281b3000c57e409580062c72040c00315c501fe001840080b3000c583405380062ab2005c00b1571009e9008cc31f463262005c0031582009c04088051406014c5368c4500fe15a402c800b012a2be2005c70b14da31144028a03184e3b3c34b8c6301a6010c5008b4f14122e0c2fd80e11d2e2d24b718829114e22ac02383d9121e2b7c06c800b15261fe480481c303f6253c1a788bb0576097206cc30d105e1e3c64887df240d02060018053005629b4622802700fe15a44028a03158201666138f251d2e174c57b405380065fe4013807f158629b40018ac1100a28045f48a0917061a5c7fd8a0b136e280c6138c630f9615a406991a5010218a48f7805900a618b4887867a80b302042b48058810320145018c271da22ada02ccab7100a280c613869718c6034c8d2802112e622ac48788a7118628045a78be914122e0c3148ff319f2010c98e8ffb128224843168c67108a34f455d8a9b150a1e3c202815b04ba548402c80d901be294c040802c80b3000c0218a9b150a0c344aa80db00b2024c218883b01d503863ad860f1b69037e2b185fb0996179206cc7f918060364bda40dd8ece040a06dc5fb0ca903660e488b517ba17ac21b887a80a71a5c0298ad881af0c8c050c30f02c9009e03f85690cd629b40138085012a2af201bc41d2b7646e2005c00b0ea23e52013c0270056219c01b8f2501420bf4be840a194da3114603869718c6309c5dc8f7505a100de013886700fe29b401b800300561a5c6228ae30aba032c4044027800619ac03f8569010a009c40e809522fa2c5a04ac697100a280c6138f3118c61d445028f951892209c7d681c3027a0e3430b405380a6025c3fc809480a7201450191a5184e3cc40294027810a009c03f8ac3100a28045f48a030cd615a40508a6d0086174c54d8abb002a024c1a383550c360c4c16a884500724a1c07b40a1900a28045f48a0917061a5c7fd8a0318c6309c0698caf169e19ac2b480bd14da2a6c2e980a11d9e2aec5598de3029e18dc7f9942f2a422a14040823681a71d7441382890d7902f64028a0117d228245c18a0301660f8c57840b3984e37b434b8ffb234a378c7e19214804f2b0c0428a6d017a45f44028a0314022d3c5f48a091706224403f80d314a6000c2d591a5263a1f2c6138f310086318c0e48cb317ba1d042298a9b004e18a45af814f1fe6245ca178a8505ba260c10f823703de1064059858281a746946138f310ad2294c0e48ed71566014e34b80530129028634b855d12aa0bdc050403b8076481205ec0850cd601fc2b480bd1e4a3f1c40291711406174c52f40bd9e4a2a0453c8a4d276220145ec8c67017a280c50081f503e2318c61388b117d247644b88827174e210c1d285188197000c5018a0112aa5e7c17883d6818b1d5c3028db48187201c058ca0300862a6a055c73902021fac15e82e6814f) (ReplayFast.packedGroup 6 0x32e011802b018202f2061c5b10001010e0218a848037000400d83dc80872acc0218a36818356f400040bd8046311479280d51b6900965008caf15062a9c0128a9c812b202403eca03184e056a02ac0d32319008e0428ac30046015454d8abd145a2012011cac300aa01f4011809481331d7c637409595362aec07e814e8047008c03e805515761e8c0d2910b156d01f63e5805500461ad4385807d15362ac407e8557185636d440283e107c6280c5008c5924c62fa416c88d502c635ac08283ab00c222ca03ec98900450156561807d012a239402a409580fa025404bcabb04322af204ac059004501f6561807d012a008c17080010ec61aa422094d4812b025c011804b00fb20145008be914122e0c50188b1184e2fd404b866b012a026455d8c2d181e1e8c34f8d1d201e18ec558903b056e22e45a1972f12e61244264871c809700042a886f70d521d8c02787cf02f20f4c36c84630052076c03e8375021a00e40d5804a813320145048a0117062fa461697891575025e5618023012a039404c880514022fa4ab1878f1406309ca84874111ca403c37b809715761aa405540978002008c6518096813f00040f0962b011a03e436f980d03ad02660118059012a025e54d8ab715762ac4305814e812b02548858022812b2b0c0118095100e28045f4942d0f46262455d4095a032008a02cc6a90061014e00081e1058501161188030805f002c01740319ba60002011c08515862ae40188697100a280c5048a0118c6309c5c18be901a6008c54d8ab3024218a43378ab0804700044028a0117d21a5c5048b831ff64c745018c63184e034c50588d3234a24ec0188a9b017a008c06187471566048459b862912120f8c615813b026204dc55b95bd146e034404c80450ff216348c583b9033631f2022ccaf12761a5c4aa89c5033e451c1db86e9107e1642021c2f9013e20245018a09140225545c18b4f195e15842af8b7526da370c20481fb1676451c3748f410f4a0302018cab91586025c0188a9b0b1220145018a091402309c5c18be9169e37b4022802301962a12018c09700861624029809500b200c406d80e10d2e19ac17c8805140628044aa85570197102c17c8be9169e3c5c8bb8bef019503c630a918c81b3002c8e9854f23a1032e8d48fe0812f025c042408f82a6023a04bcab91586025c33588051406469454d80bd01863c9408180bd0cd6201450191a501861d042d9864d021e01aca179762818720145018c630d2e309c0698a011b6a209c8ec83e30c2e115c67c856b0791025e0428043100a2ae45618a03184e54243ae8a0117d228245c1809681671d7404bca9b00462ada021c0430109020600081dd03a60ba2038c751249501160b180bd11aa2a3cb7c82f908164da40228d230dcd010e54d8043158602f455c4043808600042d5857d08a656f44028a0318c601c425e91d90ea2023c58b4071800256f4047917c8063014c04a805901b20384078869705f207f44028a03140224ec5f48b4f1836210c5f7900f1d8e4da47ea803111520114373890f11ba2bcc46d83a72595010e00f8084805f17ec1b9401f95722a6c5618679156d002e18c800181c60004106802f14da311400f8085157a2a1440282f1018a280c04b8c2721fa229c00580b31561002e042801f157a0004542820d100a280c458802f14da010c5048b83184e43f41788097188a031467c890701862aec54d800b00e20202061c7910e8a4b64761894f04b102060178a6d010a007c55e8001041a20145018c2721fa28045a78a091706248454282f1012e311469180c500161ad4559855d02aa032c0288a3680e3070400f803581be046a000c0e3005e29b4000800b010a2014501804301d62a6a017c0e3158600bc10680350cd6007c5368085018605ac5428fd3156204fc40282f102be30240388080827f083400f8a851fa62ac421f815d027d00be5618085000229b4402816b018600d41a1866b17da280c61390fd14022fa450489ed00862ac497b814d005d030e01a80012216002a01ac0e3010a007c5618035018629b455e8805140628046138be921fa2a8455b8ed10c5a05640b6c7a11509030e0428a6d006a201c5008be906862b0c1ef816d10862adc01a88071406309c768816b21fa030a0b6c01f1fa505ae00f8abc809f1db402741678622085c1be4163881e48520aec80503ce280c5008c2717d22d3c0a687a11fe62cda0adce97104a18045644159a2fe2cdc8838b5e82ab07dc5018a0102be25545a7879b045e0d4a0a9c311182100be3cc884102c6253401740cb85e2032a040c8051406309c87e8a0117d228244f68080827f2fb43cc8c6702c620145018c2721fa28045f48a09170627b410792f7027e10447f08a6b010104fe09f814da1fa083c97b8b5e827f058c4a689a908561052017c02f082902063cc87a1010104ce00a83750071048631d840f108903ae99f8002819722ac4538b5f11ea026c0e785eb1105026e0fd894f06a6026c0d740c3900e28045f4917f14122e0c4f687991b5e14fcb5b862d16be32a44b182b70d4102ce300906d00c102065af888108721f5a00fc01f0002038a037c0b307c6485a025c763285e1fb2011cc27220a196200fc0e30266008c536802b003e0204403401f8266008c536802b188a04843e580cb0012030c025806f003d))) (q (q (ReplayFast.packedGroup 6 0x81424f83ef108639545138691130e03d2047c001003601bc07483b500d501be000808d00d7001c0344061a5460002025c31305d6059201fc8690001001e000801b06d6001c78e80e911ca2b0c01f804b00c209dc37c8ca303c209cc5948baf1576088c1a0810d028a0bbc0eb80091f21018600095bd01d1012e11f8ac2807f000400d803f1e3a03a404280c10b6e51843e58ab100f627ec382864500d500fe2c48085009600fc000801b009603a478e836b0df2328c0f082731652088c5d7834108a62adc0a281d7013a2ac201fcab10036518454d8ab9156e2a14401860b20fe280c50081df0c562fa45a7803e8097006c06180e8800f006c030806f065a2b0c0038ab30182021400d880314022fa41b5832d011e37fc06687cb156201ec00086f70aa217344bf804b306230b4014861b2f9d023e4018a0314022fa46078c2717ea2a6c55c8ab11bda35ac09091a52131001e0008007063501be042809f00de023c561800100360dac4018a03141228045c18be90156328c0f08abb20a25772055cbf5184e2a6c55c8ab3156237b4090972f0c51023e000823900c101be000809f00c20c1400d836b1c9201bc37c810d2baa0784b1583fd044a03bc07c814b040a33140148285091a4de2037c061158601bc047409f813e0182037c803140628245008c2717062fa454d806f1571027e00d836b00db00042df87d516f2080c0e9810905ca0902030c08500c22b0c031801f00d901c637b80aa80db2acc4018ab706f22ac200fc01b065a014400f40638002006c1968007022239548384061810a000403180e5060a006c1b5806100da0434aea962b04620ff4077814b040a01fc172815080db200c5018a091402309c5c18be918be2b0c0598ab880c7018400f800119461c1404f40618002342c00f405b8dee3a12023c60102ad008e18590708037021400d807100b6008c622883d017a2af402388f1100e280c5fa8c27128203443008ce50ae6474c1079639146e2094036806308a61d041468889114e32dc46e8061097651e41d5811c808f000401180470c9616cc7418023003601c462288051406309c05b80d180b62ac205ec001003601c402d8023188a20f4066808d017a23c44028a0317ea309c06280d115662a6c5298a8505f20552068c001188a0c141c28ab123a60f6444340c58d4a2b3a05ec00100e2011c2e6801b00b6008c622864b1d0620145018c27156202de3008ca52c7101c602d801b0046010c622405b80b6442c023405b8046311400d88051406309cbb686070c0a011c060805b153643fc67c8a03146e318c6228071157228046578a09170627b43a88c85179238a455940718b5601c455c405b80362af2023c0850002006c0118c45017a2adc2fd8047100e280c61395092c721d04354805b03c21b7422992bb1561016e05e801b0046311455b85fb016e011c4038a03184e58e435495090e8228045a78a091706037c529805b1c562004542878f04a23c4c20280fa80b717ec4038a37141626dc5008caf15662ac43dd8d60808f00040118c450bf602f400d88051406309c02397592c71011e0008023188a17ec05b801b184e250474b8bdf0e820a3466b9019100e28045058b4f195e26dc02d9105018a1d5c29e8b5f01a2157430e921b1932011c2f0843b0d4603fa068ca8929da09ea062cd9b15be2a4c6e28a44816f021400d80df017a008c6228051100a280c5008a0b184e250465789b72a121d0455b8abd0bf62f7c0629639016e2acc4f18c99022e04d486491f8816f000435485bb1002094464881bf016e076c47785a509161b62065c07b159d02f600d8023188a20145018c2701230354bb640678ce62be2021c8051406309c456976c8037006c042403390ce15442e68e3f00cd0096000830503c20ed40c1962b2baa0e0c64b80ef02963f040148e3105ca1ee42a481188037008c01581050066032c05e87cb188a20f488588090122006c0128abb0d3e010a048c023188a02444048a0317ea28046578a091706309c0048ab10c0215d455d8a53156628dc4fa94e90c5e18cc036806305fe0382048c809140628046578a091706309c0118c4500122a9c51a8a9f01a2294454e874f0c5e18cca748e3b0121032e0118c45100a280c6138abb156e2acc44f869f028500ce01180db020a02f4011880514122e0c5018941184e2fd435a802b0f96311480c95090e82032c0988a9b156218042ab85751c76474c55b8573051a2aec52984fb025653a4019812c82630004622828508a642a45584091915e0242087c001070a0c147c0808703b648a42c2846920510436a6c800080f301e40004105817a008c015810510ce442c086810f004631140048809004a163c501410f8b9a1544433889c821b00042e68551060a08c41c283d3089e1a4a082c0bd004600ac3e58c45100a280c5048a01184e25045c18caf020a043455b8ab30bf63a5c2ae861d24022a1455d89f50bc20d34387955e821b000437b830504620e144bf9831251601241ec91d317be231456441058002008c6228805140603342d881038d4a2ac2070c8af08aa2efc84140cb80f628e2012c009004a2a7a02dca8300b62a8a05ec02300563c9405e80ca81b7192c43396ba8197008c0658c4481a30a6454e40cb81fa36d205ec0cb004600ac05e800110ce15442df8b792145) (ReplayFast.packedGroup 6 0x48e239800082435754000411f85c6000208ec3cb00010466b578000822f328c00041118d9a0002087c2310001042e1cd8000821309cc000408d811a0002083c7d5000104169cb800082033a9400040ff90a2000207dcf45000103e65bc800081eb387400040f380163d6a078d62b000103be24d800081cb35f400040e1ac66000206dcb7b00010366005918c81a359bc00040c9aa1a000205fc1bd000102f694680008173325c00040b7a51e0002044c089000102ce19c8000815f0cfc00040ab86760002051c307000101ce005807281430fb4000409f866e000204cc335000102460f18000811f076c000408783c20002041c383000101ee1c2800080e30e3c00040658026001c2b780850002004c0158f25000e000c622830700c6019478e88051b6a285450185fb07b2318c57a8e17265d01960008007060e4cc448540138026021202dc0010b6e021c7c1836f08e2598a02ad1d3156101166f58000804700044018a0117d228245c1800706860f2c027801d800e0e840914019808a000200bc001071e0784139810c8027005c3e580cd00a2004c03d8001002e023400380191e3a004c0288ab1100a002c5018c27256a474c14685570c022fd45008be91282316400383a1150a02443f188a511aa007431b8b37128a0fa2009cac30002005c046800700323c744028a0117d201542a885cd0dee0c1c0098843108a1e3c30d97cf0f0a1fb40a382e705821ed4aa240138002005c0468051000e006402a8f1d100a2ac402d8ab3150a01945008fe514a6282444887cb019a10444578899122a004c11080410692008c34a838680b70c441634055802e0144003808f00020394046830700aa1d8c354803f0126016c0388f451b4650ba02ac00100320c1c01186ab0d5a29cc1979615015e42f41c890728047000437b897f30624a34014811501060c24aa44019800208c44bf83ca802f021400b87cb019a006402a802300f63c7440280fd1406280462c8db517d22ae478e8c2b12822fd43ad809180160a3400383a115622a148c68557114a23543f18139025e18dc2bc85e7048e2cda011c0012b7a008a02ac091003100ce0008385060e4d547f780b90162026200cc023002e00640308f1d100e280c613800700660104b34403380163c744038a0318c6309c00383a100822ae47928fc715623eb48bc80d301e1006603080231586200c5018c27000e0064679966907b2024c09280328033200c5018c630cd6001c08f8f2522f204f400c86131572002c79291791f8e200c5018c63184e001c1d0805480472b0c00b802301223c74066880506522ada048c7cb013a00040038dcf02de4a32011c01700c2008c03ecf1d156201f4792934d156d008e003806110062ac4011804b81462ada011c001070a0c1c7f780232cc9005e042804b0122005a03dc07b15a9024600095bd011d012e00b804b011f1f2c04e404b80020e3c003830722920f6406a8cf2802f005c042401995960064053404180020c1c049835502660b4c3694017800e01040258ac31e4a3f1c38280170b9a154425c845313f611d44018a0318c61aec7b88be480970004382838f002e4de4766802902ce024c02580f280fb001c012803f8002024c03e40258002200c5008be9000e024c18380251c3a3a24626840518a210bc421816502e61e3c01f407f8002074c1144049800e024c0928025006500fe39a82d50e5a00fc21440418092200c5018c2700823c94af840418002001c049804100fb09c46b986b1251a1d9c22e40418002001c04992a300820e3c18380251d123134628842f02d205940b982d50191012600092a31561010600092a3186a02fc558800b019a200c5018bf5184e01245728b09020e23c4080972f0eba1adc6a38619114e01049614049900628045f4802512d600ce000800701263134202841b20fe00e430d80a0804b00044018a03184e001c1ec928d01ba0a9a00dcbf5184e0362003c0010036001c019832d01d20c1404280492baa0f646528abb004a514c55e40258df20092024c0851572012403f8abd0ea201f203fc001010a012400d80331572001c0748305188a0dac4018a03184e43740488abb1e164e5c9fc407d800e01bc6224049800e00ac7928ab90002006c019800700562aec34c80e9060a0dac00f40338002006c03f809f157a023c1b5800700663c746228085156218041828cf3053201f41ec874503c6076c02483bb110a2aea04fc0070f96023c6228085013b2ac4066807a811f006c03f8f1d021e00ca03fc085000200cc29381e1156201f60008007188a180400d836b19e6200c1ec8a0306822fd4136406b84b60002019c007188a021403580331562001c015810b010a0a6462240338002006c01980070056042c78e80852662373a019c085000e3114019806b957a2ae43a8806b018201be4468c5e80d70004042806b000d00ce003802b0066001c62280851e4a22341f5406ba546014c62240639e4a014e03e8802803f00048bc930b1a85001e00f8ab1000e2af40428ac300a62acc4018daf1406280431d8639184e2fa41ac8a9a80a7006c02980631e39007e00d8053065a0214060801e80a7000400d806f01d201acaea962b029601fc14d808f06d607841828c9701f22b0c00380ed039a1bfc02986a91f8230f412484530946123482d84050282)) (q (ReplayFast.packedGroup 6 0x460128ac2801b028c04180b1024a035c01c400b9f8e3c9400383a1100645e45018c63184e22c4b3486150c26002a002c8031406309c30080051049002e06c80d304fe2c245808f7125b100162ab8601000e0e844018cf3197a280c14684fb0035000e0028c45002600441088001000e002c7e3800301d256346da8a031402318c61388b11572181c30286bd01a603cc0cb8195112e15742ed872315b9002e002801300220844003802b00162ae4000958d1406318c0748a0114122e0c6138697188a36d43038605169e000435e80d301e62d7c0cb88970aba2a1451d809b15bd002e01580a3010601fc018841d006e1abc1b1808b01763242002c0130022084400380a3001a3f1c0028083002a007c00c40059f8e15a400080e92b1a36d45018a091402318c6138b83104e04f455c8fad01a61af40798193032e225c002866b014e15740a48ae4800b0004ac68a0318c6309c0748db51f8e2adc3078ab91b6a209c09e856901a6002c35e88a701e62574002845a802b00340098011010601b47e380070146200c00f8a0116122c045f4951f1a7900360348013002e0032009c011002600540008007000603a46228db50bf62adc32585ab0ade454c01e93fc802b001c05187ff0d5e005408291528027004c034401996062c2410c8b008027004400080131f8e008455c802701d236d401185fb0031009e04180070146007a011c805140602942be40219f8e1624008856904220004010958d01d2280c6da8ab9184e209c09e8c630d7a034c7d680f31112159c0cb89548043001c7e380110146020c9c583231006007c50184bd16023dc4093401380220844000800700260024ac680e91406318c6138827157236d430386050bf6002c229857d003316ac55b4011a7363c94008802b1579005601580348023004479280150032005e4018a0914022e0c5f48caf002d00660008007002603a200ac011100a28245008b8317d232bc00a801780022b0c51b8ab300ba000400383a1158628dc55c8ab311aa4c7401d40158022001c7928013100a28045f48a091706316450180a315862ae454288d50eba00546f181290c0e30ac1ec802f156e16ac8a980810166001c05180990255005631b84131089004e051808300fe37ec10586af02460d8c08283c080233c9455e800d800e0004051804101a2037404980bd00520f4404490648013028c06e8093017a3a240164001810a0034558800100120a62000cc451586004c00680010042577c0198a531e3a28244f680471fa640aa000c007188a00440068009002a0004051807b021e047402780170032008c401917914020f6465780b30156023c07d8467064e11440c6807680472b9410c8adc80332b5410c8acc802f00040088013188a008c58b4009802a009c00680171e3a577c50189410096002404e80fd0e8a1d5c3ac8c2b00320034558404b801a009c00b95df1e3a3114019875914a62b0c023c01514062fd45008be9184e004c550804715665cbc31d855502da12d2023ca87158a3ad40af403380262af200bc00d002e001c01980eb1586027400a817e8067001c00b811d0002004c622804f00465762013c08d002d0056003801300020044019802700b6011c78e8db5100a280c613882707b222b42db80a3188a0c4400a80ad068e03b43468503022a040401480e7012202ba023c027000e004405193310215009e06680070026000400887410066005402d80cb0eae1d140108f1d100a280c4a080fd18560a345588557003100860468010802b311407683110b6e028c0568347002a1a34344811509fe149405e8101005200e4073809104c203941524011802e0044006806e802f00340088013019a4e6c065401180263114034400d8182000600980cd000201840068017008e00240088f1d2bbe02545018c271282031441487570e8a1d645588019819a339409c8021114e25cc46182af00e500460468061002e0004009880300a6280c5008a0b00ce309c4a08caf136e004200bc00d00c200046228ac3002e577c0258ab0802f3114028800700e2021c08480e0801b0184000801301be033400380191586200c5008a0b17d226dc55b8017001a032c06387cd26b90036030800d002f200c5018c27002d00360098001000e037c00c8051023a11b4639800c802f345c558400d8002004c00380df00322b0ca4e840500a2005c08e874102620034087807b237e10f41b38d552051006620e8511241203bc74a401780c2004c003812101e2043c08e808700d60f6407b91790e821d1436e8e6308ce01fc07d40118026001c1d085fb02263a5c64c8027105218742ae812f11ba0a342f084f11111000602b80011e3a030c0088047000e0e844038095156230ac5018557051a2fd42ba8573027213ec06c4001818600440238057002e004c00380a300f601e47f7800115861014059888b07b2416c987401180ae030c00b801300323c744028063141200445c195bf2cb64d32031c007002e015c00c80a901b63c740098c45158620145008be91542186c05a4057811a005e00980df000e030c00b80510236018a028c0132ec1005e0098c452ec1004e0428007002600ac00180a300ca005c78e8c450f9603344038a0302060144032400180ae0002005c00b084104c64778000825b0e24000404d809a0002095c2df0001) (q (ReplayFast.packedGroup 4 0x114003400b94022fa45048b8314062aecaa28a850d3e34747fd841300e900160028ab10006001c0058ac30002001c1d080ce8017021c37c812d0eee1e1404480c880130d0c561880514022fa45048b830039001600186a90ec6377c5584003810a00240058005188a000c000800d065a010a006c0071006280c6318c27001a209c1ec800f03720582007c0a30255003655c9757001700140158008800b0014004c00300020cb455c88091406318c6138fc71e4a001c1d08db522f2034c7d6813d01b100160348009001a002c00080070742200c0028a09140228e456a8acb1d622b145c18be9195e5d7498e805d0075002e0038041001500360048013000e024c0058167014209a407a400b95860024001804900f9002600380030012005c05180dd012602f407a8951025500260038003014600242d580f91db6002c0549153020e1ac40f6827122ea027c6ed400b800e028c81f8f0b0231002600380090006002c06a80030002068c1968007014636d4615874107b2048c9418ddb12a202fa005c00700120004051903f04163c2c1099615001e0132001c00b188a00140018ab080170034001800b156100360348003001a001c00b8041007e0044001800700820124561400d80d2000c0068013800a2ac2006c0070006024c020803f001a) (ReplayFast.packedGroup 3 0x7180850012001c0028c4500060004051800b2b1a280c5fa800d023e017c8e88ab0801b0014000800b2b1a280c6138009188a0f6402a400b800a000c07580068013001c00180a30ffe044407f8584800b0214005800500022b0c074800900060dac00380a300020cb404380b901d2043408b8fc115761014ab9400b800a0dac0018001000e0cb4074808701e2048405b80ff07b211c475e9178800b00140068097001a00144028a09170627b450188b1184e001c1d095d916222c5c3638db5104e2d7496c8f2125d60ac2004c00300b2025a002c005001a0024561800b10090026004800d8006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h100 h105 h110 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3858,Z925,Z925⟩,(R Z1531 u96 96),Z2335⟩,⟨⟨Z457,Z3320,Z457,Z457⟩,⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1777 100),Z2468⟩,⟨⟨Z592,Z3510,Z592,Z592⟩,⟨(R u57 Z1235 57),Z4148,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R u100 Z2690 100)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3703,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1400 u32 32),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2797⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3158,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z975 u52 52),Z3880,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1576,Z2385⟩,⟨⟨Z486,Z3359,Z486,Z486⟩,⟨(R u70 Z1102 70),Z4081,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1839 100),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3564,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1275,(R u7 Z1978 7),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3739,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,(R Z2218 u105 105),Z2815⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z4025,Z999,Z999⟩,(R u1 Z1659 1),Z2409⟩,⟨⟨Z519,Z3413,Z519,Z519⟩,⟨(R u71 Z1144 71),(R (R Z4100 u32 32) u96 96),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3596,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1321 u122 122),(R (R Z2033 u8 8) u36 36),Z2753⟩,⟨⟨Z852,Z3780,Z852,Z852⟩,Z1457,Z2261,(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z424,Z3293,Z424,Z424⟩,⟨Z1032,Z4044,Z1032,Z1032⟩,(R u100 Z1721 100),Z2429⟩,⟨⟨Z561,Z3469,Z561,Z561⟩,⟨Z1193,Z4129,Z1193,Z1193⟩,Z1895,(R u51 Z2606 51)⟩,⟨⟨(R u7 Z704 7),Z3642,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1370 u123 123),(R u57 Z2080 57),Z2777⟩,⟨⟨Z886,Z3820,Z886,Z886⟩,Z1490,(R Z2297 u61 61),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z947 u67 67) u115 115),Z3862,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1546,Z2340⟩,⟨⟨Z466,Z3327,Z466,Z466⟩,⟨(R u6 Z1074 6),Z4067,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1827 100),(R Z2482 u110 110)⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1251 121),Z4152,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),(R Z2695 u115 115)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3712,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1409,Z2170,Z2803⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z979,Z3884,Z979,Z979⟩,(R Z1582 u96 96),Z2389⟩,⟨⟨(R Z495 u3 3),Z3376,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1113 7),Z4086,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1843 100),(R u121 Z2519 121)⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,(R Z1293 u58 58),(R u71 Z1993 71),Z2732⟩,⟨⟨(R u65 Z826 65),Z3752,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1433,(R (R Z2222 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3237 u59 59) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,(R u65 Z1676 65),Z2413⟩,⟨⟨(R Z525 u67 67),Z3424,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1152 71),Z4115,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2573⟩,⟨⟨(R u70 Z673 70),Z3603,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1333,(R u100 Z2043 100),Z2759⟩,⟨⟨Z860,Z3786,Z860,Z860⟩,Z1465,Z2265,(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z431,Z3301,Z431,Z431⟩,⟨Z1039,Z4048,Z1039,Z1039⟩,Z1727,Z2433⟩,⟨⟨Z567,Z3479,Z567,Z567⟩,⟨(R (R Z1213 u72 72) u96 96),Z4133,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,Z1905,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1374 u123 123),Z2117,Z2783⟩,⟨⟨(R Z895 u66 66),Z3827,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1502 u32 32),(R Z2302 u61 61),Z2906⟩⟩⟩,⟨⟨⟨⟨Z141,Z3097,Z141,Z141⟩,⟨Z951,Z3868,Z951,Z951⟩,Z1552,Z2345⟩,⟨⟨(R Z472 u66 66),Z3335,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1831 100),Z2486⟩,⟨⟨Z612,Z3525,Z612,Z612⟩,⟨(R u121 Z1258 121),Z4161,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨Z792,Z3718,Z792,Z792⟩,Z1416,(R (R Z2191 u44 44) u59 59),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3199,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z984,Z4016,Z984,Z984⟩,Z1640,Z2394⟩,⟨⟨Z503,Z3384,Z503,Z503⟩,⟨(R u7 Z1122 7),(R (R Z4091 u32 32) u96 96),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1847 100),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z642 6),Z3577,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1306,(R u71 Z2000 71),Z2739⟩,⟨⟨(R u65 Z834 65),Z3758,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1449,Z2253,Z2830⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1015,Z4034,Z1015,Z1015⟩,(R Z1687 u105 105),Z2418⟩,⟨⟨(R Z550 u44 44),Z3434,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1158,Z4120,Z1158,Z1158⟩,Z1880,Z2580⟩,⟨⟨(R u7 Z688 7),Z3611,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1345 u59 59),(R u100 Z2054 100),Z2764⟩,⟨⟨Z872,Z3801,Z872,Z872⟩,(R Z1477 u125 125),(R u100 Z2269 100),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z440,(R Z3312 u96 96),Z440,Z440⟩,⟨Z1048,Z4053,Z1048,Z1048⟩,Z1736,Z2444⟩,⟨⟨Z575,Z3489,Z575,Z575⟩,⟨(R u57 Z1220 57),Z4138,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1915 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3668,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1379,Z2135,Z2787⟩,⟨⟨(R u51 Z902 51),Z3831,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1514,(R (R Z2326 u110 110) u125 125),Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3101 u122 122) u123 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z956,Z3876,Z956,Z956⟩,Z1571,Z2353⟩,⟨⟨Z478,Z3351,Z478,Z478⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1835 100),(R u57 Z2493 57)⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,⟨Z1269,Z4165,Z1269,Z1269⟩,(R u7 Z1973 7),Z2712⟩,⟨⟨(R u1 Z802 1),Z3724,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1423 u96 96),(R Z2196 u59 59),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z992,Z4021,Z992,Z992⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨Z510,Z3390,Z510,Z510⟩,⟨(R u7 Z1129 7),(R (R Z4095 u32 32) u96 96),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1851 100),Z2548⟩,⟨⟨(R u6 Z650 6),Z3589,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1317 u122 122),Z2005,(R Z2748 u125 125)⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,(R Z1453 u61 61),(R u100 Z2257 100),Z2840⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z3261 u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1025 u5 5),Z4039,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2422⟩,⟨⟨Z554,Z3443,Z554,Z554⟩,⟨Z1176,Z4124,Z1176,Z1176⟩,Z1886,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3632,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1351,(R u57 Z2072 57),Z2768⟩,⟨⟨Z878,Z3810,Z878,Z878⟩,Z1481,Z2280,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z450,(R Z3316 u96 96),Z450,Z450⟩,⟨Z1057,Z4058,Z1057,Z1057⟩,(R u51 Z1763 51),(R Z2459 u64 64)⟩,⟨⟨Z579,Z3500,Z579,Z579⟩,⟨(R u57 Z1229 57),Z4143,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1923 6),Z2686⟩,⟨⟨Z735,Z3690,Z735,Z735⟩,Z1389,(R Z2142 u58 58),Z2792⟩,⟨⟨(R u51 Z911 51),Z3839,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1526,Z2331,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3859,Z926,Z926⟩,(R Z1533 u96 96),Z2336⟩,⟨⟨Z459,Z3321,Z459,Z459⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,Z2469⟩,⟨⟨Z596,Z3512,Z596,Z596⟩,⟨Z1237,Z4149,Z1237,Z1237⟩,(R u70 Z1941 70),Z2691⟩,⟨⟨Z766,Z3707,Z766,Z766⟩,Z1403,(R (R Z2167 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3178,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u52 52),Z3881,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1578,Z2386⟩,⟨⟨Z487,Z3372,Z487,Z487⟩,⟨(R u70 Z1103 70),Z4082,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1840 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z630 u69 69),Z3566,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1277,Z1979,(R Z2725 u61 61)⟩,⟨⟨Z814,Z3746,Z814,Z814⟩,Z1429,(R (R Z2219 u105 105) u123 123),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,Z1661,Z2410⟩,⟨⟨(R Z521 u67 67),Z3415,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1146 71),(R (R Z4101 u32 32) u96 96),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,Z2568⟩,⟨⟨(R u70 Z664 70),Z3598,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1322,(R (R Z2034 u8 8) u36 36),Z2754⟩,⟨⟨Z854,Z3782,Z854,Z854⟩,Z1459,Z2262,(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z425,Z3295,Z425,Z425⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,(R u100 Z1722 100),Z2430⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,⟨Z1196,Z4130,Z1196,Z1196⟩,(R Z1900 u69 69),(R u51 Z2607 51)⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2780⟩,⟨⟨Z889,Z3823,Z889,Z889⟩,Z1491,(R Z2299 u61 61),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z948 u67 67) u115 115),Z3863,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1547,Z2341⟩,⟨⟨(R Z468 u66 66),Z3328,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1076 6),Z4068,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1828 100),(R Z2483 u110 110)⟩,⟨⟨(R Z604 u5 5),Z3521,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u121 Z1252 121),Z4158,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1952 u110 110),Z2700⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3713,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1410,Z2181,Z2804⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3182 u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3885,Z980,Z980⟩,(R Z1583 u96 96),Z2390⟩,⟨⟨(R Z496 u3 3),Z3378,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1116 7),Z4087,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1844 100),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2733⟩,⟨⟨(R u65 Z828 65),Z3754,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1434,Z2250,Z2821⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3245,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,(R u65 Z1679 65),Z2414⟩,⟨⟨(R Z526 u67 67),Z3425,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),Z2574⟩,⟨⟨(R u70 Z676 70),Z3606,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1334,Z2045,Z2760⟩,⟨⟨Z863,Z3787,Z863,Z863⟩,Z1466,(R u100 Z2266 100),Z2859⟩⟩,⟨⟨⟨Z433,Z3302,Z433,Z433⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,(R u100 Z1730 100),Z2435⟩,⟨⟨Z569,Z3483,Z569,Z569⟩,⟨(R (R Z1214 u72 72) u96 96),Z4135,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u6 Z1909 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1375,Z2122,Z2784⟩,⟨⟨(R Z896 u66 66),Z3828,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1505 u32 32),Z2317,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3098,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z952,Z3873,Z952,Z952⟩,Z1553,Z2346⟩,⟨⟨(R Z473 u66 66),Z3337,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1832 100),(R Z2487 u110 110)⟩,⟨⟨Z613,Z3534,Z613,Z613⟩,⟨(R u121 Z1260 121),Z4162,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1967 7),Z2706⟩,⟨⟨(R u1 Z795 1),Z3719,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1417,(R (R Z2193 u44 44) u59 59),Z2808⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z4017,Z986,Z986⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z504,Z3385,Z504,Z504⟩,⟨(R u7 Z1124 7),(R (R Z4092 u32 32) u96 96),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1848 100),(R Z2537 u115 115)⟩,⟨⟨(R u6 Z644 6),Z3578,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1307,(R u71 Z2002 71),Z2742⟩,⟨⟨(R u65 Z835 65),Z3759,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1450 u61 61),(R u100 Z2254 100),Z2834⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3258 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1017,(R (R Z4035 u32 32) u96 96),Z1017,Z1017⟩,Z1693,Z2419⟩,⟨⟨(R Z551 u44 44),Z3437,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,Z1881,Z2583⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1346 u59 59),(R Z2061 u72 72),Z2765⟩,⟨⟨Z873,Z3803,Z873,Z873⟩,(R Z1478 u125 125),Z2272,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3313 u96 96),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1051 u69 69),Z4054,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1744 u66 66),Z2450⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1383,(R (R Z2138 u44 44) u58 58),Z2788⟩,⟨⟨Z903,Z3833,Z903,Z903⟩,Z1516,(R (R (R Z2327 u105 105) u110 110) u125 125),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3102 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z962,Z3877,Z962,Z962⟩,Z1572,Z2382⟩,⟨⟨Z480,Z3352,Z480,Z480⟩,⟨(R u70 Z1097 70),(R (R Z4077 u32 32) u96 96),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1836 100),(R u57 Z2496 57)⟩,⟨⟨Z622,Z3551,Z622,Z622⟩,⟨Z1271,Z4166,Z1271,Z1271⟩,(R u7 Z1974 7),Z2713⟩,⟨⟨(R u1 Z804 1),Z3733,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1424 u96 96),Z2203,(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z368,(R (R Z3210 u110 110) u122 122),Z368,Z368⟩,⟨Z995,Z4022,Z995,Z995⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨Z512,Z3403,Z512,Z512⟩,⟨(R u7 Z1130 7),(R (R Z4097 u32 32) u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3591,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1318 u122 122),Z2011,(R Z2750 u125 125)⟩,⟨⟨Z847,Z3775,Z847,Z847⟩,(R Z1454 u61 61),(R u100 Z2258 100),Z2841⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3263 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1027 u5 5),Z4040,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1715 u2 2) u36 36),Z2424⟩,⟨⟨Z556,Z3445,Z556,Z556⟩,⟨(R (R Z1184 u8 8) u32 32),Z4125,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1889,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1354,(R u57 Z2074 57),Z2770⟩,⟨⟨Z880,Z3816,Z880,Z880⟩,Z1486,Z2281,Z2887⟩⟩,⟨⟨⟨Z451,Z3317,Z451,Z451⟩,⟨(R u6 Z1060 6),Z4059,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1768 u3 3) u36 36),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,⟨(R u57 Z1231 57),Z4144,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1924 6),(R u100 Z2687 100)⟩,⟨⟨Z739,Z3691,Z739,Z739⟩,Z1390,(R (R Z2143 u44 44) u58 58),Z2793⟩,⟨⟨(R u51 Z913 51),Z3840,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1528 u96 96),Z2332,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z3860,Z929,Z929⟩,Z1534,Z2337⟩,⟨⟨Z460,Z3323,Z460,Z460⟩,⟨(R u6 Z1071 6),(R (R Z4064 u32 32) u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1798 u67 67) u115 115),Z2471⟩,⟨⟨Z599,Z3515,Z599,Z599⟩,⟨(R u121 Z1246 121),Z4150,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1944 70),(R u100 Z2692 100)⟩,⟨⟨Z772,Z3708,Z772,Z772⟩,Z1404,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u52 52),Z3882,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1579,Z2387⟩,⟨⟨Z490,Z3373,Z490,Z490⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,(R u100 Z1841 100),(R u57 Z2505 57)⟩,⟨⟨(R Z631 u69 69),Z3568,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1291 u58 58),(R u71 Z1988 71),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3749,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1430,(R (R Z2220 u105 105) u123 123),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z4028,Z1001,Z1001⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨(R Z522 u67 67),Z3417,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2570⟩,⟨⟨(R u70 Z667 70),Z3599,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1325,(R u100 Z2038 100),Z2755⟩,⟨⟨Z856,Z3783,Z856,Z856⟩,Z1460,(R u100 Z2263 100),(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z427,Z3296,Z427,Z427⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,Z1724,Z2431⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,⟨Z1202,Z4131,Z1202,Z1202⟩,(R Z1901 u69 69),(R u51 Z2610 51)⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2781⟩,⟨⟨(R Z892 u66 66),Z3825,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,(R Z2300 u61 61),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3095,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z949 u67 67) u115 115),Z3864,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1549,Z2342⟩,⟨⟨(R Z469 u66 66),Z3331,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1077 6),Z4069,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1829 100),(R Z2484 u110 110)⟩,⟨⟨Z607,Z3522,Z607,Z607⟩,⟨(R u121 Z1255 121),Z4159,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1958,Z2701⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3715,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1411,Z2185,Z2805⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3183 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3886,Z981,Z981⟩,(R Z1584 u96 96),Z2392⟩,⟨⟨(R Z500 u3 3),Z3380,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1118 7),Z4088,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1845 100),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1295 u58 58),(R u71 Z1997 71),Z2736⟩,⟨⟨(R u65 Z830 65),Z3756,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1439,(R u100 Z2251 100),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3246,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1008,Z4032,Z1008,Z1008⟩,(R u65 Z1682 65),Z2415⟩,⟨⟨Z527,Z3427,Z527,Z527⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2577⟩,⟨⟨(R Z682 u110 110),Z3608,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1336,(R u100 Z2048 100),Z2761⟩,⟨⟨(R Z866 u2 2),Z3789,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1468,(R u100 Z2267 100),Z2862⟩⟩,⟨⟨⟨Z434,Z3304,Z434,Z434⟩,⟨Z1043,(R (R Z4050 u32 32) u96 96),Z1043,Z1043⟩,(R u100 Z1731 100),Z2437⟩,⟨⟨Z570,Z3486,Z570,Z570⟩,⟨(R (R Z1215 u72 72) u96 96),Z4136,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u6 Z1912 6),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1377,Z2124,Z2785⟩,⟨⟨(R Z897 u66 66),Z3829,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1512,(R (R (R Z2323 u105 105) u110 110) u125 125),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R Z3099 u122 122) u123 123),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z953,Z3874,Z953,Z953⟩,(R Z1555 u32 32),Z2348⟩,⟨⟨Z474,Z3339,Z474,Z474⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1833 100),Z2488⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨(R u121 Z1261 121),Z4163,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1968 7),Z2707⟩,⟨⟨(R u1 Z798 1),Z3721,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,(R (R Z2194 u44 44) u59 59),Z2809⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3206 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z988,Z4018,Z988,Z988⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z506,Z3386,Z506,Z506⟩,⟨(R u7 Z1126 7),(R (R Z4093 u32 32) u96 96),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1849 100),Z2541⟩,⟨⟨(R u6 Z647 6),Z3579,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1309,(R u71 Z2003 71),Z2745⟩,⟨⟨(R u65 Z837 65),Z3760,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1451 u61 61),Z2255,Z2835⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3259 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1019,Z4037,Z1019,Z1019⟩,Z1698,Z2420⟩,⟨⟨(R Z552 u44 44),Z3439,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1164,Z4122,Z1164,Z1164⟩,Z1883,Z2586⟩,⟨⟨(R u7 Z694 7),Z3620,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1347 u59 59),(R u57 Z2067 57),Z2766⟩,⟨⟨Z875,Z3805,Z875,Z875⟩,(R Z1479 u125 125),Z2276,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3314 u96 96),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1053 u69 69),Z4055,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,⟨(R u57 Z1225 57),Z4140,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨(R u71 Z730 71),Z3684,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1384,(R (R Z2140 u44 44) u58 58),Z2790⟩,⟨⟨(R u51 Z905 51),Z3835,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1517,(R (R Z2328 u105 105) u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z3103 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3878,Z972,Z972⟩,Z1573,Z2383⟩,⟨⟨Z481,Z3353,Z481,Z481⟩,⟨(R u70 Z1099 70),Z4079,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1837 100),(R u57 Z2497 57)⟩,⟨⟨Z625,Z3560,Z625,Z625⟩,⟨Z1272,Z4167,Z1272,Z1272⟩,(R u7 Z1976 7),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3735,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1426 u96 96),Z2214,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z997,Z4023,Z997,Z997⟩,(R u1 Z1655 1),Z2404⟩,⟨⟨Z513,Z3410,Z513,Z513⟩,⟨(R u71 Z1139 71),(R (R Z4098 u32 32) u96 96),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1857,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3593,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1319 u122 122),Z2019,(R Z2751 u125 125)⟩,⟨⟨Z849,Z3776,Z849,Z849⟩,Z1455,Z2259,Z2846⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3291,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1028 u5 5),Z4041,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1716 u2 2) u36 36),Z2425⟩,⟨⟨Z557,Z3446,Z557,Z557⟩,⟨(R (R Z1187 u8 8) u32 32),Z4127,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1890,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1360,(R u57 Z2076 57),Z2771⟩,⟨⟨Z882,Z3817,Z882,Z882⟩,Z1487,Z2283,Z2890⟩⟩,⟨⟨⟨Z453,Z3318,Z453,Z453⟩,⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1773 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z586,Z3505,Z586,Z586⟩,⟨(R u57 Z1232 57),Z4145,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨Z746,Z3696,Z746,Z746⟩,Z1391,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2794⟩,⟨⟨(R u51 Z916 51),Z3841,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1529 u96 96),Z2333,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z935,Z3861,Z935,Z935⟩,Z1545,Z2339⟩,⟨⟨Z463,Z3325,Z463,Z463⟩,⟨(R u6 Z1073 6),Z4066,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1826 100),Z2481⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1249 121),Z4151,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),(R u100 Z2693 100)⟩,⟨⟨Z778,Z3710,Z778,Z778⟩,Z1405,(R (R Z2169 u110 110) u122 122),Z2802⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3883,Z978,Z978⟩,(R Z1581 u96 96),Z2388⟩,⟨⟨Z493,Z3375,Z493,Z493⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,(R u100 Z1842 100),(R u57 Z2506 57)⟩,⟨⟨(R Z632 u69 69),Z3569,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1292 u58 58),(R u71 Z1991 71),Z2729⟩,⟨⟨(R u65 Z824 65),Z3750,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1431,(R Z2221 u123 123),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3236 u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R Z524 u67 67),Z3422,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1150 71),Z4114,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2571⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1327,(R u100 Z2042 100),Z2758⟩,⟨⟨Z858,Z3784,Z858,Z858⟩,Z1462,(R u100 Z2264 100),(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z428,Z3298,Z428,Z428⟩,⟨Z1037,Z4047,Z1037,Z1037⟩,Z1725,Z2432⟩,⟨⟨Z565,Z3477,Z565,Z565⟩,⟨(R (R Z1210 u72 72) u96 96),Z4132,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R Z1902 u69 69),(R u51 Z2613 51)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1373 u123 123),Z2086,Z2782⟩,⟨⟨(R Z894 u66 66),Z3826,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,(R Z2301 u61 61),Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3096,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z950 u67 67) u115 115),Z3866,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1550,Z2343⟩,⟨⟨(R Z471 u66 66),Z3333,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1079,Z4070,Z1079,Z1079⟩,(R u100 Z1830 100),(R Z2485 u110 110)⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,⟨(R u121 Z1257 121),Z4160,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1962 7),Z2703⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3716,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1415,Z2188,Z2806⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3184 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z982,Z4015,Z982,Z982⟩,(R Z1585 u96 96),Z2393⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,⟨(R u7 Z1120 7),Z4089,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1846 100),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1297,(R u71 Z1999 71),Z2738⟩,⟨⟨(R u65 Z832 65),Z3757,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1440,Z2252,(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z391,Z3247,Z391,Z391⟩,⟨Z1013,Z4033,Z1013,Z1013⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨Z528,Z3430,Z528,Z528⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2579⟩,⟨⟨Z686,Z3610,Z686,Z686⟩,(R Z1344 u59 59),(R u100 Z2049 100),Z2762⟩,⟨⟨(R Z868 u2 2),Z3792,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1476 u125 125),Z2268,Z2863⟩⟩,⟨⟨⟨Z437,Z3307,Z437,Z437⟩,⟨Z1045,Z4052,Z1045,Z1045⟩,(R u100 Z1733 100),Z2439⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,⟨Z1216,Z4137,Z1216,Z1216⟩,(R u6 Z1914 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1378,Z2126,Z2786⟩,⟨⟨Z898,Z3830,Z898,Z898⟩,Z1513,(R (R (R Z2325 u105 105) u110 110) u125 125),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R Z3100 u122 122) u123 123),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z954,Z3875,Z954,Z954⟩,(R Z1558 u32 32),Z2351⟩,⟨⟨Z477,Z3341,Z477,Z477⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1834 100),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,⟨Z1263,Z4164,Z1263,Z1263⟩,(R u7 Z1971 7),Z2710⟩,⟨⟨(R u1 Z800 1),Z3722,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1422 u96 96),(R (R Z2195 u44 44) u59 59),Z2810⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,(R (R Z4019 u32 32) u96 96),Z991,Z991⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨Z507,Z3388,Z507,Z507⟩,⟨(R u7 Z1127 7),(R (R Z4094 u32 32) u96 96),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1850 100),Z2547⟩,⟨⟨(R u6 Z648 6),Z3583,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1312,(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨Z840,Z3762,Z840,Z840⟩,(R Z1452 u61 61),Z2256,Z2836⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3260 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z4038,Z1022,Z1022⟩,Z1701,Z2421⟩,⟨⟨(R Z553 u44 44),Z3441,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1170,Z4123,Z1170,Z1170⟩,Z1884,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3629,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1348 u59 59),(R u57 Z2070 57),Z2767⟩,⟨⟨Z876,Z3806,Z876,Z876⟩,(R Z1480 u125 125),Z2278,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z448,(R Z3315 u96 96),Z448,Z448⟩,⟨(R Z1055 u69 69),Z4056,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u51 Z1760 51),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z578,Z3496,Z578,Z578⟩,⟨(R u57 Z1226 57),Z4142,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z732 71),Z3689,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1385,(R (R Z2141 u44 44) u58 58),Z2791⟩,⟨⟨(R u51 Z907 51),Z3837,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1525,Z2330,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z3104 u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u52 52),Z3879,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1575,Z2384⟩,⟨⟨Z484,Z3357,Z484,Z484⟩,⟨(R u70 Z1100 70),Z4080,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1838 100),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z627 u69 69),Z3563,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1274,(R u7 Z1977 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3737,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1427 u96 96),(R (R Z2217 u105 105) u123 123),Z2814⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3231,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z4024,Z998,Z998⟩,(R u1 Z1656 1),Z2406⟩,⟨⟨Z516,Z3412,Z516,Z516⟩,⟨(R u71 Z1142 71),(R (R Z4099 u32 32) u96 96),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z656,Z3595,Z656,Z656⟩,(R Z1320 u122 122),Z2025,(R Z2752 u125 125)⟩,⟨⟨Z850,Z3778,Z850,Z850⟩,Z1456,(R u100 Z2260 100),Z2847⟩⟩,⟨⟨⟨Z421,Z3292,Z421,Z421⟩,⟨Z1031,Z4043,Z1031,Z1031⟩,(R u100 Z1720 100),Z2427⟩,⟨⟨Z559,Z3456,Z559,Z559⟩,⟨Z1190,Z4128,Z1190,Z1190⟩,Z1892,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1362,(R u57 Z2078 57),Z2776⟩,⟨⟨Z884,Z3818,Z884,Z884⟩,Z1488,Z2294,Z2896⟩⟩,⟨⟨⟨Z454,Z3319,Z454,Z454⟩,⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1774 100),Z2467⟩,⟨⟨Z590,Z3509,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4146,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),(R u100 Z2689 100)⟩,⟨⟨Z752,Z3697,Z752,Z752⟩,Z1395,(R (R Z2165 u105 105) u110 110),Z2796⟩,⟨⟨(R Z919 u3 3),Z3854,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1530 u96 96),Z2334,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
