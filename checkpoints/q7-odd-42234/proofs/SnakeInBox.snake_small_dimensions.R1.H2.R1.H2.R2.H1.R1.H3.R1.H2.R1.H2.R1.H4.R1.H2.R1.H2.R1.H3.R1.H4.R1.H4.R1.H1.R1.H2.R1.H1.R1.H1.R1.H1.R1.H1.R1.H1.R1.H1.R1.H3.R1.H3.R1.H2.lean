import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136905775456473) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 128654135607336) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 122610379350171)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 136355146301546) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 123710025195679)) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (lf 1369121227842879504) (lf 6241755211) (lf 128108474425541)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 14698569923) (lf 16980484331))) (node (node (node (lf 1597603) (lf 139104127525053) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 12482838586) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 53332555816989)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (lf 1053937981860438178) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 252215324504653832) (lf 1187845) (lf 252215324504653832) (lf 252215324504653832)) (lf 483379) (lf 15906480325) (lf 7382777926)) (node (node (lf 4228112411) (lf 10201735192) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 121510330671253) (lf 1957999))) (node (node (node (lf 1122439) (lf 140204310388927) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 16913006716) (lf 2751782947) (lf 2751782947)) (lf 9371810785588751483038) (lf 139103322218715)) (node (node (lf 12013707411) (lf 3178813) (lf 12013707411) (lf 12013707411)) (lf 15906218155) (lf 113263053914246) (lf 8302034753247350751392)) (node (node (lf 7969822186296669536392) (lf 14228168788) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 14966989007) (lf 61030076801099)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 1108007568621060294) (lf 1144045712696787118))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 252227970163589128) (lf 139652204838996) (lf 252227970163589128) (lf 252227970163589128)) (lf 869299194305052832) (lf 9298167940976811344028)) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 12175328519692063703115) (lf 15369789635)) (node (node (lf 102815008776339) (lf 1187847) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 15101206733) (lf 1071986469458690218)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 1117015867454554264) (lf 129757943038128)))) (node (node (node (node (lf 286739) (lf 136905708339384) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 102266661453876) (lf 24741763391523) (lf 24741763391523)) (lf 139101174472861) (lf 122610245066907)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 139654620758136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 10256524826167014998022) (lf 3162479) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11879702697) (lf 7315529805) (lf 125909316706469)) (node (node (lf 12684894365) (lf 15033491552) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 51132995624981) (lf 130307900350669))) (node (node (node (lf 172037) (lf 139104060407996) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 68725718605901)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 125908377182403) (lf 576514084926259232)) (node (node (lf 101715094462613) (lf 10201636888) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 5436465227) (lf 60479716769830)) (node (node (lf 6375858207) (lf 12080783412) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 972894631594852500) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 140204243271870) (lf 40134926082057) (lf 40134926082057)) (node (lf 335911) (lf 15033172040) (lf 335911) (lf 335911)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 12013756563) (lf 3211583) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 44535120437257) (lf 1013430876934635680)) (node (node (lf 32437539397651) (lf 15033475168) (lf 32437539397651) (lf 32437539397651)) (lf 270245118056103956) (lf 16040714443) (lf 495455339819909162)) (node (node (lf 10625756950164884652048) (lf 15704662122) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911276715) (lf 1108007568620961942) (lf 16040927441))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 1826911)) (node (node (lf 117108257235091) (lf 3244369) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 129206375243971) (lf 1053967672365564066)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276247) (lf 5704933443) (lf 1941613)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 52233044189211) (lf 6577340466)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 999920078253867162)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 55530236715075) (lf 14967070879)) (node (node (lf 711652314142883974) (lf 3342703) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953460909) (lf 14027432139) (lf 1062977070778040516)) (node (node (lf 14832607389) (lf 15704580202) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 50583239802900) (lf 16980484325))) (node (node (node (lf 1220741) (lf 70927023726655) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117051) (lf 53332555767837)) (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 1026937276495052932) (lf 123710025179345)) (node (node (lf 119309428007063) (lf 12080685108) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 6375989323) (lf 16712016041)) (node (node (lf 14966595743) (lf 1573009) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 16577716441) (lf 13503584176538449985582))) (node (node (node (lf 756683911430455428) (lf 70927023841401) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92370185240710) (lf 16912449608) (lf 92370185240710) (lf 92370185240710)) (lf 106115691323553) (lf 139103322218709)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 43985364615176) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 15704563818) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 8781650092566125297862) (lf 130307900334283)) (node (node (lf 106113677893785) (lf 16912621692) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844221098) (lf 14564368537) (lf 15906709681))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 128657893703776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3277139) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 129207314800843) (lf 55531981545509)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 34088618967062) (lf 12470404363979179180050) (lf 68726792478797)) (node (node (lf 6644129827) (lf 98967321215016) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 50033349713947) (lf 1859795)))) (node (node (node (node (lf 1335431) (lf 70377133670492) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 1810525)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (lf 129204361715875) (lf 55530505183301) (lf 17114587295)) (node (node (lf 18143619768329) (lf 1105925) (lf 18143619768329) (lf 18143619768329)) (lf 434227) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 16912539772) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 121510599237843) (lf 16980484269))) (node (node (node (lf 73735) (lf 70377267904574) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 15033958496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3178801) (lf 5570256915) (lf 5570256915)) (lf 7315365933) (lf 4899528771) (lf 123709890961569)) (node (node (lf 119309428007061) (lf 1572997) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 7449862223) (lf 61030211084331)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 16577716423) (lf 17114718415))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 125358553464916) (lf 22542605918217) (lf 22542605918217)) (lf 106115288670369) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 58829979639883) (lf 811043)) (node (node (lf 120407194837147) (lf 16912523388) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 12396576851988690042896) (lf 131407411962027)) (node (node (lf 7084274890716363292816) (lf 98966247473176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855786745484361882) (lf 136904298930389) (lf 130857723297968))) (node (node (node (lf 253959) (lf 3326221) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 3615931174303144902723) (lf 12913153249393756454942)) (node (node (lf 6641530511650192507012) (lf 3293535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 1053962173398221003) (lf 55531914428452)) (node (node (lf 4093878293) (lf 1572999) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 14295916691) (lf 13429720636300764741676)) (node (node (lf 15235063971) (lf 116559507521576) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 414381199000682522) (lf 17114800375))))) (node (node (node (node (node (lf 548869) (lf 136905775456441) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 136350717116456) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 121510733439179)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 138554169589866) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 15101321423)) (node (node (lf 1677910035) (lf 3244397) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 7315497035) (lf 128108474425509)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 14698569875) (lf 15906726093))) (node (node (node (lf 873787397950718084) (lf 16980476124) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 116560715481146) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 51133398294605)) (node (node (lf 1319057) (lf 3244321) (lf 1319057) (lf 1319057)) (lf 1053944579064430763) (lf 97926681115943859833552900) (lf 53332555735073)) (node (node (lf 252219172996694024) (lf 1089553) (lf 252219172996694024) (lf 252219172996694024)) (lf 417827) (lf 15906611405) (lf 7382777894)) (node (node (lf 6375596059) (lf 11274616849) (lf 6375596059) (lf 6375596059)) (lf 864792845361676440) (lf 990910679573217476) (lf 8523735147))) (node (node (node (lf 1237127) (lf 140204310257855) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 17047224446) (lf 2751782947) (lf 2751782947)) (lf 1144019871287591070) (lf 123709890977949)) (node (node (lf 14161191059) (lf 3195197) (lf 14161191059) (lf 14161191059)) (lf 11879686309) (lf 44535120453701) (lf 1013431976714764448)) (node (node (lf 7969822190145161576584) (lf 14630469637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986916) (lf 16040730831) (lf 61030076801067)) (node (node (lf 53328528793625) (lf 15301640209) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648939) (lf 999917878626533526) (lf 16040960233))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 252227970163572744) (lf 123159932829786) (lf 252227970163572744) (lf 252227970163572744)) (lf 869299194036617376) (lf 9298167940976811278492)) (node (node (lf 83418980840616371454885892) (lf 3342667) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468967) (lf 120410416455883) (lf 15369789603)) (node (node (lf 120407194820755) (lf 1105937) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 1008921229322190992) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 1794139) (lf 811091)))) (node (node (node (node (lf 548883) (lf 136905708208312) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 12886376500) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 122610245001371)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 139654889193596) (lf 96218878664867) (lf 96218878664867)) (lf 8338874188302428700867) (lf 140202833862815)) (node (node (lf 10268893331) (lf 3244399) (lf 10268893331) (lf 10268893331)) (lf 12953460911) (lf 6241755205) (lf 130307766132933)) (node (node (lf 14832378013) (lf 15301640199) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 46734814781461) (lf 130307900350637))) (node (node (node (lf 303109) (lf 139104060407996) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 128655343566906) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832476190) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 125908377247941) (lf 576514084792041504)) (node (node (lf 119307280507029) (lf 11274616837) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 5436465223) (lf 16712016101)) (node (node (lf 10805829787) (lf 12482723857) (lf 10805829787) (lf 10805829787)) (lf 1116998273120665752) (lf 990909030104334484) (lf 69826438324271))) (node (node (node (lf 79790579942186610048679940) (lf 140204243140798) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 319523) (lf 15301640264) (lf 319523) (lf 319523)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 7748434236364146507923) (lf 3309887) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 43985364631620) (lf 1859683)) (node (node (lf 50031738724379) (lf 15301640197) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524872212) (lf 14966972615) (lf 486447590205374506)) (node (node (lf 106113677910169) (lf 16643981329) (lf 106113677910169) (lf 106113677910169)) (lf 105015911276699) (lf 1108007568218308758) (lf 16040927409))) (node (node (node (lf 1417373) (lf 3178761) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 138553095848026) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 99516339626131) (lf 3342673) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 129207314784459) (lf 1876069)) (node (node (lf 981871590655615122) (lf 11274616839) (lf 981871590655615122) (lf 981871590655615122)) (lf 3422871575) (lf 5704933395) (lf 68726792478821)) (node (node (lf 2886000675) (lf 136349643374616) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 51133398278219) (lf 2023651)))) (node (node (node (node (lf 1335429) (lf 70926889492573) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 123157382692916) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 12953460905) (lf 13758980293) (lf 1062977070778040484)) (node (node (lf 8117414157133615939732) (lf 16643981319) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 46734747664404) (lf 15906676941))) (node (node (node (lf 1351813) (lf 70927023595583) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 1572936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 68725987057741)) (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 8412670172895966150788) (lf 123710025179297)) (node (node (lf 88520954912905) (lf 12482723845) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 7449731147) (lf 136355080077480)) (node (node (lf 10671579287) (lf 589841) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 14967054487) (lf 17114718443))) (node (node (node (lf 237585) (lf 70927023841377) (lf 237585) (lf 237585)) (node (lf 95668787273862) (lf 17046683720) (lf 95668787273862) (lf 95668787273862)) (lf 106115557171377) (lf 123709890928797)) (node (node (lf 46731190509587) (lf 3227973) (lf 46731190509587) (lf 46731190509587)) (lf 3288719403) (lf 1663051) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 16643981317) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 1712209) (lf 130307900334251)) (node (node (lf 123705863938201) (lf 17046683665) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221082) (lf 16711950553) (lf 15906513073))) (node (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 136354475212896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3342675) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 4093878299) (lf 12482723847) (lf 4093878299) (lf 4093878299)) (lf 30789681332246) (lf 1745107) (lf 68726792478765)) (node (node (lf 3615787041520735256611) (lf 102265856147496) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187741) (lf 423388948615282762) (lf 1859763)))) (node (node (node (node (lf 1597575) (lf 70377133670460) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 138550545711156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 53332555817045)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (lf 129205167055019) (lf 55531042054213) (lf 9371954918371161129118)) (node (node (lf 31338296188951) (lf 1089543) (lf 31338296188951) (lf 31338296188951)) (lf 3959857203) (lf 14832771277) (lf 7449894951)) (node (node (lf 4228128799) (lf 17046683655) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 121510599237829) (lf 139104127590605))) (node (node (node (lf 188423) (lf 70377267773502) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 15302393956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 864796144299262110) (lf 105180088500219139439820828)) (node (node (lf 3025491222364862709779) (lf 3211569) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686315) (lf 5302198343) (lf 123709890896033)) (node (node (lf 6789122479188201341064) (lf 589829) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 4058707078566841499718) (lf 59930565173323)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 14966907031) (lf 17114718383))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 2066251531580122365960) (lf 128657088397396) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (lf 3154468903) (lf 58829979607107) (lf 7181459523)) (node (node (lf 102814874558611) (lf 17046683653) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 12396644407632502292496) (lf 131407411765419)) (node (node (lf 8264866511433774596240) (lf 102264782405656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 123709622493337) (lf 1071986469257216176))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 15101321435)) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 1053962173398212802) (lf 486444291670442020)) (node (node (lf 6241361941) (lf 589831) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 1794259) (lf 13429788191944845393964)) (node (node (lf 11476983971) (lf 119858042454056) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 423388398255423514) (lf 2040055))))) (node (node (node (node (node (lf 155655) (lf 136904835801273) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 138549740404776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 121510733373595)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 139653681234026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 17114603743)) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (lf 11879702701) (lf 5436448837) (lf 130307497681093)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 8120639513) (lf 1744981) (lf 15906726061))) (node (node (node (lf 1089541) (lf 16980476092) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 68725718605909)) (node (node (lf 1450129) (lf 3277089) (lf 1450129) (lf 1450129)) (lf 1053944578930204834) (lf 117111747289283) (lf 576514084926357584)) (node (node (lf 252219172996677640) (lf 1187973) (lf 252219172996677640) (lf 252219172996677640)) (lf 417811) (lf 8707854109071898132676) (lf 6577242150)) (node (node (lf 4228112407) (lf 11275477032) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764072) (lf 8117540287063797563540) (lf 7449960527))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 14227767368) (lf 3154452519) (lf 3154452519)) (lf 1144019321196232862) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 40136939708425) (lf 1013431976714698912)) (node (node (lf 7969822190145161560200) (lf 14630821978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986900) (lf 13893198023) (lf 495455339820105802)) (node (node (lf 53328528777241) (lf 15302008932) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 1108007568621060246) (lf 16040960209))) (node (node (node (lf 1286277) (lf 3293443) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 125358956118106) (lf 128105521160359) (lf 128105521160359)) (lf 869298094524989600) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3178833) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 129206509478091) (lf 15772442819)) (node (node (lf 120409073901723) (lf 1187975) (lf 120409073901723) (lf 120409073901723)) (lf 4228325415) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 52233044189267) (lf 811059)))) (node (node (node (node (lf 548899) (lf 1121531562716496056) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 12080185396) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 120410684874907)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (lf 102816082665643) (lf 1613893) (lf 14967070927)) (node (node (lf 10671562903) (lf 3285391) (lf 10671562903) (lf 10671562903)) (lf 106114751766697) (lf 7315497029) (lf 130307766132901)) (node (node (lf 12684861589) (lf 15301927012) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 51132995510293) (lf 139104127639757))) (node (node (node (lf 565253) (lf 139104060407996) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 136351925076026) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 53332555767885)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (lf 4094009387) (lf 954875284410613892) (lf 123710025212113)) (node (node (lf 101715631349911) (lf 11275378728) (lf 101715631349911) (lf 101715631349911)) (lf 12148170915) (lf 6376005711) (lf 15638241449)) (node (node (lf 10805829783) (lf 12483436602) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 990910679573102740) (lf 8523735119))) (node (node (node (lf 79791760533807327459983364) (lf 140203706269886) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 385063) (lf 15704342600) (lf 385063) (lf 385063)) (lf 106115691389105) (lf 139103053766813)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 40136872591368) (lf 827491)) (node (node (lf 50031738740763) (lf 15301910628) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740197) (lf 16040714439) (lf 495454789460115498)) (node (node (lf 123705863954585) (lf 16644186232) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 15101272277) (lf 16040730801))) (node (node (node (lf 1679517) (lf 3211529) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 139652607492186) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3162451) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 981886983952621714) (lf 11275395112) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228177943) (lf 6107586627) (lf 59930565189709)) (node (node (lf 3422871587) (lf 138548666662936) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 51133398278171) (lf 2023635)))) (node (node (node (node (lf 1597573) (lf 70926889492541) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 990912328639266970)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 7084346957107568115856) (lf 14832738507) (lf 1044961022799544484)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 414377900465750036) (lf 15906676909))) (node (node (node (lf 1613957) (lf 69826438225983) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 14228652116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117023) (lf 68725987057693)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 1026937276964839556) (lf 123710025113761)) (node (node (lf 101715631349909) (lf 12483338298) (lf 101715631349909) (lf 101715631349909)) (lf 837768498751226002) (lf 6375989319) (lf 1925227)) (node (node (lf 12819095707) (lf 1187912) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 16577667271) (lf 16040943823))) (node (node (node (lf 368657) (lf 70927023808609) (lf 368657) (lf 368657)) (node (lf 95668720124038) (lf 119860995244116) (lf 95668720124038) (lf 95668720124038)) (lf 106115557171361) (lf 139103322218701)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 58829979623499) (lf 876643)) (node (node (lf 10404369013426501156891) (lf 16644087928) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447573) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 123708011454621) (lf 17046839422) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 15101272217) (lf 15638077617))) (node (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 138553498501216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3178845) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 981897982156300482) (lf 59380406698052)) (node (node (lf 6241361947) (lf 12483354682) (lf 6241361947) (lf 6241361947)) (lf 34088618868758) (lf 14698586323) (lf 68726792429645)) (node (node (lf 11208532131) (lf 12886278184) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 423388948615282714) (lf 1728691)))) (node (node (node (node (lf 1335443) (lf 70377133539388) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 139650057355316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228341807) (lf 53332555817037)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (lf 129205167022243) (lf 55531042086981) (lf 1843297)) (node (node (lf 18143619751945) (lf 1106053) (lf 18143619751945) (lf 18143619751945)) (lf 3557187619) (lf 15906513101) (lf 6644359207)) (node (node (lf 6375612447) (lf 17046757502) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 121510599237781) (lf 139104127590573))) (node (node (node (lf 319495) (lf 576530578674532414) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 15705047146) (lf 1368103) (lf 1368103)) (lf 1144019871287689390) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3244337) (lf 10134659219) (lf 10134659219)) (lf 11611234469) (lf 12027628456416746422278) (lf 123709622460577)) (node (node (lf 7969714099905612644488) (lf 1089608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 14027448523) (lf 59930565173291)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 16577716375) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589156) (lf 136353669906516) (lf 252227970163589156) (lf 252227970163589156)) (lf 869299194305118384) (lf 9298167940976811344076)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (lf 4228243499) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 120407060603027) (lf 17046741118) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 14027448525) (lf 129207851638955)) (node (node (lf 8265006124671624773776) (lf 12886147096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 136903762026649) (lf 130857723101360))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 138553766936676) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 1679437) (lf 59380406452260)) (node (node (lf 6241624093) (lf 1105992) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 1728707) (lf 13429788191944442740780)) (node (node (lf 12013854883) (lf 123156577386536) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 122610379350227) (lf 2089207))))) (node (node (node (node (node (lf 286727) (lf 136905708339416) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 122610245066955)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 138555109113976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 15101321375)) (node (node (lf 2080563219) (lf 3342701) (lf 2080563219) (lf 2080563219)) (lf 106114751783081) (lf 6241787981) (lf 130307497681061)) (node (node (lf 10805813397) (lf 15033171975) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 51132995625029) (lf 139104127639781))) (node (node (node (lf 73733) (lf 16980345020) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 51133398294557)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (lf 1053944579064422562) (lf 125907840311491) (lf 576514084926357536)) (node (node (lf 88520954929301) (lf 10200743941) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 1695823) (lf 7382548518)) (node (node (lf 6375596055) (lf 12080021521) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764056) (lf 990910679573217428) (lf 7449960495))) (node (node (node (lf 1630343) (lf 140204243271902) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 14630469704) (lf 3154452519) (lf 3154452519)) (lf 106115691421881) (lf 139103053766869)) (node (node (lf 12013723795) (lf 3162431) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 44535120453641) (lf 1013431976446263456)) (node (node (lf 1269787) (lf 15033171973) (lf 1269787) (lf 1269787)) (lf 252230719546621972) (lf 14966972619) (lf 495455339820105770)) (node (node (lf 10625473221738958618640) (lf 15704342545) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 1108004269683425430) (lf 16040960177))) (node (node (node (lf 1417349) (lf 3326211) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 99516071190675) (lf 3211601) (lf 99516071190675) (lf 99516071190675)) (lf 4058562945784431853606) (lf 120410282221763) (lf 15772442787)) (node (node (lf 120409073868947) (lf 10200743943) (lf 120409073868947) (lf 120409073868947)) (lf 4228276263) (lf 6107603027) (lf 1071985919098699946)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 52233044189259) (lf 679987)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 116560312827956) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 999920078253867210)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 46734143692867) (lf 17114587355)) (node (node (lf 10671546515) (lf 3309935) (lf 10671546515) (lf 10671546515)) (lf 11879686313) (lf 7315628109) (lf 128108474179749)) (node (node (lf 14832345237) (lf 15704342535) (lf 14832345237) (lf 14832345237)) (lf 106115288703145) (lf 50583239802948) (lf 139104127639725))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 68725987057749)) (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 1026932878448541828) (lf 123710025212065)) (node (node (lf 119307817394327) (lf 12080021509) (lf 119307817394327) (lf 119307817394327)) (lf 12148170899) (lf 7449747535) (lf 136904835899561)) (node (node (lf 12819112095) (lf 1572881) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 14967054535) (lf 8523735087))) (node (node (node (lf 684626317392527492) (lf 1148553160883421374) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218610196643) (lf 16643981384) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 123709890928845)) (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 43985364631560) (lf 7181475939)) (node (node (lf 50031738707987) (lf 15704342533) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995749) (lf 16040845519) (lf 131407546245291)) (node (node (lf 123708011454623) (lf 16912449553) (lf 123708011454623) (lf 123708011454623)) (lf 102816351084699) (lf 16711885013) (lf 15906709713))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 125359358771296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 53332690034719)) (node (node (lf 117110136283283) (lf 3227987) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 1286173) (lf 12080021511) (lf 1286173) (lf 1286173)) (lf 34088618967078) (lf 6107586579) (lf 59930565189677)) (node (node (lf 6644097059) (lf 139648178307096) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 52232909905995) (lf 2023603)))) (node (node (node (node (lf 1204359) (lf 68726792364093) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 999919527894007962)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 46734412161093) (lf 17114587343)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 1466419) (lf 15906480331) (lf 1062975421309026468)) (node (node (lf 2214846491) (lf 16912449543) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 50583239688212) (lf 16980484301))) (node (node (node (lf 1105927) (lf 70377267904606) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 14631305306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866543) (lf 68725718556749)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (lf 7315234853) (lf 1630279) (lf 123709890961617)) (node (node (lf 119307817394325) (lf 1572869) (lf 119307817394325) (lf 119307817394325)) (lf 1482805) (lf 7449731143) (lf 61030211084363)) (node (node (lf 14966579355) (lf 14227767313) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 16577667223) (lf 16040943791))) (node (node (node (lf 630801) (lf 70926889590881) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 50033081278531) (lf 811075)) (node (node (lf 102815008792731) (lf 16912449541) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 53331750395977) (lf 131407411962059)) (node (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (lf 846779546229620890) (lf 16711884953) (lf 130857723298000))) (node (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 139653010145376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 1053955576194228418) (lf 59380406698020)) (node (node (lf 4093911069) (lf 1572871) (lf 4093911069) (lf 4093911069)) (lf 34088216215574) (lf 14295916739) (lf 68726792429613)) (node (node (lf 11476967587) (lf 11274879016) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 423388948615217178) (lf 135255098540210)))) (node (node (node (node (lf 1597587) (lf 68726725247036) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 12886425658) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 68725987057755)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (lf 837765199746654370) (lf 97926090784102505085681668) (lf 53332690051153)) (node (node (lf 252219172996694036) (lf 139269) (lf 252219172996694036) (lf 252219172996694036)) (lf 3557187603) (lf 14832738501) (lf 7449665575)) (node (node (lf 2080595991) (lf 10200743953) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 119311307415701) (lf 9298226494919463764140))) (node (node (node (lf 581639) (lf 69826371108926) (lf 581639) (lf 581639)) (node (lf 25841275035683) (lf 16644571256) (lf 25841275035683) (lf 25841275035683)) (lf 1144019871287689374) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (lf 12684992683) (lf 13893165251) (lf 1013431976714764496)) (node (node (lf 7969822190145161576596) (lf 14227767301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 14027448519) (lf 59930564976683)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 16577519767) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 252224121671548936) (lf 138552693194836) (lf 252224121671548936) (lf 252224121671548936)) (lf 869299194305118368) (lf 8265136760400524181660)) (node (node (lf 83417800140907063963435012) (lf 3244363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468971) (lf 12175328513094859710530) (lf 15772459235)) (node (node (lf 120409073885339) (lf 139271) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 15101206735) (lf 1071986469458690250)) (node (node (lf 8265006124671624741008) (lf 10201137176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504349) (lf 136904298930329) (lf 130857454665904))) (node (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 139653278580836) (lf 58827026554915) (lf 58827026554915)) (lf 14161584323) (lf 140202833862875)) (node (node (lf 7822230220957885309060) (lf 3178861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450033) (lf 5167996997) (lf 130307766132963)) (node (node (lf 10805813403) (lf 14227767303) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 1728659) (lf 15906726117)) (node (node (lf 15235080355) (lf 125355600674856) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 122610379350219) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x268260ac9c90d9e081c4da849b1372124405280a1182a09bc11e87230f421e8c3d387a5183a275260ac9c90d9e26d424d89b90b9e124437580a7014a018c0308c150f421e8c3d387a50fba27543cf8c1b183b17443fe89a11092106c4b08921012e0dbc1ba81e7064a041454d4c1b8f4a081c60e841b18360e3c1cd89a913420c6460b8370983b1e8c4ea87fd1825306e04280830876306c4d483fb0656209c2ce836098370cdc2e883a6982b1c8439184c5097617444d08c17182a26a460cc38f1361305e4b08921012e040c0828ad6982b0c644b08921012e0dc409181210336033c56b4c138f422122608c3d11359303e24d868f0d0a26f44e08567181b186c2c74c0b90de0172604c669107d300e334866d1805301e2188460980b036c2c84c038c1e26f255bc85b156d300620d83db08c12ffe1ed846513612f860528be097fb036c1a24bfb89361bd25b2c57b16c9236e48a88da882711f428984b28823104c035841097f315d43084b6997ee2cec3cb8b6897ef209c412865b17212e4e2b08b92818f031c0884b3b88122cea5fac51d0a321c425f7cbef17e719543cd882297df2d3c5f74bf183aa195c3614bef9046209432b8b3a97db2b9427a4beb8a4601c432b879e97d3147c2564be78a3e12ca5f2c0a3014e27042e986c697c7010c02385ca97c3018403180a70f3e1f825eecbd90f361e745ee4bdf97b21e643cb8bdd958601c45edc409104d2f664118825080e2b0a5ebc38717ab01240924bd38b9e29825e8c1ad03721182561c64d15852f3e2a4853d0fbd2f361cd81d702852d762e88b5c97971a0c35f4bc983ae2d225e3cb0f127d2aa60c5852315512f16189845c9787253c3b5894a97830b240384bbf8732202a5dec37910112eee3d98aea97732cbc4a54bb7845e1cb438948c3922e230a5dac79908162092553c40d08162a9a5d9c6df0fed2ec60b380ca975f00ac0148b98975b08bc39686df0efe1c4a5c1c52d17052eae1c78b6297530e3c5a44b2b805a00a45954ba786560fbc1ad4b67871e2d9a442c8fd10d302044348884974b0f841db4ba38fe61d825d0c1670c2d2d662bd8b58973f1f9c2c94b9d88f613025cdc7ad106d2e6618c8346972f1e4c0384b95880a209a5c9c7930fc12e463cb8aa8971f1b343904b8d8d9a1c9259fc849167e212a5c5c2f701292e2633a87a9107d2e1e342884a970b215433886a9170714bc41b4b7f8726202a5acc67b0b89046e08d8b7f06f20e041c2892b16b2254a5c0c73110112dfe014802702492df63fd8afa8e531e8c3944897922a225a5bdc1bd08852de641d853910712dde2bd868f0c212dd6040815310fa226648b889896e71ee42af87dc96e31a2456d4b6f8e56201a5b6c4ab00e12d9634684f10c2d2d4625285a2969f1e740384b2d8ffa2d42595c62f0b2d046e08d8b2a86d30c4c230411b82362cb45a7892b06d22d945b5cb17125d2da632c882296cb2d9449b4b678626116a5b2c41b071e07045b1c31308c52d862e7880a96bf1fec2e986850d8e17142e4857d0a7e1302587c02d00522c3a5aec5730b8d2d6e1ce8b598e622ce25abc43115412cae596811b16552d5642a8b538cda20ea5a8c5730b9a1a142e24b2b965624ac5a7c02b004e097a5a6c6910b952cae1b783170fca0c64190892f126624dc1c783ef1656252c117835a96970fec4124b49862611925a3c5750c7a18425a2c39d16452d0e2e9880696830e744044b3f8d321eec04a4b3d8f221f8259dc40700e12cb6124811b06d62cb259cc7fb10112cde1cb880c966b174c599c7fb100d2cb60898b2c96630e3c1178270965b24dc495823d124224640158029004a2cb41a3892f071e2cbc4a5822f009e09d2597c6cd16552cb6495802d004e24ec266871d16561cb44a54b2b805a00ac37c4b298fe60d6a593c68f0b952c9630f881c96470c4c13b4b2189761c8258fc6cd0df12c76395880896371e444124b1986362c5e0158029068d2c563c3882496270e4c40448d79226235a588c6d50fd12c3e2b38592961b020443d885b11720c02585c40508c92c262028824916b243445a4b0786360f841a14b0586320dec1a34b038a3e01c2580c49b0df12bfe36686f695fb159c3f44ae58a2a2b9257dc5730b9e171257cc7150e2614843ca807095ef1c54389852109592bb62a68aec95eb0a743b34af38b261be4066820706c12bc6428883895df1b3c3b5874495db0bec04a4aeb8ff2211a574c6cf0e992b9e14b83d895cb145c4114ae38fea0f143084ae1851a0f5256fc439086e025256ec79910492b6e3dc884695b3279406d8a1295af092c1268a9b9536003a56ac0cd0b212b4e1a18ad1840e1c5a567c0cd068d2b360b386109597126c2c74ac984920dba563c3d30fde2122562c7eb0ebd2aae007821715552b0e325807095830ffc3c64abf86620ccc0114abd8ec21d9c166851700e12aee43e8ab980ba217e42f8870956f21640074ab58dca13cc3b24ab38ece2ac637286e700452abe06e8aad801e2aae02e8859122a21ba552caa510f52aa63cc8070954f1e5c0384aa5922a23923c6c78f0f1a01c2551c4f10d26183a550c32b07de0f4a54fc42110712a7624d8a489537020442e891710f92a6643e8080952f120423e875e952b15f42bf8022952703d41af4a91845e1c52547c37f14152a360b4801100e1) (ReplayFast.packedGroup 6 0x2bce5798c7713aa329c4e88cb710a621444e089cd136217643fd88070e622dfc405872b134a26d44d48379073e27141248215134232fe024825e96c31fec5b04cb798ee329c4e889d50cd2186465b4cbd8ed21f7265dc6cd187932e60418965025202f40884cb7814a028c41d841b196b26c42308cb387b62072658c32b07a532be20d83db08b532b605180a106f20dfc1c289a9134232ae2e88ca981ea0512653caf3010e020c32386510d35329636a872099470c641a14ca18836212262ec4b718b9324e0668c9298270dbc391841b1825327e077836099370e9407a83aa98ef31dc4d84c93891a16a263fc21515fd31de031868f00be1a143318c63139226f43fe80a7014a028c63f8c8f0fba21244108791083610c423289ad06420de463b89cd0e622b244d24c7786422714367837919260e6c1c789a1135231dc3d2836f06e21fa42b68c1699271ffc3994c7f8d1e26f402f80630d0a198c63189c9014a028c3d0884508c611841fa84050daa26b44d48c77185e269263bc31b06f225844908097073626d44d087230e421fa425c84bb0ade305c56b841f06e12bce031805f15e61a14347865e95e731dc4dc866913aa2bcc4e08c7f0f02324c64d8855139a26c43fd87310e5620944d289c507b60fd420289ad13520c6c6408379070e202c64ec5d71341326e3c080a7014a326664687dc992f1d641ec4c958bae2efa649c781014e02943f04c7f9392324c4ea80a7014a21544e689b1192a2ce43f0839d0ed21e444d289b518fe271264ac0a7014a028c04380850e621cac4da89a50f8227143ee8769104231fc2324c9393aa32463d18836991f029c05287de967b029c0528b3c991b1e8441b4c8b8ed21bd2644c0db068d321e3668c2e990b0c643f44c8396fe26c2640c215068531fe24d8393135231f610a86fc95e7275433d89bd1372159c63b86690c322bcc4d489b1063217cc3f484d30d961b3436a89c513921e1c412875f07ea1e844d68421107d31ee3c087c095e719ec4de89b918ee18642b38669014a028c0428083136210145d4882508c211944d287690f221e042228391138a272419589a10d9e2bcc2f98afd0b2230d437b846b0646084c6164c79814a028c1bc8b0b136131de031805f0cce19ec3324c75803a007c3744c7390421182638c3ef088931be61589a898db0e6c4d84c6b87320512634c4611361319e4058447010a020c632c3fb0875318e05380a50f661e043ee4c618f421f6a62fc6190d8931763d0872098b3272427c8c5913721b3c62dcb011369316662989d10d9e167437b8c578ed2208a62ac7a10fb9314e3678c518ed61bda627c857189b18bc40c4c4b872e2022624c641104d311e27b8616964f1ff45934c458d9e1bda620c7a30e4130ce190837098631e84617c2490e45306e20d842108c20fd44d64bff8f461c8a549c4990de9216e3b5881e89f32a4c4d2821513522ffc27c8391136113e65ff8c31152626941068213042a081c4e486cf09f226e442d89d10ed630fa42dcc31152626941038215042608345ff84f9137226a44d089c9136a126c6178619104e10141d544f9934226944e689a913921b3c04380630b9a15cc4e083ab10b6215c4e88405104e166c323859d09f2306a42dc5cd138226d4024857313923114620859f0b3a216c61989d090b71b3c3b588190dea142c248885a988315cc4e486cf06c231044e8876b10321bd430c848d0b5531064e486cf188212342cd86f50ed220aa620c573010e018c2d58c410c8e13e2622c3db080a2744621c76b1035306e4d28c4118360d82620c965124a1fcc196832f0046122c25b8c3d84921c92619c5ab06aa209a42dc37912c2248404b88571032186431a85ab00ba0334437812110b621646204bff9526269461889cd041a084c4e486cf12c2248404b8c3313a21dac37a848d187a26841c68c390b9a15cc4da89c100921264248885717fe206402e861910de16ac42d80cd10b20484620c103001d30fe5fd89b4987b174461cc9b517f626e2619ca93134a08544d4820d0426081c4e489611242025c61989a10ba217544da89b91382126c61a8c39019a165c2c98631187715a42b58aac9873306c1b14c339526269410a89a9040e30cc60d83630b3a209a619c113042a26a41038c1b186530de196832f004530d6367876d093a1bd2619c05f124a0d6c1b1832f01f530be36786f50b2e163c3b68c2e98632a4c4d2820d042627243678c230bae173c4d089b90dea1da43b5876d13a2208c30c85970b1e30be2b48c2d92c2248404b80d101b22ab2615c393136130a6323882297ff0294051863517fe207a613c3210fd130961ce89b09847173c4da849b1371217648b885c95772aec0404c2186320dc2607c74d0e8e140c26e4a93840e272436780a7014a0284043808515261da43b5876f0eda1bcc3ee87e113a21e843e08731104a208c607826f183f08f43914c1d9352306e20289b0981f0f6c4da82570d9e0de4391872103c612e460786470ba226f44d08c1b0fd20c644d483fb064226b260dc9611242025c3f3856f001e216442d886f114e017410c8c1581ae0d12607c9b50ffa12dc30c89b9181e163c2b285670b9626f409886410bc12a4e10389c90d9e029405086f5136a126c4dc85cf139a30541bc826f06f202144b2825506fe0e140fe89a91526)) (q (ReplayFast.packedGroup 6 0x1e5c2b14d1d8df61fec4248c790d2e1a6422486850d1e1cac3988d131a39347e4bc80949a3b10ec17687dd0ed2208466a8d151a370c6451d8d1998fe345e36689fb15fa27e268ac5730b9e169a689c7cf1a23158c687c51b1045112621984070812112404a891d172201c44118c238a361f7237dc7fb014a029c5588ce118c6208c4e2876919a61bec42487df0e6226946118c7f1351308e0428083161610ea37dc76913921b3c3fd87c3100e308c27c86fa99a72ac466988269a1b025456f8d078d32212a65cc8230f8620241bc87690d9a2fec1ed8bfd13bd320e3dc87bb1972341c4118cd51a1a1f0c3fe8c829a1b1ff44ca80950ae616ac0448699173a342e4258d098372172a683c6cd066e1eec3dc898112821ff404a88230d322e4442583ff0372288c613856519ef33dc2e54cf5803e008467a44878c22184c24384f69a07060c30a4cfd922a21ea67cc47d09ed3356018818d172132e653d8a590ff2208c3e18c838b9e201a553c823104e2a9c2b98c47172231a601880350b55311e2b9818d081a169c2e78a18954f283c4a08aa6921324544844c3786360d0a60dc7f9100d2f964e48b058ed6206255fc92512ca30da558c59915e6020c4b2857b183627343fd8b050bae2f942e58cd515e6306c4e6859917ca2c146238af30b3215ec55f8c1b139a1fec5f285cb0fe61b2c0808b05136a175c4d08647137224944b28ab10dbe031405e89c50c2e33e43a88b01040e31a44d4831906fa0dc2634cc1b139a2c1405380a506be20143f04c478af61fec2e585d701062594043806319f92f964b280871a0e306c4e685990ff615ec57987f717ca185c67483cb078a02940518c6897cb2594043848309812c1657985990af6306c4e687fb157e191c4dc85c51362020c4b2808700c62c2c40589a9073e0e744d08111018e269406d8c470fee1b7c4e2821516092afe60d89cd0ff616642bd8af301062594043806313a2320c2e28abf17ca214c4ea89b118f2202c3d9839f19f9320e60d89cd00be018c2e785d30ccd2afe4e886191a06320c4d48d09157e33044d64abf8b32306c4e68af30ff615ec2e285c1014a028c4928965157e120c23d86170b520f141e58cb908b626c2684c5991836273457987fb0af617044b280870fee341e24284c09907306c4e687fb190534163ae86169a072bcc05380a300be018c36386669837306c2db89d513a2186442880a7014a028c40c881d0ed20f6c3ee87a115e2106c6344d018836331a67fc1770d4d33ee36a87a3185d306e2db89b113aa306c4ea85990c82270442a8cef107116de2cc857b15e633ec63c8c77136231e43d087fd0e4216dc25b81010b9533ee67d87fd0b3215ec57980a70146020c4b2808700c61b1c63c85d50f4231dc3d98721096e33f42e54cfb8ffa16642bd8af30106017c4b2808700c6199c67d87a118ee1ecc39084b71996172c2e88cfd8222311e00f80c5188d33ee5798c7899f31fcc2cc808500c224944b2841b19f2275421089ad13620fd41e983d102ce080c55882a099f3106c579884a99e308bc1374ce98106017c66dc0c902d1323e06d859698f71e843b04c67924a259461b87f6986703141e945b7909616dc20d84311865166657980a70146017c031859918ce1b1c32f4c6798ce323c3d08cdb138a1b342cc8af30ae631ec67184b70e4131ee6338c7b19d1319e63389cd19d219444e089bd19f21ff467889d499f3319c4e68ce90ca227042cc89bd15e625940438cf113aa212c42387c3104a26c420284310ae6332c67bc4c1003e00842428cf5866a1fda678c8550cda20ec60d89b098cf33a466d89c50b322bcc67889d50ff2212c4058807108e0de439887c3134a20941ed8c67135233ce10a8ca299e333c44d84c7b814e02940428087191e31ec3f04cf199d219444e08cef137a19b460d883e99df029c05287a10fba1e04676c7a31391306e05280a3183533a6579859900be018c6744ceb86562eca66dc59919b6018c02f8af319d3029c05186c70cc5339e38187f699cb1dfc3af4cdb99b631ca671c7fd0b81336e3d08599137a2bcc05380a319b61ecc4ea8ce1139a1b1c66e89c099c31e4466fc0a7014a1cac3f04cdd8cda215441b4cdb93921e842cc8af3014e028c042805f010e018c3e086d50d8e197c39084b70ffa332e2b985c08b3326f402f80630c3216642e685d5137219944da89a10ace2b2c4e2856719953366246858e99971e444128c05183931e63fe884698e71e4405380a50fb92c2e05280a307262c2a43fc87f010116de1bf8c79135116664de805f00c6197c33189c10b6e16642e789cc8b3316645798c7313aa1ff442387a118ee1c8425b85ca98e727043368855014e0294051883710761e8420d8c73136116de2e885b7199533460408881121a22940e34ccb9996275433685990b9e2734041896519a2335606387f698e731cc3ee4cd193aa21540418965022200740628cd119aa26b466bc421107533563f983d319a70fd44d84cd18fe602140418061088611141fa83d7104a1d4c1504ccb95e6332c4d685cf0b6e2734656810110960c84667c41b06e1332e5798ccb199b1ff44254ccb886226c2664c01f02ce311a663c10106e133163fe85c4998715943fb4cc187c2207265bc75f0fe60f4a619cc331359329e4e487b30fb931de3d986d51391) (ReplayFast.packedGroup 6 0x21ec6c58839106e109c33880809b1724fc4db8d8110de245443d83191afa25fc6bf87ad01013626319881700ba234615b8342822f361418c837f1afe1e846be8257136e24fc4bf8b85010221f443d8917122a21c4468886b1b021da46c38a590e5a1f6c2a986a90d5620d4319881709460dc41a281170095128e26784d108d2128a6c3c7750eee01726c2c6351b070fa440e4d81903620641f483e70c6601726bfc2e505c60dba6bec4291af719cc41d4d7981ae0fa41a24d77884e2aea6bac17b068935ce3078a5490ef017447d88769ae31f8c37a4d6f8c3e29526b6c6bd0fc114763ec851d0fbd35ae3fc88089ad306c42314d6587ea35944124d6788e61c826b2c3f51722358e0ea84609ac31b3452c485d90ba003a686c7fd1a19357e3fe884890bf017442f88ba97472e8c1e848d39226234a6aec2d705aa0dba6adc3db1ab303341a24d5788ba350413c4d55922e23426a9c3f51049354605f818101f907f60fe81fb07a1353e3f986df0dc60a841e84d4d8c3e20626a5c2bd07a135261ea83310541351e12586d90e4535165ac85c50afe05aa552c559154a02026a1c29d07a1170e3f685c29a830f6c69fc207068534f63fd880c9a7708bc5d34c33866630ca686c84910961a5c3dd8d0c9a731a3c4274d358af61fda696c1ab02fe076a695c72f10113486277848a9a3b0f641e88183157934661f7845a972f1e545cb4d179372250442a882918ca295a689c32108420eda688c5750c8e209c5fc8afb8c1e0b340c18ae500e110fe0dc81bd15f510f621f808f087933fe31a8cff103933de32d865900e1319632a865700e1312e036806f081d311e1af835b031a03ea57bcaf717c700d438a46fb8a3a158a224c6cd17f50d3e3fd86fb08922f8c1a78089011624744b88adf188e312c413882517ee1e645c8818f0f22247400c898d046a0d8418b8d2c989710146324c478ff621243d0834f089225c456f896d0f662644609c6d5185d2cfe18b87f695bf1cc4625434f8ff634d437d8b3f0ff634d437d834f0f760bb463c86851a421cc437d87fb1a6a11245f18adf069e1eec176843318f21a146908c131a261f746238935141227cc5c88d11081a0c5c4138bf719ed311e37d87fb1a6a11245f1834f0f760bb42198c790d0a34846098d130fba1ffc1908d11125a345c5c88bf70322311a688c34f08661fec5af83790702202c2eb89dc96bf092454ac41b06dd1f0e24d8a46869f1bec3fd8d3515be025434c8435035e06e44238b5f1a220d3c2be84c10b92175c3e18a9518271cac51d4a9588922a543fd8d350df6025434c8bbb10120de41d18d190f2229e451489ff0642092436a8c12952b1fc43fd873110120e5c4988a15152a1e4468dc2230e251f0e3fd8d350df602540dc8699069e159457d81af16be2f8c22487c30e6220241cb8a0d1422284c5078c0d893630323e1c7fb1a6a1bec04a869903720d3c2be84c10b92175c57d81af16be10d456f8a350ff61bec2248be31a6a025434c88470f861b342b2858f0936309c5104d19904a1f84205831499ef1b343b488210f2e197c0c78361154f081c37b47c38ffe18644118827154e1f0c40483a3081a2e444a4861b12890d3e3fd8699108e1e840dc8bbb086a1bec69a8adf19ee172c25b8b9d098212143fb8d19104a0d3c6928b8f147534663d08791171e329453c4be38ff634d437d868f0af6212c4238bbb17c61eec04a81b50372184430b85cb0c963472224c7fb1a6a1bec19b84490d1e15ec425884717c62b7c3dd8095037233da224c3370ff6346468d8019003624744c6872b0f2220244038823104a173c2e9819117d211241fe865f1a4a146c11982670fc1346e3fd8d350df62cfc68c87fb1a6a1bec56f8d1b0892173c2eb8827104a18643c88a6514b2279c694c56718092e2e0228b8a9a331fec69a86fb1a32173c6948d1b07ea34dc4bc8d0c9a331fec69a86fb1a321da441188250c32112469b8d0d12fa34ac4c24d338ace163a68cc7fb1a6a1bec68c8d331a6f1eec21b88489a670c646968d0c9a331fec68c873110120e746994d358d2e2b6a699ca350d9a34c637a8d2f893628ca696c6cd1a59346668d85cf089220943b483191a3134b64c28afd1301346e22488250f221da441386190df61fec40387310f8631e4424868f0d2e1a646948d1b012a25f44c2898d1a572a344c04d1b8866346a694c57317ee349e01880350b512dde10a86f6951b159c565444988921eec3dc87b30df61fec5468b770d1e15ec325884b17c602540da81b90c2e172c68ec48309ed2dde54681910df611243dc87bb16ee01bc20389790ff6025434c884b035e06e45af8afb0cbd2dde5468821032218645bb84490f761ee419b86fb081e347434c8095003224744be898504662cec5b4851f1302159c6928acb1319349639587189a3b1fec37d87b90f760c641ed884b088e10d440480950e5625b44c68c8386f63202546c7fb0df6112418c8823059a1e443cb87c3100e175c641868f0af6212c30881b503062a325bbc7fb0df611243dc8319066e1cc44048807073a0e842e98d111a3a0b344108791081e060c5bb8c82997315ec3084c838ffe320c3d98cb914ca29e4691c6d515f9347641187e103220b142074d118f8a3442224c6fb0ff631e442486850d2e1a642248d1d08760bb4690c7d90fbe))) (q (q (ReplayFast.packedGroup 6 0x245c48048dd922e2372458c917116122a648b88a89113245c4444883922a220a463c915118d22be48a88ae911f2454447457191e215c2441c8ed0ae12206479857090f323bc2b840819106020243ac8810101017643c805c90e721cc02e486790ea0172007c867001d2196432800e90c7218c007486190c2003a57ac6e715e934b63678afc95af00f456b4aa981462aa2664c58319912166015885890df1b7c43747298daa1ca25a0c72f16812ebe1bf8bae821300ec0844301813a0c020e3c09b038d072604d81c881c300a407040e38052038a10ec02b043908660158218843700ac10d44bd807e12f2250c02d0941127e016849e809b009c026404b804e012a2adc09f0ab5156604f855881bf00a406f443f8ff610fa68bc393174d33e61c78d3a8df7029c37d4b9d808e2e725f4c03517d12f9e01a8be6818f010c06344c1808e1302258c0350961014602080508ac7029c2b140f9806203e207dc03101f503f601880fc862b029418a41d9814607620efc0a303bd013e020804e83b7028c0ed4aed808e2bb2088c0430221094e0228252895b00d425640ff806203fa11dc0330475077605181dc84a301141284255808a0952259c035096512be01a84ae896b00d425a4239806608e211ac033046908de0198236846700cc1194c09814634b25a9c0311aa12ba62898cf8882700d42094ab38e5e203242cc6cd0dae1b64007821b10b2245445345ef8322199c0378418822f26e44a08117085a10c453085ef06262acc52f83f5104e20946c98b91073a195c52e885514ad2ace189898113722504428885314ba295c1ce873115d2203a2f7c1170862298420d89b91282302422385ef14be209c5ef882514aa2e4432b8b5314ad17be08b843114c217bc52e8c09071e283c1cd89e106f226044dc842d085e0254293841b1566295c2af8da315e1302618989b9128230246c98a5e9813045c2188a610bde29744c089b9085a10bc04a8d9d14ae2ace20d8ab315e12e06278860e8bdf1fec2f74ae98bbe013c13b827903ea09522f7c117086229844c089b9085a10bc04a841b062635cc5c0839d089e0e3c2238a5d141e215452b855f10a2297c6cd885514ae26e44a085ef1722195c60486c48bdf214452f8d9b10aa295c18c89811372345c3f087dd10521cb41358d950c8229641678a5b14aa09ec574883f0bde2c426cdc7a10f461f743c08a5a970335cc1898117086229844dc89411702295c6cc8d9b14ba214452f83f5172220925c0c855170229726b9c117086229844c089b9085a10bc04a8527083635cc52b855f1b3229746d08d9d07360e3c4f08a0f1072368e18c8313136e24fc4bf87a10fbe1f74522872d0ed2296436686f510760dbc1b88491034e040c56b4d9d930226e408b842d085e02542af83130862298420d8d9b1b3a20e26d0c37f070a283c4f08d9f87de075c5d44d9d937225043d087a30fba363c52d4d9b87e607542324d99873a2e026cbc7811049364e1fa8aa908c93646278875e9ae7045c2188a61083635cc41c4d8183a211926b9c117086229844c089b9085a10bc04a8ab38f421e8c52d841b1302250441d866d156535962a785410fbd355e3ec85430fc12ace52a84f116ca0f340b38ab290fb05fc22f48719b0a1ea4040887d122e21c46c087730ee20172686c28d05f921be3c4875f0a261c422f2c1b707a5045e4dc894116b62974686811710a2215452f8a570626359208bc9b912820c4c6c9811706262d6c52e8a451aae0e6c4f0838f141e0de468689b9128220dc334886f14ae17941ed83f308aa0fc440e80710c3221ee2b086c48bcb29145ad8a5d1a1a355c1bc839b13c20e3c5078313022e21bc52b8839085220dc18c89811372250423081c103aa073c6b9887b0ed220644dc89411b22179452d4d73863226044db893f12fe26e46ca8a5b0daa2c44391872108e60db425d8ad7019e047a2f2c6190cd21b5458887450aca17942698d729b2b1edc3da809490f71f743ec85610abe09ac0388095051a0b3a437c87b10dd045e18989b91282045c6c9ca5f07ea1184554c8251552209a08bc7a106262d6c52e8a451aae0e6c4f0838f141e0de468689b91282045c1ed83f307e2206c038876910f61f742b08a56822f1e841898d57071e283c6868b5b14ba29144dc894108c2070408b8a5703aa1e8c52d8d919b1e1f745d18561052a01c26c7c7830f0a01c26bbc29507a1355e5ad8a5d130226e44a08d7714ae0c4c22e846307b60fbc1fa83f307e2075c5078a5f00e2013c18c837f0ac2206c1a18d570ed2081c39687dd04de29643d0823d0dde1c8a6c6c17b103935de5ad8a5d1a1a29144db893f12fe26e44a0831308ba118c1ed83ef07ea0fcc1f881c1141e297c038831906fe045c1a1881b09fa0adc6be8d8510722e146bb4cfd99fa02026c5c4e50ebd362616082a09a1b29844c089b91a192e1e3fe8b869b0f19a4426487b9b0a0c646be8257136e24fc4bf887b107220dc2138671010221f448b88711152361c6c4881d07ce0174284850d0d56134408c811d06e60d1c0f1821a90f70c646be811710f619c429785370d4a133c40b811d068921ee18c8d7f0f421da46c289b7127e25fc040887d122e21c46c38d8914b2207439683e70fb601742a9850d0d4a132c41a871f06dd21be6be89b7127e25fc6c0886f122a) (ReplayFast.packedGroup 6 0x1dec02e8906937b335c3368945137a38845354e15847e38544fd8e7d8cda324273dc6cf06361fa4735856f10c2083c14181f29c2b08fc7168e151cf329ac738c66d19ad389e10a86cf07121bdc7138c369c2b0c6c2b98e1519ae19b45328a690d9e08547384e778b9e2cca73ac2831ce709040f94e15863616141c48e150cda29944a189bb0d9e08543f486f70df20d0c1a380b10eda1dbc23683df1106302a736c215192538561c4831b0b0a20ec41b842508461ea470a8a65130626ec52386cf042a21d43f486f9068e02c424885709c2b38541c4831b0d9e085437b83430ed21cdc1ed83b1105a18642fb4e15938a25345b48a3a847f38b45458a6d143a08fc335866f1c2a0c6c53f8a07042a15cc3678e6d151239c62e787fb10160de46494e6d94fe1b3c18d8a07042a274c4cd895b0ae60e2464986f7068617443b6876f07be27bc5298c0b0092374467e82d504bd08fe50e8a8b140e29fc11f8a891c2a15cc2e787fb042a0c6c40583791ccb1b3c649c6f919260d1a724c0cd0b5108fe18d8a7f140e08544e9899b12b616141c48347068638541ed83df07ba1b3c73586f70fd21be43b4876d0ade20b44398c0b10c2186444588d305061a9435380e1093e07cc2aa81c3047e33f2716ce2d1cda29dc53a8949138227f45318a131c9219d433b8a71137e251c4c38e649cdb38b4736866d14d625144de8e4914ce39be3d18a9e9cdb38b44ae89d5151629b450e8e490cd619bc5428a0713a6266c4ad8e649cd71b6c734c56d0fd1399e0e386aa9ccb0c6c36a87e90ade15b473187230f4e21fc4308283041607ca731c24704862a6a716ccd71c5a2a2a730c5530fb9233e0e18cfd119d397e2e885a29cbb32445384e5b8c3a39662ab86a49caf07042304e558e2a1c4416582329ca72fd42b14e5187ba08441a14e4f8b9e39363fd8b6e9c931e1c7248cf71045392e2b7856d029a2a6a724c79d0dbe209416482bf0e2e1d843b284a90a922fb2723c4df11b6302a720c6df0f0e1d7c411882515ca3902722c39f1485390e1cf8a369c83064432f4e3f81b638f630d85909c77177471b4e398e561c4a71bc39f101d38d621083709c672c445004e318aa61e843eb4e2f941624c44d48b689c5b27544ae8b69148538ae2bb84a9091538a636a8a789c4f20ec41b87a90eda1dbc1ef8e25884a388e2118aba9c43299c7078a3690bf217c1804e1f829e2ab270ec5dd1c09386e1bd8c369c33222c4394e178a1e302a70ac95d13aa2a147078a429c27027c04d86a89c231e044114e0f9bfe196c32c878d16762092706c9bd0036005c00c88f89c17250c4c189bb13f629a410a83891bf1382624d8a0c9c0f0c6c3f44e05873e202a701c7f9109537c66f881509c031dbc4b84dff9046209c204878c9bfb224c43f4dfb838e219c4524df986361fa41a38c370da21b4c06e80d507ba2adc6058df78c5a37d624e858e9be71b343f44df191322a626f7c96b1256268c41d8425084637b630d87e90b2217d42f986d10da61a940568529153537ae3538b850c5a2aea6f4c9f50712282a6f3c38306fe27c26f2c32106dd378e14787629bc316a423d85c69bbf29cc30f8a689bbb1a5c34c801a9bb736f424285c69bb30a7468e4dd781ee100c1ae4dd5870a0e0c4eb4dd3836e05aa6e8c38d0092098a6e7ca770c3e29b26e6c1b103b5372e5cb807109561c5a6e4c2f505f208126e3c29d1b1e1d826e2cd8f0ebd370e04985471b831d9c4be829e9b7f01a4032866318d136f602380430b8d2ffe36a8bfe9b7729c430f8a669b73335c50f4db39b6636de542876b14fd36d60db81689b672a146d68a7e9b6331644e24daf8d9a1dac37a4dad8d9e1bd25f1c03317c536ae53f8cbb140d36a6019803106bd369e373832d0fed36962bb86e50fed368e19687f703f20d6a6d0c35d06c60cb411a4051814201426cec01100260cd26cdca6f0c3e29926cacd730cc6168a6b9c5a9031e168a6a8c32f0af21fda69dc8f90c3e25924cec06d02d12666019803106c5265638b897983ee25e24c8c6df0ec21c4c1008978931b0854583498986be0d741648234930b066467e498189e6122a4bec75f05821d9a4bcc2bd046525d654b86df095613d43af497184262bfa4b6cab11045008e4a0802292d324e44b8495992b225b24b2c94912d1258e4aa8964923b25744b1491992a2246248bc93d122d24564988914922724a4489490d929a2432480c92d120123ee49a88fa91f3251447c4095924a0252479c92511e523c649188f0808300bc0204037923600da466c025119901460178050809f00bc027404d81320132025c0990095013601c804c809700e40254095923a025200dc01b0129006600c8094802f005c04a40239302008a4b8c979004525b64cc802292d326240114965932a008a4b1c99d004524664c88022922f25f4011491592e2008a489c969004524364c68022920325b401148fb92ea008a47cc985004523ce4b2802291e3258c011408b8116008a044c0890045011e0238022808b011401140418082008a01bc0370045233648c8022811b023401140438086008a02ec8cd00b9003e466800e810323ec040486591f62192470c8fb11c123be47d88f890eb243443a4867921a219a431c90d10c521e6489887890c3244c43048ab922622aa449c9131125222e489888a91db)) (q (ReplayFast.packedGroup 6 0x270a75fceb51d7e15a42c78ec188de1fa275fc86310c2227443f815305be0ef275ec5910b2e38bc24e8c0a905320a430883db1d73051c1db4eb79d3220dc41c86730ce2108c759ccfd10fe2a646058e8d09263ad44304e9b99de178c4fa8eb30cd219cc33889b1135e25dc49b8a9f106a37e474d8eb69bf30c6c10a8e871bf13ade74c831b104a208c1ed8619076e0ed45ba8eb58ad603542c844938ad2124c2c74dfd86e235fc6fe81089d670c6c41d8425084628fc4d889af12ee24dc74c8e511bd63a8c0e380db1d6a3adc1a24ea3913e228467e8e8d1d2b2e0c3524cef9d2a0dec6774e9f9c8627a2677ce95153e3a8c74f8cef06362f7c7218c8912513a7e74a8a9f1d460c6c1d68eb919ae19a441a8eb31d3e209c1ed83b7028e32e275dc49b0df93ade1ed8e9f104d3ace41283db186d3a8e10382151d6e3acc7514eb7842a0eb466b86691d723a6c75b4eb980be0184558840f104d3a6e750857b1d362bea75bc2150f420eb441288230c9a103c1628a3b0e561f6275ac82507b62ff2759cea119de2f7a758c72b12993abe06d8ead8936165a755c64d17b53aa606d8ea79c8624a2752c9e71c870e7c3fd8e429d47208c55888251046101c56180351a4a2532750c79112993a7e326893917213a7637382930ec13a6e3268b909d330c6c1ef80dd06893a564fa8e23925a26945ef4741847e1d047118e9515153a5e00d801700893a5666b831b153e20d45028a8707122b22749c04904c13a4608e82609d1f12a47424e898e8e140c3a64e858efe1c5a722c6df0f161c5a719c04909a1388e70585750c8e31a47118e33071227345ef8a3e9c67388c323882707b6208c1d68e331c821e442ba864718d227145ef4e41842a30da719c647104e208c166857518d226c42078afb0306063430a85ab0a8e1e045744e238c8e15d463489a517be27d23a0c23f0e82297c5028a8b19ae19a45be810106f60c6c71a47418e82382a5bac2df16e92bee413882315f61842705c94113722f7c51a4d118f1a20923a0c31b0c8e1d044134d038c8e209c41182cd0aea31a46888d030f0e1e6c0388183031a18542d58ded8a8e2ba2681c647104e208c166857518d23444681818d00e22b9430a80bf1b69340e16685750c8e31a42d58521095e01c423e8d028e830f6c3fd85298b9e345440580cd07670de41a2423f847e14a450e8a0f142624bc4b789a7143628446f68a15141e284c508861b0ace19b42fa85f3107620dc1d987a10fd239043a08a169bdb186c2b3866d0bea20ec0a68423076637b26a0ca131ce22842294c23f0a5229d47058a7314ae298c2b38a771c8a388c2c88a630cee19d452b89fd1c6629bc1c4856701aa3502741c6d70db22a6a6a0c9bf128e261c18d87e90b1e1b2c246846f1d0629c43c38b151a821c5a741c6dd10ba3a0c54c4e2394ae298c4fe8e451d160e244df8947130e29dc18d8e85068a0f7c7114e8594ae298c4fe8e451d1626fc4a3898714ee0374711c5670b1e17d42f9883b106e053427f85331c4539164fe8e8b137e251c4c38a770c32188c3138ab91c8a19d433b8e11153229c4741c4230f5620e2722c9bf130e29dc41d88371c2210942118a710f522a62719c3890ace26fc4a38987063608543f48e8b068e1b4436980dd01aa2adc6058e278c4637d2705c23f0a52295c53189fd14ea29dc7058cd71c4e29bc74289e501b6159c2c8831b068a0f7c33b86750c4617a44df8947130e0c6c1a3834504220f6c55c8b15153229c421182810779389e4fe82151c161fec18d834701b628e471389e49c171fec1bc83871016175c4f24def891a164a294c31b047e37bc4ad899b13a6281c5458a6114da159c30d8e0b15120e243f48c050b22163c74586cb01ba035423785290cde38cc53f8e45186e0f6c58a8a850dba218c55b88a51d1e302a722c48d040e1e4438b4e33842a37e2294c46f0be61a9427f85291816236c55b86dd09bd382e530861b0ace1fec60289ef0bae39144054def847e37bc7198cd70cda19cc3388a551286260c4dd8a6b1c1629947418a9910fe33f444f8e891d163a34602858f0b22037455c8e8f8a0a399a746c6310c5a2ae2745c3891ca30c6c7284e8994aa26ec4c1894307120c6c2b4856b10c2082c1a38c3701ba036c2c483dd038e2ae43558557148d382e1c487ff063608547058e87868e39e63f1858b0df138ce7198e789c87175c4054e3399ae19b4339867114aa250c4c189bb14d2390c5328e83153233f474289e31c66301406d83870c6218b460583dd04220d2a719c66d0ad215ac7194e858ff6175c5b74e339306250c42e820b063638ca741c42310721e843d58e4114cd39ee10582111875390e3fd866d063639944f185d71c86202a732c2151c670e1c6444e2f8ad215ac55b4e2d8c5a3962713c5d71c0930362b38c0c9bdf0c6c50289f913f6159c33688370f4237bc4ff8e411c6537be33685671bdd08fe2b98e2d047e29dc4c38a75128e26fc4a489c113fa298c5378a13042a0c6c7178a73071230dc51c83df07ba383c53886cf1c4e324c37b86750cee17443b689e5149221cc6058dd11cf60b5467e4e2f938225242e787fb101638bc5388e0f147138be1bc85cf063627f410a85731cc908fe11f8e2f14353a062b788609c2b10844dec2491bc908fe11f8e15137939fe3b488249c43) (ReplayFast.packedGroup 6 0x25165f88011128a19042bd8f3b0c22073c0b44f3f8ca2209a79ec26304be0b541804f3b8c8219ec3614bef962a10245f74f39839e118279bcb830a6a133a79ac6351e670f9440e4f3199fe39646054f2f856e206a796c3e310353cae130825f05620c0242fc2b110bd3ca63b9881a982b0c841b88dfd0ad602ac0598c150b213c9e36c82430e453c962d18f2388fa3c8628984ae9e3f051c1dd4f1d8db6218278dc0ab02113c661038ace9e2f17442d34edf85ae09820f8c1f11dbd3c5628986149e270e1c5fe4f11992228f2787c5d71a793c361c3823f1ca22ae2785cdb50c293c262a284f69dfb3bf43074f078efe1c42782c7171e0725e43b24f0195021b3c53d4eff8dce1fda77ec1b70c293bee35485070d4d3bd60248ef49df3060405f80f89a830c6c6a04ef78f3220aa5bac31b068a0edc1da80d503462dd2777c787105535061ef8d74982b0ef41db82ad05be3a3454c499184160d1a11fc31b07be30520cbc197143a08fc6a046a187c6206c15783b485c710942118a98847f065c11f8a1d05c6283c7778a1313221a8466b4ef5970614dc26746a18c3219a435087fb0b9e2df468a880b020203341bc8129023e2762779c77712e138d61908e349323264466b4eef832e3bbc50e4ef19076108c212881d10321a946f583e30a122aea777ca191da327c46f38e1485c727c417183811da2282c4ec8e4314313b466f382e29d6f14442b14e919352005c00d801912290b8e17189f0932320741f283e31032108441c8a130ff615ec33886730ed2269c4b7892f0f421ebc54c8ab90eea1dc450a8a170e561b7c4c887f685c7284c31789a712de24bc40e88191bd60f8c1f28ed1107220ec33982e30f5e18bc54c8cfd1d6e2ae445c8009001a142428683010d56165c7318e9085c718bc40c8deb103a0f8c1f28ed1107619cc41c89a712de24bc73382e31bc9399e6f58cfd1bf6227c2848e669da318bc4d3896f125e10942118a991572124c284850d0d4a163c41a87e30ad6398c3914197847e065c7688dcf19813b9670e8a429da3065c11f8ee506f63b426b7c62f1add3b460cb823f1da23b964fe8ec513f53b460cb823f1da210845318edb87c20c6c66085e9876e17a441d4ed1832e08fc2108ec5128626ec7724ec98ae616a2762c61f1981065e7648a0706f63b147648a0714ee178c11f8edb032d067e0cf80b302a5065e66083e106360d147288d8513a6256c319887311160edc5298ed1015a067c0cb80e10092048a76dcec51d9229dc11f8a61140e15d476d4ee9834a066c0914edb87c233046c2881b0c3218cc1f08a610636274c4cd895b186e39441a2820b10e621dc066888b116e16ac2468a531db6038476b8049099a11d423987e89db702b405883bb0fd20b7476f4ec99d8a178c11f8ec913fa10841bd89bf128e0c6c1f08cc11036143c72888f702ea0eda47bc63b10ce23da764cec5047e108476d89f91dd23b22776c37d13ad3bae00c89009dd30de46f38b6114053b2641d86710ce636144b5892b13460f84660881b0c660c6c61b83b510720adc7644edb86f63b6a773c01912c53b6e7738edb1982186418d83e11ab2345276dc5e31982186476d8ee5175e254a773c37b1b0a20ec4bf89b7127e19c43398cc10c66394455c8a9910720c6c1f082df0769386670c80e09dcb0c6c1f08cc11b0a0edc41d86330ce63b4272cc6331cb137ee55c8dfb15313b8e06685a69dc3033468a4dfb8ce237ac5c186331bf61aa276fc73d050d046e01480270236048276eca5d0aea169a76dc31b07c226dc2ba8099013e0d1406685ab091a3b6626889b29daf30dc7288ed584162ab2769c4a90b453b4618d8e51068a219c0568ecf913a054a766c009001a15c2762c23f1d8a3aac53b4ec5847e10847558ec510760c6c1f081a3076d3b167628ec78f5e20e2762c9fd130e251c4df837b16f233f466086370c7239446054eab8c5e33023a1c743050d3a563ba8aac9bd719c474a425b99fa3aac54c423f847e096c6f54ec3904e20943ce8ac281a733f454c8e8d1d4616442c7849d092a302c069885c9d7f1b345804deb943637ac5054eb799fa2a647468eb71d46164275bc0d901a23aae605849310b937ae4d4893117bd1d0636986d110b9096e11f825b14ea1d0451c4cef8f4629c23a0c9c112922f7a12dc23f0e8233bc5028a8b04b637ac4f64ea38ad215ac42e4e9b8dbe1c4a6f5c0db070e273c4cb831b0bc60d1c2108ebe84b728141bd8a410bc6281412d8e43150d096e4ab89cf132e044c12d8e511d32082c75f8eb7084a108c41a8dea99df1d04677823e97b33aac3c68bd899df33bc6fcca4313aa25745ef4cef99de37e474d89a5125a280c5ef8de89d3737e467783891c473b3451f4df98bc63a6c7118ec71bf23b0c762825b8842096a6f5cea3038e37aa12dc31b068e036c06a8e511d322c5c41c883b0ce619c416c8eb319fa2a64435889f1172302c44c8e8d038e054c35583bd0aae07ac026830104b537e618d8b171d9e37e401c803d04bd3b3e04c809d04c53b364e6895517bd3b2e24d858f0fc62c0216cc2d905c60972764c2df15753b1e2f1802b042a082c1088e991d863b1475b8ebf106a10942118b9b1d653b1648d896117ba262a75fc83b0ce219cc41c8e99041600ac18d8ebf042200ac74687af15313b0e491809717ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c4ae896917c625644288819103a33043b482b907b60fa447d8717129a1dac3ba837f12322ae4622841b079231ec5784c458c32248c48d80150026004422e845f05fe0c4c35c8901129208546f58d7d04ba091454c4be3802600540088999009a008c5af895d12d220344b1803500621fd42d586191f7e19444a4885510761a9c20d81c108c6117c18983f5032e24d25afc99916be2f8c49c4b5f8fde3f3a026c9990fde24e4026895d16be2f8c424884b0f761ee43e38d6901292f8e2188d9c96bf24e47d78b5f0fe600d40198717129a24e40098011002a266448a880d12c625641bf83171246246c017802500660d0c1a28215041e085c06a80dd125a0c4c137893d047a126c36687250dea12e474a4b5f809a257449c8013002200544cc89150fde0f6c412895907c223ec2188d371092212c22f87b903620252026c0150026004440689631332245418b87f3006a00cc026885112b22d7c480838917c61c5c412894d07b632025f1c7690f022544750821518892d7e00a8013002220344b1804d10a2256449c87f300ce00bc01983131f9609bc396893d047a253424d86cd0dea2ffc391876912321e843b08d5305e20a7a026c015002600444068963133224541bf80130022005449c87f3005e00cc5f1804d0e5a0c4c4a6826f127a08f424d86cd17fe1c8c37a89190f421da43b082f104a901360098011002a266448a83170fe600d40198901009a0f6c1a18215129a1c5c3b4879110362562026c9390026004400a8999122a2f8c4808b5f002a004c00883170fe6248c48d8035004a00cc17f87d10e2e253410a8343068e098c1ed80db01aa037473c882512b23e2c3f48f890da21d0455b886d1816013431b8eca97c7004c00880151332245449c83170fe62f8c4a68fcb120208541a183db1faa0bfc12e8015002600447e04fd5802a004c0088fcb12022d7e18b8b5f08b93f2e01780331f953f4e0de81b707a93f460dc813a9333266449c4fbf8fea00d40188015002600442d586470ca223e4336894893333efc4ae8fd1002a004c008899907b60cac49a840512b200540098011101a258c42887f5103a344c30c814718d218444a0862511f13f461958935002a004c008880d12c626643348939080a25644288cd69f7f1fbc7df86970d3202543dd8849086624e27dfc7ef1096211c3dd87b9012a10d449c4fb78f763efa406c7ef101a24c419589351f6e106c210895d1f9f212442587bb0f721a6404a4fb79f6e2034498832b126a1fbc00a80130022202c56f85d71202244c7e3c38113793f162e98b7e9f7738bc45382189f6f20347e289309f5b1b443698ab6901b004400980151f5a25043f787f3101a2f8c4038809129a175c1bc891301b63edc7dd892c9f6f0c5c758c215068d2036758893d1f5a250449c849b0022004c00a880d12b21b3437a87691f5f3ebc4124bbd84920972406c0150026004448b8fad12823f3c4a6849b1f8e1fbc00a80130022202c40689691d4e0e7406d89011d5a085440b86fc901b3f3c4a68bbd101a0c5c7db4fcf8e5620327e6c09109813f1e4068fad1282005400980110bae174c49e89131292036c3178ead1d613f0e42486990d2e10cc04a4bbd977a0de47e34bbd901a005400980110bae244c1c38731125920363f78bbd1f5a25043f78fcd01b624a42eb8fc310193f363f98be3129a0c5c0178015002600440198347042a25a4496839d1f970c4c13c4fc98e563edc4a64fc78fde202a7e2c39312713f0e1cf89389f8309244804fbf8f7202527dec43110953eee1ce89389f730b9455d4fb7802a004c0088731190224027dac49d092a2ab27d9cfaf104d3ec62a386149f5f004c008840507ea0cd27d6c7f50b9e349a7d5c1b103b93ea62e68f408f17085c62247898f161e240384fa781ea0d727d2c06d00d61e7a7d1c40b081a01c2581c8251046102c2068b0297832094411871303222f027d0c3fd07fe33dc038852110453e7e2b38e3e9f3b057c30a4f9b830a0f5a7ccc3d3057e0f627cbc2db03d60a126c4ccb107ae0bcc6c44f95845e1c4a7c9c6f71f231f941a14f8f836207627c6c22f0f161e241ad835f031a01c2723c9c10032005c4b244778fd217d42fc84770e7619d42818e469557083c5554f8b87ce1ddc40d4f898da60c743f44f87807e2ae47bd4f858fd20dc41b786d702063e0e0828ad69f030f841a24f7f87222e9a7bec1b302213dee29a81a915313de61b882e106e53dde067831f06892db62d385a903222db26e0c7f31b813dd600c801b00853dce0eb81449ee319d45cd4f6f806200d42d64bcb8abe2f2a7b6c5c70a962e727b5c6df0f813da624685a29db3027c04c8ed898e7021c04287c118e53d9e2b086c89ecb1e444114f63862211827b0c5670be93d7e05e80f89ebb0c443ee4ee3842a3b8a7adc30104b93b8e77183469eb3079415582869eaf07a410d4f5581b604827a9c3b50e7220e27a8c1d70d853d3e36b87e89e9b11ec2574f4b8aea18f42d34885910a19e25f7c64f095d25b65f7878712d93cee2ec880a9bff37fc32b8f3a9e93085412f4f4781b62f5a5f8c0a3014e2ac43624b4f8f362d3a5f7cbef0dbe1e1c01980350e2d2bce5798bf09e8b00c401a89410ca216b2579c0a3014e2bcc3644f438ca23d062b985a69e7737fc688840718c92fc605180a70d8d) (ReplayFast.packedGroup 6 0x3052693c013002200547ec891506fe25742108321006200bc0118951129221540cb839b06e204042e8814092a3004400a80130046176c7a24945802a004c008896312b225440118945129217347a2495192ba0044009801512b2258c1c28fd9122a108419080350066036c1b78951129a1e4438c872d1f8125461a38923123600940f18217127a126c36685930b2e1bd474c8e2f1c2d25164ae8855006a00c400a80130022335c336857312a124960088013002a2dd44ac8fd9122a25144a489251d4e3e7c01185cf0ae6349a492c011002600545ba89591fb224547f78011002600545ba89591f6e249447c8d0312823f6448a89351d5225747538013002200547ec891508420c841a283db104e18646028321068a0f741a38e99127a0c84491891b004a0dbc0f18e2f1816125c2cb4945926a0c844a28fc98fd2004c00880150daa24644b686cd129925166d48015002600442b388f90ba619ec4a24da9802a004c00880230bb23d125bac9351f6e3fb45ba89311b523f5c4aa4da99f6e2dd4498895d1b52214421083211246246c5788cd716f20dc41b78d7f034e020445b885106421084350804d00620054009801100660d7c1b0838f07b6240440d83b504823d4c1434b758d3a257400a801300223fcc7e48b7512c53fd67b7802296eb21441f084210642248c48d8025103633043508af119ae2de42f48d410a1e2dd447b4fc98ba63fcc1908fc9002a004c008839d12023fcc59a872b131a25327e4c3e11f92203a7b9c031005e3dca7f9c031005e0de41be837f125225547f8c5df1ee53fb67db895d126a005400980111292214c7f689151d8a23e44cc8cc09fdf0df47534999802a004c008862f133215d40114fed9f6e257449a885308420c840268923123600c4012803306be0d841bc83db103a3cd435083b51afa2de41b7863318160b6c67e4feb86be111c1b04fe988d613727f3c29b01293f0e18584609f6f3edc7f387fd1f8525464a888f89fcf3edc63c4fe58fda211a7f1c867118a0faa7f0c4c10b953f7e34a860e9fbb1a2c4254fdb81b63e027ebc04d006200cc7eb4fb79f6e1ff44064fd9809a00c4019840506c136a6026837906fe36a44984fd787260d7a7eac3ef07a135ee2128d7a9f9f005400980110c32190447c8fbf8ace16427d9c20f1d453b2e2148a989d7b0f8440d4dbf884e35fc41c4d07924600943d08839106e109c7c38b8e96bf0a6c3b04999802a004c00886190c5e31a401149518c8e16aa026c04d12711bb618b87e8809b1fbc026895d0dda1eec3dc8095101b10d468346ed8fde3f0c423458b8f42321a026c04d06f200540098011101a258c18b87f50fe6248c48d8035004a00cc4cc8c6912822d7c4ac885112a21c5c4a6858b125a0e3c1cd891512263e2c06d8d79068e3b2c10786371d79162e4a6801500260044406896310a20de418b858b0fd23ebc6df86390c6e1b4c3688379062e248c48d8025102e1ddc37786ed18160d0c2c98ab7126203441c889289f5f311440c458b802a004c008880d12c6214418b8923123600947d98819103a1ddc3ba8faf0de6162c1a38931065624d41f284211d7a09046f24faf8fc6248c48d80250b2e1be40bc8fae9f671f8c491891b004a18dc31c85870dea1be43bb8faf841a30ea4a8c01500260044406896312b2214418b87f31246246c01a802500663ebc4a687150efe1cb44a8890117fe1b543d18721048e090c3f48af1106e3a8c7bd4faf802a004c008880d12c6256442883790ed2206c40c817d0c6e0c5c7658dbf12013b2e1bc892312360054009802500220e3c1cd891512263e2c06d8c0b068e083c71787e91d2b1bc42c94dbf862e3674498832b1c2a24d26cecc7d042a36462c6834696bf3ecc4ccc015002600444068963062e2664428885512b225243288641128223e42b38b5f12a23ebc3c8894d17c71b3c3f44b5f8f023eba4ccc619002a004c008804d062e248c48d8025133225045af894d17c6256440c881d05721dd46228d910de6165c0bc8341181624c4717838f041a24026c8c011002a004c3f18d699602245a622c7e90dda163a5f1c99912823ebc30c8015002600445af894d0ed21e044a886cf17f6245a5afc7f3006a0054009801100661c5c3b48791103225624ccc619002a004c00883171246246c012899916be25643238fbf0ca223e441d883712920b947d7876910423a843c089510d9e1ea43f48e6b0ade1a9c0e0819b08c22a64189885d1202083437b4b5f8fea349c30c8015002600443f980350066204440c881d0ed20ae438b894d0ed61dd448c8be3188a20dc2e686690fe600d40198717129a1fd469380150026004402683790fde248c0128b5f0f6a174436687230982244c39082e10b963e1c080817702f2047a622c7f51a4e1864491891b004a20d417285cd12921a9c6f58cff03362aea5f1c7f51a4e20e43d085cd16bf1fcc3b0875f006a00cc38b894d0fea349c026801500260044406896300ce01a46df84f10ba224f42b189130fba1f5c17f826d0616240414f8dd10656085448a49998fea349c30c80150026004402687f3006a01a4019841b089a20ec41c8fbf0f42256440c87690e2e1f744a686b70ed636fc2b18d911231013600a8013002220344b187f50fe6248c01a8031004a00cc4cc8915009a008c69385ab0c32)) (q (ReplayFast.packedGroup 6 0x31f6398880e98d30124719852b099925763e286c4928301244a049558cee20ea4a8c2151d621f94580494d8f4620e24a4c4910da21be24a0c4b9099924f6307854f0ebd06760cd819d107524e63658722926b073c36041ed83da078c1a14011802224e2498c3250ad61fa2295c52b0ab514b6355852d0ab124b62478aac92530fec1b04925892a163a173c625103901a62b386250b21019e2e88ec880cb2de46fe404d9156086a01ac5350e4100ce14d876680630bec221402584223b5200ac83b16f22212009c80b100e1cc41d14011802a004c0088033124a00944aa8d17122a0c64033895907ea00c46d48c4911f2159c7e44031924a0044009801500ce25641fa802512aa209c6a980331a2e245401a803105ce390c4898ec906fa0c640268065002a004c03480111282197c06d87fb0af6202c40387f7073a1bfc4808eb112990b9e1fa88270c32354c0098011002a00cc68b89150632013403280691d4e1fec2e7837d1282197c49e80db0af61fdc1738809073a240475080db1d610b9e37f8ead1299019e0098011002a00944aa881100ce008c17385cf00ca00d401880690b523dbc2ba866285cf00d401885d91d91019e012895505ce2534033894912371cac59a4067924a00944aa891b05ce25342c288111f6e257403280690d3a199c3fd8067004a25543fd8fb712ba013400a801300d20044334866d11f215ec3078bb30c2213dc7be89238a8a172a033c62f10a620dc41d87a108361614033801500661a942a9872b0fbe2bdc40484530616353a48dc0251c862552173c013002200540198925004a255468b891505ce24b41ce87311f950b9e36680150026004410a8d68804b249402680310066009449883ef06c100be7518a98804b24947db895d002a004c00882e712020094017894c88df1ea467e402f806a00540098011006609245ff89190dbe3a12012c37f06320eb400a801300220854017895907ea00944608347068605e41f682b90f16365c48c402586fe0c644918011002600544ac8855129231a410a891b004a31f437b834708de1b4c55b80cf01aa254449449238022004c00a8959042a0dfc18c8923123600941a38999126a24a46348b770fc61b4c3688ab7015a0354055802312a23de4754894919fa23e433688370a6617ea634c0110026005473f8958926b0dfc18c8215068e0d0c0bc8999112e248c48d80150026009400880db019e008c0a88ea9126a23e42b287e30ada31a45bb86f9156e186432882b90a1a09040f989491bd62ae41b782dd153100be10a837f06320eb4491802510a23e2c1a3834307d2132455c8c0b10e622ec44b88d3133200bc06d80cf02a224d43f186f908da127c6e88d5d060126662148371034e20ea264c77518fa02562858818805f0dfc10a831906860fa41a383ad112e00bc04a8477815a054204ac85106fe3e2c012831906860fa449188190eea21cc4458347123602544a4847701c202ac7bc8e66812b025423bce79188902564948923006a00c400a8013004a004401180e10bb602c423b88f90c7a15d42d2402f92520dfc10a831906860fa41ed834710a23e2c0268923123600c4017801500260094008881716ee367463e86cf0da61b44011850b12322adc55c80ab06e23de420d8dfb15320f441e989490a4e0a6c0eb85db012a06cc09e42e7802a004c00884c91a0e0b9c4a489991a7524d618c891b004a1fa47c486d1156e040c06780ba85cf341c7db895d0992249449a85cd1f6e25742648d07124a24d4765837f0c32095c18c804d1246005400980250022250431b86250c7223e42ea89131e8a2ff406d867b0af60f6c1f38817068e183c3088c0b10e6134c0b288ab0436078c0f481e506de1fa43a5841b05ce24641e885271fcd3b2e428837f127a0c647c585cd128218e47b985d5125124d649e861910a20dfc18c80150026004476589131af20c4c49a894d1f163fd47b9c9231236009431b80db068e126c605820f1c5e164a49ac37f06320134033802f002600cc39689350efe09cc3b4823d10360dbc1ed841b07a20bc41504f45885204141b84ecb87363dca683c4c9124a0eb47db895d002a004c0088313122e2144683894d126a395e3b488189a0f21441bf83191246009440e88191f160fa43b487750ed6302c55c8d070fba154c36687e91cae0d1c10786f30996248c48d8025097612e455b80b506e23de47654e578d9a22bc18c891b004a02c41a086f909222adc12581f306de0b741444935806a00cc396871889930dfc18c8925075a3edc4ae8015002600444ac83f5126a244c1898e571282036c7a288270c3219044a4885517fa16442cb83471afa37ac15a82e7118223941f6805902ee1aac09284c90ab13d164a080db1282019403488271f9e197a72bc01500260044754882711f21864328894910aa19b441d86a70836395a754c0350062191c693c5750b552dd6336883b0bea106c0a383d285cf248c48d80251c5e33f40f181e5084e35746bf82e6928b0fb443388c4926b0e6c49283f5005e004c0198313178a09bc2168254924b3edc49a8b75124a251260ac50f0df925164a2892912ba0054009801112c625647ec891506fe349c60a894903ae004c00880151fb224541bf8421064200c401783710202385e2ea813c982b1084491891b004a21546bd883916f2) (ReplayFast.packedGroup 6 0x3e0618d8f80a0631fc43f5810b1fc103fe09c80fe9b1b021c62886e71b1a1b944798cb50fe216ac05e86e50fe21fac7f04d8d80c6301a62dcc510dca1b9c47987f100c6363481887518dca1b9c47989c50b6e36346018cb50fe61fc405380a5010a020c03080871372316c11a836107b60b9c706860f0ea21d5c3ee4c5b8b6e363465a88110fe60214041806100be021c1c78c5b040e0d841ed841520720b9c70650398fe22b3262dc6cb18b5300e4e286e50dce23cc3f987f10d96300c6c6835f040e1be424685ab18b626e26c6ccb50fe202140418087019a02fc0778611137232760348e0c980727142db8c03139a1b9437388f301521cd43658085010601840438e91047232743ba8777207226941c4898d042a1be46ce8d8d207611a461e503b9242025c43989612076090c4304d8d87d236341a5503b92c2025c490887318162184457831d051207ca81cc0a50142021481bc25504dd327637286e711e602a465a87f10d96258405280a1012e02140418921010e327437b86f518fe085c107848d0a162694137823d0e4a11a455b8c0b0c7218ac4dc8e0d19db16ac05f861098a3271436589c909f2314265accb513aa33b44e286690b6e029c052883710762e6c3d087a313921f7420d85b70fe61b2c4b0809712421da43a9881910361bd437b83db02fa0ad428583d11c4a26b2676c9d50cd216dc41b86df19d91cde2f98737106d32d665a8769206a327265ad0350b6e029c05280a30fba211465a5035810a020c043868f0d0a383430f89c0993b16dc40c4c6f8c4a2062601cc03138a1cac05380a50fbe300c4e286df010a021c64e87c0980731bc2e789b9136a31bc3658c0309f22c02601c6cb014e029460190350fb9300e6378ab10b6e1e843d9875713aa174c4e08c03106d40d63b48bfaa063301c2d5502d890212ca601c7f11805408e0b3861498df1fac403872b138a1fac403880b15621fc436580630e6226944da8c070b4626e424d86f9042a31ba670cab10d96322c4114ca7814e02943b4876b194d31ce0668124980f12042574b0b814a028c60345b7a05a274455888230f0240b44e885b7139a2c2c1a789d4987312047b74b0ba05a27442db89cd105e33844e28ab110461da405380a5010a021c3e087df0e6226940428083010e26c45858c7f1d2116de81689d10b6e30e436f8c72987316dc4ea9023205a27444e28ab110461da43c084f90d961bda2dbd02d13a230e43c885b7104530e681689d11562208c3b48c63138a1fc436586f50dee123427c85a3187140b681689d52062273442b89c117e31a145f85031a05a275464ec9b10fd60294051903113520e4c5bf8adf08ca118c4d283ef083626b47e38c9ca067118c2188416a063390c4d0902f0fd61b2c81888490f421c8a818c37d152b0c6454a502f814a028411e8249134a0e743988276a05b214442989cd138240ae2e98af293230c744c84ed38aee3b4a814cbf91c19409e07a85a6a04b1be43f28346a047215457989c09a3302940518d18a0430c4c3ec4f21952e3c8280fca3119f628aa80ec18f17d2406e00f80faa0330a743b2501186be0d6c0c69010a02f0cac1ad901587ee0fe40385013865a1b8c1af835b0e261c540c6852120230b34038500f8c3e19b42fb500d909e402e3f58760a0130a6c1e882fb0ec1401e3f783d307b2064415f8070a00715cc80150058dc61c5a801c5cf0b454006291819100e13a062b68e809fff05fc0b54aa58cda33742c7849d09363d8441d8deb0d4a06841728aa49ffb3fe432b8c6517223fee1fe88249be317ec2f981a102ea37c27fcc82710460ffc5c8440d8f1a10344134a938eea2a4a7fbce590d4a1a9c2aa817715753f163fd8fc49feb0c4c3f04ff38c7a3ea27f7ca411fdb21445214fe7805a00ac37e4fd992620c8c4304fd780ba241c3bc4fcf8dde3e427e5c0ef01ee05aa7d8c5751f622fe27e4c9a10032006c00b89129f8318c43534fb7831a03e2581c35f0186311a008c01116053e860088fa09f4700447d14f7580223dd25a7c011169d1e2600887889a2300446884e0f8022383a7c6c0111f192f060088bc096db00445b64afb80222bea761c0111d852f660088bd89d2f004474b4dcb8022372a6e3c0111b8d37660088dd8811700440454dc580223712044c0110111010e0088042811b00440464045802201126dec0111b79011e00880469bb700446ed4aa980222aa26c9c0111b2533de0088cf6972f00445cb4c658022319268ec0111a39363e0088d8e988f00446234bf780222fda5f5c01117d52e460088b9096d300445b44bdd80222f7259dc01116752f7e0088bde958700445614af980222be2038c01100e12af60088abc8f1b00443c64ac180222b027b9c191030a0f527b7c521095d3b5625785aa9d97144c27a4ec9802223cc5b489689d63060c0b44ea98ca2208a56ec2bd053d1bb62028add080a1bb44134e85830e1182376c0111d0a0e3c4798bdf11f2101467b80230ace20943c08b910f2224640c7890d046a1b3c37683609d4f062c0ed4ea1830a05aa742c8f3080a3a141898311104a00445c887911b42063c4134e858022101455484649cff0dfc6514cf1871e33c26ffc35d06c20e5c11a4da9802237fa555c49d092a2aaa6cec24705b21c8a6aec213041a2ab2683c20f063a0d1a4a8c0db12a1))) (q (q (ReplayFast.packedGroup 6 0x16aa2c5c3f5105913e681789cd0e82021c042808309f23a4418d86cd0fd214cc4e088551822162c4d0838b047e35ec4b080970842335c54f83711bca19b46bf87a3182e2a64236889911621be40cf8f590779304629989c10ce2335a3a0d02f139a14cc4e08855135a1d045c2c67117351d0681789cd010e021404184f91d2214cc4e0858b1342215466989d11f16361404b892111221dd455c874096a71ebc57882e1208d1d061c58961012e1d02448c533138221546c2838b12c2025c49088190c662ae43a0c3191e8a2a646bf8c9c8b1726c40438085010613e4748858b063226e4089902f139a14cc4e0885512c2025c490837f1afa2d4c1cd89a5042a0d1c06e80d51cf21fa43a08891114204240e38f79170a2a625a9d02f139a021c042808309f23a441bf89b10632029405180a10dfe081c10a89a504de08f41b783730836040422d8d5b02751bfe18c80a50146028473f834707b6033422d8d010275162e2e88087010a020c27c8e91205e27344d88ab10ae632b418c858b07363b8c4d2458b814a028c0508143028a040481c8caf06e113e62c58b5313a227243b586cf0dfe26e40418085010e14cc4e090490c3e38342ba86190dee1bd427c8f688b1726c481789cd0a66270442a8c110f42162c41c8a9f134a106c4d6838f1a31304629989c1205e273442a89b10dfe26e40418085010e2d4c4e890490c3e38342ba86190b6e017c82b876918221d9c30a860f207a007c0b4832b0fee16c482ec5a320b71b3482cc48d0de9304629989c1205e273442a8b5313a21da440d83db1afa020c04280872092187c70686350c6613cc3aa8abf20b2106c2108c10a0b340bc4e68533138221544b0809712422bc45bc8aff0f5e0ad455d50578b6e1d7c3b0900f209a20ec66b841b154226b2824c9b1205e27345a989d10a66270442a902a8dff40bc4e68533138221545a989d10c5e018c02f85850cce26c42db80a320ae0fbc19586ff16ce269440c8b050ed227241e88aa1201e162c3af500f828e14cc4e080850106021c269900f2092383237fd02f139a14cc4e08855010a020c043841b15e220ec3d086690cda38342bd8611079a14cc4e0902f139a21542db8819160a1da437f505796a6274429989c1205e273442a89ad1af618bc4d8882f014a028c0428083153e335c222867120ae0de4659845aa0af10841908533138218bc81789cd10aa258404b892110323cd43508d7f0eea2aea5a9cb531361415605280a3010a020c82b502fa05e26e44d886eb20a9415e2318c7108c94156558805f00c61fec68a85cf2006390c5bf84af20a7007c07c504f9c860442817c9b1209e40bc8235051883620e2827c6cd014e02943d087dd0ed230fa826c5331382021404180870cd219b470690490c21412e28785090d554126279903ca08f1b3439150458aea3832821c76b0d9e310c37b83db040e0d6a820c61f160940fe05280a104f207d413b503d8106017c81e801d053a05a281ec08500c223cc0b3829ea077120c2605039819a0d1407a89a8a063059c5fc4af3803a05a2299c5331372173457945338a661754579502b814e02940518819103a1da41ed87dd08c21e8420d8af09f7318e440e4faf8c6e363624b858e99e3028c050805f028a050c05e80fc99c30334080813c985730ac40444a19f5e128265ac5810fed32762138af098b3036c1a54acd8b062b325f8c22906c116663d78af08a6714cc81589cc8a672684558859913a2258405380a3012e02140418921010e1b145f886690cf627544da8e0d10a218942b3859101b2163c17388191ec217cc41b883b092e0ae40d085331f7130b63fa857f183b03ec1b04b3d89e6183a2cccaf3205627342cc83850baa26822cccc2d0b32209c60e89c50b32209c1ed8b3d0ed22bcc7c9878109f130b63c88b3d9046166632085988dff1d844e445b7967a26e437f89c5136a126c2db8ce113a12e7e1c58bfd01b62e7a601c48509812f9605488f296a72ac45ca4b3d80c61bfc60386ff138a16dc4e88ab10fe216ac2d18e1118b11bfe2db89d1167a1bfc55885b70ea3208c4e845b7956216da360c16707ad16de6018cb50b6e26e43f885a309021fac04384c1199516de5f280cd196a1fc40428083010e018c2db86df0dc213dc3078c9c8b6f32d405180a718061b044e0862f17ca03342c885b717ca32d405180a718061b044e0862f0b0a27143f880850106021c2b388191c1a1dac30889c90ea22d4a5f2c7eb196a300c3f885c1090a171467889a10146029c36089c10b4e26e431785b7010a020c0438be511e603143088e0d0ace30b440c8c05138a1dac4d4875113912f962db8be499e332d405180a718061b044e087f10b4e26e431785b70fd6028409e810b0b8212144798be58dc61b9c5f289c498b7222c06f4c51814a0284042825507060dfc4d289b119e226a2601c083010a021c3f88cb500c6300c36f86e109ee183c70686e311e6018415085b70fe61fac81889a1185a26e42e689c10982187c2e5881d017a03141ed85ab07ae1c244d6836119823a42616c5670c4a16dc3f986cb014e02942c880cd01b626a42c782e7103214341ed82b90ed20d84381822f0fb626943d08f270e4211a46164c03996a0214041808718a21b9c37288f318060de462d8e911b1a26e481889a101b601a47069039135a) (ReplayFast.packedGroup 6 0x31443d08af1106e337481587e11562106c3348e0d0c5e32b438787c108c218444dc8ae30c1e403c0b384a904a608144794c51866e27344ea85331382215c0cb89ad134a0e24060876910220d3427c89c50b6e021c0318ab118da1e8c4e487610ebe2a5c807829d095a13d468088f3194e319c3088bb3107616f406583191afa31440668817068931b606087690a66270442b85b7010a020c043883719ba19a4706857b0c1e2ba48268760967f14cc4e0885713aa03043b4834d09f227142db80a7014a021404180870e5a1f6c3d0883719ba2ac43348e0d0af6183c308847d0e26088c4798167153e26b21a8cae90c1d0d361a684f9138a16dc5f08710869b13e44e2872b0e5a27344d2838317c213e44e2872b139a14cc4e0872d134a2ac42db8c6d13521c5c10382291a02330c124825f069a1ff44ea885506a21f941b7841b084226c44d683911a310d465ff89c909f227142db8717045214cc4e0808500c21c8c39287a1098e1d843af829f209a1a9481c89d107f63bba1a6c4f9138a16dc5f08717045234041a68101167e0dca1a6c4f9138a16dc5f087170452340405180a10fee0d441a6813a998713e44e285b717c21c5c10389a10092092412f4c6d89f227145f08ab10b6e0c6463689b90ae61c5c78c85aa98db13e44e2872b0e5a2694124831906e60dbc0d2841b156214cc4e08c2b13a218bc62887fd18322122628c533138227344e88857018226c420d833712c2028c04b892113aa109c6c2881d07b60ae422f8e6702260ea2615c82317c313e44e287690f222f8260cc7a118ee1c8a5f0c9d1018330644d880c109f227141c98b270ff24152593c72b16251bfe429881881832f844e68087010a020c7488b27018226e429989c10c5e16dc3fd86ff1986301237fcbe1139a030437f89a0984b1cac60d4b27964e30664e68be1818226e42998c4f13812ec606d837d06892c9e27c89c50e562c9c3f78c2a964f2ec44d28be1134203044dc8087010a020c748853313820c5c1c3862f164e35e406d8961012e248460285971cf6125c4da4be181821bfe4d8839f0dfd2ec63f784f9138a2d044d84b27862e22461be8c888dff175c67840c189f2271406089cd17c2021439780a50142309413b903f04a9030629989c1010a020c02f808710ae306474886ff19d23534706889101f23be4060881b1d7a0f6c4d689b120620f4c334841b086220ec4ea48918a661bfc04380850106306474889a119d2270442b8d4d1c1a15d42d58b9d1762044459389d510360f9c5c288909763020c04280870a66270442b86ff13423064748838b0af20c640418085010e14cc4e08d4d1c1a206c75e83db135a0ccc5d88101199e30ca37fcbe118da13e44e28be11d1e088c6288207010e02140418c191d221bfc4d84e8f97c231b45f084f9138a0294050872d04f135c607a839506bd306627c89c50a66270442b8be1045e35c455f881b07b630641ad4d7197c213e44e285b700be007c25485771562168c2d585d101f208bc396871499d3186429989c110ae2062653c5331382021404180870cd219b45589028987f0e3c1ad4be1934a14cc4e0809712422f844e6885704920e0c61f8ce90e4a1c9c40d88190fca318c319863506e60dbc55c81a5194e1ff44ea4ce98a66270442b83830492258404b89210ffa275440c8d7d103618cc31a8c631572329c41b8af1084e3dea653c961012e1ebc3d68a9898c70ad4159825c987f2f844e68c630a66270442b89a5070609242db80850106021c40d88190fee186430f83171c1a0dbc20d8c3f13921b545ff872313aa1e8481a884e987f16dc3fb8c3f18cf13e44e285b700c20ccc198832b11e608cc7474c638a66270442b8cad103130fe4d68ce907c2185463389a897c3173c27c89c50e5613e44e280a7014a02140438c1b0fc21f7c3bf87c08ea31fe470e44f98ea2021c042808309f23a446318be11ae21cc463f89a489f313e44ea8d710ff230fc64a89a08ea32ac43b48ca70ea1418636686f4a0bf07dc11a504987f620aa822c49b040e40f62cb80cd06c540e629989c10c3218bc65689b901ea16aa819c29d0ec135c64e68c3f134214cc4e080a50146318c4e88ca710ae35c44d8839108ca40be1ed881a9ef303d41b04f698af62c9a6b8c9b109f22754043808501063a441bf85331382274442b8c3f13423da41cd8d7113493da605280a300c2017c81984649ae3329c27c89d5131a35c440d4ee3803a03f2653c4f9194e2752656c5331382021404180870c5e187c82289b8987f1b346318c3f13a213e44ea8ca70ded30fe63189d109f227540428083010e329c5f08c3f1d2208544d28731195a273261fc6cd18c6274427c89d5194e1bd42468c3f0a6627047b489cd10ae0e147714f699562400a771cc6313a213e44ea89b1161626b465380a50146206c1ed84611752106c4de89a496170fbc5854c678b6e15d42798c669b631ecc2188848995b14cc4e088571d7a206c4d683db161626c2631cc3f0d9a13e44ea86eb1562318c41187690dea12342b98cac987f2ac44da89b9187e1b3462bcc5717f530fe4dc86cd09f227544e88ca7187d2f8627c89d50dd6029c05287df0f662f826b8c9ad07b62c2a680c57f0afa23ca669cd710b1d32be18c8372995b168c6d885aa982f04140914c118da6078c37b47418ae6)) (q (ReplayFast.packedGroup 6 0x173c6654d7787fa35da853c38513b93e3e3648f8f0d7d427e5fb909f104a208c32c8fa293530e4c4d443b9877a0ee4193832907ca0f8c55650a584f61d82851c22106b542864138823213f1e5c7d1509d8c562aea84dc7ed21361eec3dc80191fbb10d47ee42998532006284dc7ed1fca21240de86890866006284cc6691921425e1f983f100e1425618c8b10a12720ac848c3ff07fa01c2847c82710460ffc5a7508d9ff22fdc845c3fd19ed326e1ad8c9b06c13f2e7e58360a1130a441e850018f6a1edc00b405f80be4002803c05f200d405e02f90169ffb017c7fe4ff980be3fe2809c05f202536a602f8da88023017c0084fa180be3e827d1c05f1f452d3e02f8b4e8f13017c3c44d1180be3442707c05f1c1d3e3602f8f8c9783017c5e04b6d80be2db257dc05f15f53b0e02f8ec29a07017c6814bd980be2f626e5c05f1b95371e02f8dc69bb3017c6ec4dc580be371200cc05f0031005e02f80168037017c00d4ddd80be37726c9c05f1b2533de02f8cf6972f017c5cb4c6580be319268ec05f1a39363e02f8d8e99ab017c66a4bf780be2fda5f5c05f17d52e4602f8b9096d3017c5b44bdd80be2f7259dc05f16752f7e02f8bde9587017c5614af980be2be2027c05f009d2bb602f8aec80e3017c0384abd80be2af23c6c05f0f192b0602f8ac0a10f0ae47f14ea187ae0f440da8ea0a10b15a42b58ad6a107085c57f82b9068542063c08762a0ff017c324864500e141f61648238a0f7060c0b550798dc21b8c4b1507780be3e8c412907585960d82773c05f00363b9a838c05f20e21a6434b8016a0e71dac224507180be1a6434b80191bba258a808c7f10a42148c2d54f9580be08bc7ca87150a424042837cc3d0fca0dca80ac05f202941b6164906b83221052834c0f107223682833c62f1609419602f878d0ec1418e4298c4c9dd7017c00d8eea9ed315ec30b8f690c1e415e0c28ca6a0ab02f408845e5837a1792467c4a3119e1aa2826c4bb0aaa133a81fc6cd042a1be281dc05f0c9e194c03850398c8a185281ac7650ebe0bd414f503180be006400b801b11f540ae3af87630dce40a6179829e881b017c2068822a033063c1ae4fef9fde2a1a807c05f10aa21445098da914353f6e3fc880a98fb0e7463e4fd9804213bc1504f7d80be13ac038864302b218427bdc33306622452552c61b0ace2a92653c1b3194d3dd624d84ca9e87057c1eb4f3b8f46285a78cc24904960862762c1d70d8d11de2fc85f3034611da755c27b059d3a5e18287dc9d1f08f48234e7b86221192731c05f0fb21f5c188856118ca2cec416410f821e0222715c1b9019537ee29e8eb69bc3108419083769bb7073c7484dc3839e1b0a6aec1971411347e02f86b503aa363c3ee40b7816e054268cc769089134062e985c099e30b241e84ce9981622bc1424cdf8dea204c2c74cd186422822667c51509ed330e514821513e532b60dc843a995701ac3334ca7818a05a260cc05f109630644234c7780be005c7ba4c6d9ade295c3128a62955f15a41078aae98cf104c30b860f030a147c3334c41831a106261cc6970f7a211a616c7bf109130ae02f80190036005c4ac4c1983722bb25fec2f909f3017c27c4be590a637ea5f0c38b17f92e2e4298ec495630cdc5584b3f8ae630b23c5c76f0f1526d63f589b48cc3017c0c080708cbb1974036866096171f947ec4add80563572555c02b15552afe0158e7a956320bc0cb49d5807a398a4e8c31b1fb5273604d8cd09393215c75549c58aee37824e0c54f1b8526e636a8c40936b1fc46ed49b1807e3dea4d6c6e7203126a63fc8f3a934b17347a141f1855e07c24b0c6e11c5524862a2903a8e0b1c1461c48f383ee2b7234fc0c51ef916de02f8d1e8a67017c5c544f980323a5a1a6c62f103903061198716814f0fd4413405f80be26d2052c32106e502861908b10812f10846f2405f80be26c2043c0cd0b2d02164768a9881070cc43fb405f97c2017c27c8cdf1389018e3fe80618ae61fda02fc8f3135213e44e2834d00be12a455f8c2b13a203043b485331382273442b80a10b6e258405380a5012e021403089210fba1f8458587a118ee1ecc387872d135a0a8c4e489a50ee21dcc79a872118323c9c60584b9047a2adc1028be480bf14cc4e08c2b13a202841a6848d010a020c02f808700c626e425686670c5e11fc23e858f0ace3834051c68f0c1d02865f088f313522c244ea89cd0a66270442a834d010a020c04389d1014227245748ab10f4620dc334866d1c1a15ec30740a1939a275459f89a51562273429989c110aa030447989a912c2025c04280831242021c05080a3106e1e843d7869f1c1a187c5c1c81d0d4e0ae44d0c19d1fed1a7e2bd9056814714cc4e0885517060304284873509f216dc4b08097010a020c04386690ce619b434f8e0d103a15ec30782b9209a1de43b088ff0f42327467e40a1939a14cc4e0885511e626a41a6848d014602840428083010e018c2658e33097626841c88c511c1a15ec63386690c1e11f465584ac98cf14cc4e08961012e20dc3548cff0f5e06746684c518cda187c35248f391e62744615cab1185523ce27c89c5014e0294060876911e61f743f0872d134a092460c48f38a6627044e6885713aa03043b48337069a13e44e285b7014e029405180850106021c59f8197135a) (ReplayFast.packedGroup 6 0x214489d519b8f462a0a8ccd1950fb9464e8ab90fb036a464c34988450cfe465486b801b002e05a403684aea32f0e541ae51958a32158a8c9d157232315d4791860ea2b308dc1675157a2b2104c8ae84b10b02455c00d518f803612c28c6c959123a462e4288962a30f461c2db515985f60bb48ac4a8f951e28fa8acd1590fb9462641d914aa30f1a4c30791858b02160c046499d8036005c4ce84b2a3073ac44155181840e09ba8bfc0bf226945f62c08583011545ee0cb8a1ea2e729fc530916f94a62a2c6db8448a2b3146425a514385da0bec8b990b285470a8c8a19171003245648bd86e30e1e45ba112c225059d45ee151914322e2006417682fb004212bc8b9c5190fb94566151914322e2006417982fb0aea456437184ab0ec245cc574860f00320bec176917522f31ac43ee5177907645928bac5630fb945c60de81b517f145668ac9170a2e715d400e85a7226a43ea8b8c08f2286008400e84af00da05a487d51598dce459a8a1c2a3004245648a186e30e1e45bc00c8165037a184c57484eb095945be19882f722db0a5c102516b886e10e400c5169929a29e28acc2a322b1459e17d82f30ec145965038a89143a0e245648a06a2b3008425884ad0dc61c3c036851322b245760de81b50c25456600e80190a6605a417986150fea081289ac18102d10a8e048913501260a8c2225133a27a2a248ae8a8aa25f284c4298a1c854744bc2ba91350126024400e86931546183c7d884e30a9205a403582a322652e9618d8ba4a2670084257870f0dc61cb489987ef108d44be010912f22b105060a08143030e03f28b1c6d50e45458612489fca2bf15ec6715159812244d404991590889457642b8a76a2b344d40488021003a45648adc16900da12b2896d12d14b145663498612a26b024c19891351f620f348ac86e30e1e1cb48995159a26a15d401084af0a26455e346860ea2ab024c0488442a2a71be46d78a17042a28028a8c44d0fb944f68a8913d150d4546428885514e9453e1c88fa69fdf3fb47f7514d929a2a028a5cdb31515452671488390df245128a3c7a3150145163d18a78a26b1a348a18021095a144c396870f0dc60cc404991350c25450e01084b0a283024c89951278d26449a89fc6f914fd44f64298a72a2772a046d78a7aa2730c543ee513794fa281481f8a1aa26b0f34899c253040938a63668e28a26318bc2c7512f89c612b2896c62f14dd44ae1ad8361072a03ea894c3191591449e30791258aea12c2891c51909593e160af818d07ad3a0e417801700361fbc3f587a10f46246468e9115052a01c483f912091873e143f484271d05124e0c781910c32005c00d87ef0926448c47d8321198225a448a835d071e240456484210ffa434a249c18500da401c24990d3086216da249c06b0fde06440c283d7054201b4803841b0c32005c00d87eb10322bc441d87690f4219a43af84f50926190c4b2449380d605bc036801b002e00dc47888cd0fda0eb40af86110c322b0c3249007031e06446158023083620ec338867322462bc4627881d05721ebc54c88c315720fac24983191d6a2b5c1b751238fde0de41bf835d122944860af87fb0fde15ec30886690cf61a442de85b1002e391c773912322420f4a891c01700820f6c80a8189031a3a442d3813d0632008c5f08fc8a243434c42a911f883620ea88ed0d3002e30ac7238ee7121a2334478803710a2206440e8b791afa2d4c88dc77505722aea88cc295222a01c40af8b6505360a743fd857b0c2e185433486911586401c869801b002e30ac20d8963222f214441d5115852a1fac036911380e213ac6e25111a02a3d0a887c1b903660f62886c06d00de105a59ec5811679442e20e841f153144261179107871e0d8a882c7f10b8e17142a58c02a207070c35381a70245440612387a70e453d6e1218f5aa1a3075c2ea839121a211945d4830b062243fc36186c70ac20144038818f028943fe343868321a543461c885d503ae42cc20085611ece1b1c02f86870d06434c185846321a21f72869c01921a543f624d8c35155f2c0475a8597155e163a494c32b125143ee2ba8fb115d2185287cd0bd06c143de6ac85aaa1eb1ed43db8c76a1e71f743eb82e905761cb418a50f187b642cc40e8fed9fda28fa2e4c071216617227cac72d1f290ca619487e8a1df1fcc1af50ed84462bda875c5730ba2409a874c5d121ca03d42d3851f19ee3e8c873c22b06c5439607a80669c3f052c70f50e38f762122870c04f04dd437e2d48d7301f14376279875ea1ab036c50f8f811481434686890d4a1b7070435450d9967620b286bc2ed0fb943560de854f05f6434e00b801b123943462a781bd05f60062163c7df0fae0b1c18a50cf915621ca866c4f3206914ae266852b09a1432e03884ab0b45432662380fb00d608d2863c38d00920482862c38d197d430e2ed903b0b4d4306114835e9efb1a047be50bf8736075c09f50bd865e0cb448e50bb8a4642ec230845d03160e7c03882c107aa0f4460481ab066619040b550bb8a460b1c03881851ee60f4c17483310f020a8285cc7630ebe080c14f446f8f5611ba85bc85515611726078835c8b87170c2e450b58c4a17e2859c403080201c271ec5671c7942c668a9003031a148403850ada15a1842857c57517f242b6307815f215713ac03850a98ff6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec8cc44b38b0212ca8f2c3831591478e3fb8da7065e0222259c01f09e612ca8f0ca07143a3c4c4f751a7832e28c2220c67d0d5a435c00d42a388820a8c0de868d00360bb417d91a6a387190c0384441a30e1cac8f080c9238a18f432385a1230e0a8c387851f0d1a46540de841b0e5a11048e191771fd60cb40458444a3c303248e2907f0c7a0a8c3499195108a06f47ae90d70b6d477e3f7832d065e36f2303ca5b129a2982151c2a30b0211f430380c8a3b73cec54f502d90a228c44f78a1d14c2036c1c5902ca39b063c0c88360a31302448e642a3a3b603248e286470b42461c31e85750e1e147c20d872d0e56470c21e91771fd60a8c1969188a38744cc0cb8a2b145e28b48e18a30a3bb42cc88451db8192461c38091c50aea46142cd864922be15d4490806319b6185a8e2cbe90191113e22786c6a313464c30b5187819246248e281bd0bfe461c8dc8a9723b3153c00d51d787c2282a8e7cde9147d4726859835ca313473c34681bd0192147c7a690290aea166c8c487fb0b8e31dc17d863d232a472483f8f5d087946268e786692392032481486470c7a106c8c444418882435e17d90d6a3ab29048e9c8531471473e81491c90aea473c8c28444a3a31e8441c51cf819240a42ba809315d2181c8dc51cd812611128e5c5c3194e185a8e4c0c9205218f428f91c5037a2114349919521ae006c25751c5a05215d406491b9003e11f425951b98192468e28f84aea31720745205185812206d45748616a053032478ac51f0969181e00f84b38c2e0a8e0c281b502d1032620d82a3019212cc78a87010e1e459c8148607095245c48c291a3231602348e251a3a15e2fe414a83c10ec2463e3e582cea30b15d48c2884510861d841e487f6a30b15d48578bf9052a0f2c3b08841176540a677783fd07fe0efc03885130ec9181e81481bd0966032478a870122ce181c151841b237a46c42a7801b2389181e78a8701096603248148845108646c43b0860707922eca814c4b3019246f4814515da02a0d8278ac4b322ba15d48c2882b07fa0ffc1e08f1500e146168c7915d096646148e480c9054645c48c5857508363c8c8d886150a9e0f3400d876523721fac8d1518f896646140648845231d472625980c905f6463e79191b0a30b46448aec4b301920a8c209915d204640a48c291b10a9e463a8d8c75f0ec61fc41e68614a30b0bec54b808aa053183c30987f1079a1d92259c8230966461425482a322e2032438091672052270420d91b1238b1cac8dcc01706a146c68c29171019212cc3809167054640a44e088450cfe1d848ca829f234b0aec3ee5029a2ce2fe45c0816900d640a43b087b30889461606484b30e02459c1519185037a270400d899ca30b0324259870105462cf44ce4b818b062e0400b4f21836a02242c18610933b46f48d284ac8967461415180c9096645c422282a3019212cc8b891850aea2a8c00d9191108a3c844ce84aea30b032417d8f21230d40b618d83448967104c8ae91870966461430789c10a9e40b44cec06f205512ce209899d0036185425987f1234b01bc81a518785f6378c81540c9904603221a8c91d0cd2456c41d40c986a21cac15183510e1e03248d291b10836461c8dc91c50cd2456c8c59193238e16042538615079a0f040af807106220b3a8e3c83b1239471656691c10b02258c4ac891d1232470e428894ca3832b348c9860ea373461c8d88442a30f10c48c351a581260bcc176917d15d2408c30a808b0782057c25391b4a317005c2a390238b06408a8c3d1b1086e461c34985b6a30f10dc8d88acd2326461a064c823019145de8598c9f865e327a064c3510e5603228abca8319f628128a1c5cb0b82175c34f40c9819246c4222809315d20a8c8be91a506a21c3c20d91430fde183c30a917f1fd645da8a1c0c906a20a8c20d9157228645de334872d0cf644cc8bb8197063228228a1c2a306a203248ab80c9236211140498ae9054645f417d91a506a21c3c8a1918b22a219ec8ca518b86c645fc30a5157a36211148be870122ad407e80f89f2a2b744cc33e90d30036005c8c58c2a819346941a882a322b615d425590fb01922104421860f15d214f48c9815d235903268d8917f234a0d4438787010546455c3fb8693108a19fc0649195066a42cc8a88362a2b710cc8d8870122b646e442191bf8c1e46f6289847d095946ee8598360a2b715942c08583230a464c4ac8023091a456c33f91311c8d456e8ad8612a3731a3c8ab51a5a34a10f28dbca2d14320c6c1db51b5859e01c208dc11b124d46968d2884523621a4c33f919521ae10ea8d9c5810b0625a28d8c09115d2457258ccb19126546be4a68a3ca34b0a8c8d285810b0645f4044843aa34b184430781b515d2024c21d51578fee184430780c923250d46151841b22ae15d48b8835121f6059c1e0882b2326183c8d2842d086246aa8d6cf5d00e146ae334867b0d1a434c00d8c2b12ca214c41d51a5a2ae15d41a882a321f6059c8c9860f22e24694221803101260bb48d351a98f4620fa8d3c67b2331469621b9186a347173c6de5189891a46228c9cae908fa0232661ccc314110d468ab917123260d4422251a186fe28728cfc09305f60bb48cc5189a26646221a8c2fb05da0d44049919922f243ec8bf8f4aa33b45fc87d4351a2ae15d40498350a277) (ReplayFast.packedGroup 6 0x497c5fc9179232a15d449e91330cd2482c90687610b0a178c8d285d10b621fdc18b9229032e0cd44998973135628b451089f3144e28c481889db0152379c41b8d7d05a23bd4930c9411186495643c887ea45315d48bb9254a4171edc80080192062434c775924d12c51ac68da8be70e0226742ba893d0e1e1ac48ca920aa36b2f9c380899d0aea24f4255872d0e1e032492d9195245246d48a49260a36b023c12985751dfa24f426087cb0eb649840b181b3035646d40448463216608141d487ef16b948a6396808f04a615d477e925d0f961d6c91492618d222fe2914c163236a0224208832d0409482e905925ca2f345e47ae82bf0622482635a8460a2f30a7c904830b22f2169a358c575127a482c3b0920d24be2fe435885a7245216da358c6b124b9497e91c8dcb051e453292ed0f30ec1496e3408bf9229206ac92cc7c90d8926765f38701237a26743af87650f6a0a642bd8efca36b45240ac875b2369495e0bf8cdaa4ab369c85e88fb011610841a8525381e6430a49ec4f112794946147924f86060b3a926c3210706483a925c18319b54926278867d0c1d491e30886150d262ba2922c3bb076a490e0d08152a37f013c1d3826e95473f7c551512587760edc16e82869fbf1a5404880c910961fb47ef86110a262ba43d99148954703248df8575154619fc307867f224a48fe3d9884c954746fc2ba923f154646545f387010f6648343b087dd21e60c44185829e90fb060c43e523fa37e0324347923ea4830e9409d523f8aea4494307523b876e0eec20e841f050624dc4bb8a9aa37f032491d91bea26300647238c2b2262008a91dc68f247548f642b8c2aa4771fb44254e85831a3a1291cc06b02ba022c14f523781b6164a91ace13137d48ce22e846107363022892cae9224a1a4c42651bf8d1e46fa918d0cf043148be2c9817b0b1d48b605e8042a4570e3c1af5229a44e13ac9068761051e4822913c75f05ea1d92912ca9f1451488e1bf8344a443087c102521f945e2a7c545521d851e1d8290dc22b06b548661ae826b06c146468c890fb036e169a892c54915d12f9e8928be6a42f118422e83911d4d48568998196a4270f841dd52118b8e02f46de51a58b4e481c278920d234a4822907c4211591483637382990ec12f9e8d18be6a3331b9c149876497cf2f9c399918500da01bc28984b123f218549038efd1b6a00748008763053e169c049830922f246628a4c15902c64524038520b8f6e16da904c071053e03b404552078c1e06dc30a51499d3a0222668c31919a12f9e8928be6836f06dc8bf4be7a2922f9c4115149a3f219ec8fc9149240b44cc334848d23fb47f48a551ff870628028fed1ff23fa20ea901c421145d47f621091fca3ff28bc7378a82a3fb28a46d78a2aa3f33c8c257851f0c1d47662208a40a29344948a451b9842a286a5f3c64717cd467e18587dca29b005c0b451499e4612bc258873300da146428f9039224e3f7c0b480170f7640a618487dc888328ec5828a3c8193110439580c885470e4c1ae40c9819240a41518441229a16048a48fcd08f618f48cf859b227d46ae33e8550a29b1104064851f1ff544fe2ba90a90ff645342e34237865608da7fdc72b095d110615180c9088221067fd8ac2888344fc38782a3108216048a48fcd08f611f4064851f2356190c03884410b02185c1e683c1059e1f548fc51aba27e032428f82a3108211f423d858122923f3425491ab0cce057c30b91fd085a1a3400d51ab8b0210dc8dc801b0a82157c30b81850ccd4526240847d0b021d948b38a97079a185c0de91d8a27f2104240847d05460324814907f23f6210481480c920fe166c23d847d0b02008400f82a3091a3f348af8733061e47fc83f83f1085a106c323863d226638a48d58617079a0b3c1039149227d48061bf8a14a3ff0324814884108f618f42cd85811f9a457c8fed19f088547ee14a8764a3f30b3c86b87cb238b154400d51b9886e10e400d86930f721542420c0c90a3e21048c2c72d095d45363468c769f9b06f48c2484181924714323863d108244cc83f85a10546147c20d91b90e1e45747e683f106220b3c14a9165229a47de6f391f590723cec4a691cfa25228028b2ca1d063245927e6c0c9238a18f44208feb233e473c7e68442a3db1a7c2e14237866208da87acc7721ea13c43b151cf888606e40de85c2908346e439680c9238a18f432382a308622104421d1f11481210615180c9238a46e431e84310b42147c387915d239e191c83f8575054610dc129870f0e0210c4064861923160f6c8f987f71082210c8ca87d50a7a47b416751f386660cc44b448418862106c3fb884121e608141eb8167120244a448a51f1947e47be42b8a38a2bf1a3c8af515d865645728f6c3cd0c2d479e0dc8c76a30f0ea423249c1958621161fe8ec2854703248c387010546459c4e0872b1089270601084b3138206f400d4845819221142ba8be8908b03248e2863d1089478e0de84449fd7166c5f44845908a0a8c8c3870122ce1c3c064841b17d216842cd8647087a11140dc81af1fd61cb48998051032e04f451689f3141237548944feba3c61fbc7f548458546461c38080c923ce17fc422875ea3cf0a8c06484b323ce47ae31e8be8a3d328b46608a18a3cf032415184b3238a41fc15191870e021ecc3af876109e2)) (q (ReplayFast.packedGroup 6 0xccc7bd829b12c6010c01b88cd11e22404044891d122e25641a882490852109c41b87ad19fa19ec5ae896512263cc410890c4a50f408c3af8c8d12394486380912715d215ec35880c9231e491c289860b100619a4890928586660f0c48e8c8d0ec14486923860b127a2ecc1ec82950536448403852478c2a0f1c3b2518f8af61c0449e86b10f6619fc3b09195052a444c1f9925c90070cc440151278af6183c2899185224e028c57486b10af642b414a861102ca183c27880c9091a491c1e88ba3046e463a923cacd15c60b2492386e71bb2372400c5247922a243481f8900a01b1ecc80651278d622ba42bd90ad052a1c043b0870f231e2ba4358857b0c1e13c43088165215a0a54380876117fa1c3c5668ae307e2352c4b44ae99046491c574912724eb19ec8994ae9a24e2ba4923866924ea12c45b492839e22290a93bc7a3140149d62bd86b1248e37b477e92750662032493b928187a20a5c93fc68d003149de93f91850a3201bc574912701461ac42bd92471bda18540af8669091a10641899276a48f2ba42bd91f89d0728ec89b8daf1d05449e93a8ae90af61ac4064924702ca49fc791912700321eec14b824f06120bf293fcae90e65467e3dd919ea4fb49f45444ae98e021c3c93a872d0d6215ec5748ded1dfa0cc4932868d228149f650e8a6113de0c645f05141a32a44c2574c3310c1e49ec5748291228149ee30786110a26057c03852758af61ac48e086691bda408c77e808b12321a3c48e87a3106e208c8ad51eb8af61ac485691b987fa20aa741ca8114f2285c50082151cfd352e1488204930b46e45024803853a0f62051c6b101920cac05188030a3e168483f90151a964572401c0a30aea1ac4195898510063a0c2cf8805100212bc1af87f700de07e439882349d07028c2ba90270d6226144018f23095e47e481c87fb0d1a130434f85c690070cac380870f09561fdc4019016930b1ac482480a30aea12344c2859f1d063c8c25791f9204614648f59274a4f30cac1f7914ea4eb0cac39992751c5249e410382210df2243293cc7330cd20d7c915826d10861a3c93bc7dd191a452a93ac32b135a243436686f9040e48ac4b4526fa4e228ea8f5c0a30b9a2612741c70f1ccf12ac8ae49859cce028c2ba85a701de03dc06690270d624124064848d130a49bc2898efd0c1e19a48f5896301162564046896510ae34e48698dbd1d0620da8f5c6b1014615d424680c92092409c2d380f701de399c066898524de144c307804f0e663bf434691eaa4e31dac51e526f8656405403883d105220a5448689591b5e24624c2c57506561c0438784ab0e5a372c80b901505520de41e88291052a258c48b8037119a23c44ac89652382244c480891910ae19a436a8049218e3cc48269101130a0492733c0a30d62412406485750b4e399c7919264a3d70cac1108019052e093c18483d106aa09ba733c0ef01ee15d419584ab202a01c41e88cb1052a0a34148816512324704334867f22b6324448e40a397d21ac419580c91cce028c2588701133b15ec4ce860ea2db0d8409c835a8147028c25851398c5e296a898c01915ce372417587dc9fbf1f0489c4c1d96a62aea573d16d0031028e38787010d620324733902320920cac39684ad00da01bc28c8609014630742bd860f0d1a2b9c3e08dc901152b9e87991390fba2b9c0454c1da04626b44b440a3895a14648f580a28c130cac1f78f7f1839028e7ef86b120460324246860901452b9e17582048c1315943f691b310961a4c3048ae7226147ae33f86bea3271ecc8894e678656144c20990150e1e0f44658915d02ce198414a829123251ac63588e6719b63fec791851f0b9e47aa930d145244947ae2ba92070b4d45a62109168a3bf30bc4f851b58aea481c87d8ae9012245fa8c5c5df16fd399e2588cdb8e561ac21ccc36106b60e6407d4be78fea185477e8cda8d631ac45f3864717d12f9e35891b517ce47ac8994be7a36a1ac47f5851f17ce1c3c246872d17d2168431e8e67145a485451f917723760cb44b14e678c3241fc31e82a90aea16142f1918b0622477c0cb91a7126625cc4d58a2113e628bc5138a090712207440c8d851bd60f6c1678cd124e60a4c6be8ac911f6109c05492611ccd477e8ef91baa31718648c58197233a28ba8c5c61923be0d841ed918aa3af13042e151b58d623fac0648d38a33b2a8c40e4d398ffa457c69c854d09812a8e8eb8a1e933b16c43fb46b190462a8c5f3848d0d62267439691b5233a49bc938926ca4e7065c80f5271891a4674937913324d549be89989d312b6266c5188a891516281c5298a77242a43ac1c18249064227bc5648049218a107c20e904d04c2134454c8f350562155c55c526ba03e499e7379266a36b2f9c39686b115461c3c8da926b24db2a0467d8a02a4d746d48de9265226615ec93486690c1d49a664892679456493450051b5891a46f49329133234e42f48da52658af619ec30751b59516298453b862f0b2e46d440e52638cd21b0a92fc5db204d48a62a584c0a33b46747f9520ba16630fa8dac3db169b03341b040c5818a010a4cec6b101222ba44ce84c1236a15ec5a651b58fda3bf28d2ca2f144e18bc511499d837626728bcce3313dd26760d986128d632a8c5f3870f0e020324246872d133a15d4255893d236a1ac49058761241a) (ReplayFast.packedGroup 6 0x1f2c520881d07b60b3c154846704f60a3401385270035009e40e8a3d0daa458c74487210e9a137446f88db11ae3eac25e88e51db214ac2cb802702f2302a7d5c24913f13a5e2c0861702ca3a5c7d58d0d00353eae2af91aa9d2f1f5418291c49d070c4484b846108ba075c1d440a381460ba4209851f0e563d3485446b1a2ba0cac15e927c8147028c209859b0a3e1ac47a6915e9a731ecc54b4c6b8f722132358c41309520324051859b1a71120636a87248147104c31e864720fe19242cd857505d2147c30c80c909023d342e087eb014611f430b91cb23f61ccc358913323b11ac618790972465028e2ba82e90826166c28f84811e9a17043f787eb0c8e41fc064848d0d62028c8c2900702ce18146fc91fb05220f441ed90971d051206209863d20fe166c2ba82e90a3e0324380870f0e5a12a43588c6b0c2e059c0b284810fde37e4148820504a6024c8a04df9808e010c2e14c6b8c0a248480385c095c30c4484b82ce89034a64199908885d3104c28f82e90902271639584b48903120417484130a3e166c2d086470c7a1fec347869123aa3fec00f904f13891a5615f87648bfb425c1ea448185d2104c30085fd0a3e1864064848d0e561cc47fd8f4d180e12d4028801f0042166c32485a120fe191c31e87fb0d2244fc4e287f709020cd45bf81111f5631aa240c28d065644dc65983d485d3104c17486410d2a12042decbdf2515120620991210a3e12d41748bdf147e0ba439685bd09020324209860115864a54570866924d21a546fc82e895c30ff4570469588260ba43208ac30b7a1a4c34a91951d2e006a174c4130a3e448425a867b0d1a4654240868f226616f494a84130a3e448433381910316180433480c90e5a4a341ea82e925370bd43ee520583363fda890d121082618f4323859b0b7a12a4240847b22be4812890c0c90826180483f851f0c7a191c2cd85bd0952120423d8669091a457c94a9133051a0f5484b9120890316f424084130bfe489c94a45bd88260324358851f095a147c30090071fd617f483f929b0b7a3e6294dc33105220f6294cd089066236f22dec3331b79104e20985bd08fa16043075297a49e286a94ac68d0d22006a949c32b0fed493e52f8a0514fa39944f651fda27229c28c8c32b07de0e4c8c1c3d105d21172785d097249e01c2400c28d00e116f640085bd0e56104c23e8481127a160400f8f0b0b02173c3959190a2a7065c5174f0b896a01b47854801904619ec2de87310e56104c240847d0b0203242468615127a460c40087f706560f1440285d71812117c8a951d5a3aa290a8c1c5bd0e56104c2c0847d0c2a120449e873108f612348c187fb0b8e1a7c5df9153947638a48a99136a30716f4209847d0b023bf423d801f0ff6413c2e34eb1878a08dc1674db5938e23da2dec41308fa16042de860e8cff293450090c513d116f6209847d0b02007c2de867f0c2a3bf48c1467fa3fa16f4209847d0b02007c06486151dfa36d4758867f02fe44cc9498feea3fb1a3c8fe528f947649c46d68a3ca3fb123406484130b7a11f4240893d251e19a48fe52938cfa4a46230830b00354a3e00f847d0b0218546da817f1dfa3ac4334872d0d1a006c946cfc3148649a451f528b947e290c42a8a388b7b3fe42de5281941e08544fc45bd882611f42c08efd0b7a49d433fc6930cfe006c4219195233d16f634785bc9d2f1eec74b527da02a0f42927c28d249d47ae8a28836a31f205c2cb4c99870627d22dec67b082611f42c086151dfa120449e85bd0cd21234399914b0d1a006c8ca8309193144c62a0854f0fb94486788914a8b7b057c3348581003e1c3c254872d094e0144038868d00360a3418282cf07b640541e283f101fa422433d91951f561f742d885bd027a1e8441b927c927b160477e893d244e006a258d1eb14e1104e209857b2242208c25850898e021fda574c7f91a6d12c657486b1014615ec2099089231e37b430a83c502be3bf4811872b0e623fec258806f0a32106411d868d22621fac70e80f91a29463e3478ded231d422657484130af61ac40649281238249ec1989088a5031a3c6f68efd231e0cc49405247992228028f5d16117fd463e3989023224f246448e8cfb12012ba6209857b15d2448630785131ff52ba606486b1251a2ba2806c3cf0ec93e863b283cf0fed2ba6209872b0d623c8c811890d0e62240424680a3207e2452209d12115d215ec35880c9224e104c30890ad23d60f1c1f8900d1fdd104e06486b10af62ba48909127251a463c20990230c2a3bf404583c70ec6208c3d9915a8827144c2098fa1212e3fbc33f8842a31f0324358857b15d2448489387011046463c9238fef0a26425a893cd43105a449c56690ad12c6256414a8851201a2472893cd43224e408c77e896312b2022c42b915b0cfe2592893cd430c160f4c1ea833305361d6c0448ac722b5448606486b115d2449c94686690af64a2c89091850a26408c30a83c70ec61e843d9883712394a364d6860b10054a2e893866915d215ec35880c91a8644848c2806d00de144c28c90231dfa022c04691930fe60f443ac928992d24a1e18987dca327464c8898c8d21a5350e1988d42a2431ccc396870f0e02449c574857b0d62028c06491211dde4a1c198829d03fa0812943c93d0d1e130433492870c1646f41e983d50fde))) (q (q (ReplayFast.packedGroup 6 0x7740fe861102ca057c3078acd0fee455c26983ad0bc6219438b897915ce01c411984e303ea0064216830b07a20bf41ed87a1103620e441b81a909621c0c89c4ae792f20b2411383d1083610b465284ed003507f6174861922ae20741ed91f7083607f43f98c3302ce0f4a0fec2e90c3221940fe833101810ba60378caa83fb18648ab881d23ee106c1ed83d3030a199c03784fd0836186440e83db07a225e41e981650c0a059c2bd8ce703c207f457385270c32206440e82b909620ba44e3898f129e296c50b8d7d084e0fa475942e98836186440e83db07a209ec2bd87a30daa26e45ff874d007e12dc7d584710b962cac1744ce785420b44045848b096e206440e82b91372271c4c7894f1402296c5388a17187a35f46f583e91d6a1b6412d4c338dc21b8c0458d4e90cb1fac3f7871712f2455c40e83db07a2106c8fb41dd88261cb42bd81dd0c1e134c43249238fd6336c2e548ef846208a403884e309ce14440458fde90cb44cc1d681eb948646bc8ab8f11106a28f436a8a3313722ffc3a68745007e12e48b08fab05c207ac1578285165622dc49888648e072ffc477862f1f5507762bd84130e5a009c0ee892306561fdc37086e30e064734333806f0b7e059c66d80470b95248e52181dd226617bc30c857b22ae46bc7888a3d1032106c41a86d5146626e43b88bff007e12dc25d84b922c23eac2e58c3319b62cac174833123e61c5c119848b09ce32aa174cc330bc60f4c1e8860504f6122c3a6804309ba07844718931001d07762bd913300a21fac3f782e90e2e081c49182290b7e07746738f43a3562a222dfc6170a2a40542daccb107ae0bcc15041dd8fd615ec0b381850c0a059403881dd0a3616fc2da848b011602347ef45bf8fd637e424585bf027a0d5c0a14ce78c320eac8ab881d07b60d740c7807101f614545d049238fd61c5c3f791330bde248c4bc8f428827339c7f78413159a1cb4013857b24ca457c308892102be44848e2514190a2297c5028a5113da0e240248f54a2431fac38b8207224208c4114807109ce4632890d1951bce42245308a1d230a27ba844c85122ad339e8448413159a1cb4013857b24ca18440af816522be4504195912119ce18228a0d265124215ec3089141238b1a7c2e551418fd61fbc38b8207232a45048d5ca0714a627bc12490c4a32b29745018a1913d6461e1bd9185863232228afc5d51ea145066f391572282106c8fa514192f2081c2bd861102ca4994269869d075a178c1e883db0592425c40d82330a22138c0fa86c50032075c22b82fd0f4220e441b81a911de2804124867e91df1b545ff89b90e9a1dcc29a8f970cf223bc45b513f8ee62aea844c413159a1cb4013857b24ca1844490815f02ca422419591210b96336c3fb51218fd61c5c1038231045201c427184e70116258c6fc89171202175412490c51f914226209857b0c2205940af926512422b3439680271246172c2e085d50221248e3f587ef0e2e25e449183d108363da68d7916492470b2420c44138826248c7f74d0182ce2a82209c923082533262af844e924718fc32180710e5a009c2bd8d011ed20cac11891bb0c12059c66480bd1246185a7b4c57b0c7e190c038872d1ed217045ac89210c2e059c66d87f707963a0a7b4c63f0c8601c418890970d7217548c34d018af618fc84b864300e21fac3f78717044e08c44bc8e8307ae106c21681670c0a32947b4848a994b24544b18901070644a2209ca41004e1cb431f864300e20ba42bd8413202a0cac11887f706c21b84371922d0b9624845d080468827009c396863f0c8601c417486191a02248451e8ca50836104a652d01d096e20741ed8a3d0af6185c0b383d10fe60cc438b804704a20b0c25f80a305fa1e84652501d8af6185c0b38291051a011c7b4c4bf014534062bd863f0c8601c439680270b82172c35b85d51a0206e486b84429a0334043f987170d3e25e478ac2c907a9340634f8f9899b71b84371804285d31fac3f78717044e08c44bc82c907ae0f440b38605036a0ba2209c94d14850ba620d87ed0fd6110c045848b096e45944dc8a3c8147160400d81650c2d009e05180271e2a104a07ec7fb0b95009e01384130a3e028c4e240c9857e2092013c4130a3e1c3c0138cdb08fa032400f864d0b020ba430b816917be06ac653864108f6028c2e591cb0fde178468080fd0e5a343274bc4211485343602892409a033e8c8b64c6b8c861ae47b180708193009c66d847d05d211ec7b4802719b611f42c082e90c2e007c209818502d206ac051851f0cce01c423d870f0192340454b8ab50f921f2c15f86c708c23fbc28f81850cce329c30c85cb0baa1fbc80e8c6b1481340630b818502d2023c04887c10a3e06143338071194e18642e185cb0d6e17543f78f5d0fba40747f78a41058a31ae1b0919c908b1fec68043058d761182013c0a305d2104c28f80c90e561cb401384ad109600848038c6b04a206140b2801b00e21eec1828d0c804f028c17484130a3e46f4256801f0b0211ec30b818500e23a5c42280269d2f1c3c8ae901701f604e409485c2804f028c209851f237a0ba425685810c2e061433380710e5a03240138e831fdd009e05184130a3e46f417484ad0b02185c0c286670d3a1c0403891fb02ca11ec010872d0e1e1864064848d0bc609447418e970f42) (ReplayFast.packedGroup 6 0x104e36f885f16be434c0b2860b1006104a305c41b22c9104e38b83f992f23c5411943518826021436f872d004e182c38b823104521a4433486df16be217c00d801722b60d4420d919302be0fe465845c987221722305c6df16be217c4ca8669156a1d843b287a10c1633c40de86811fa6200c1ec9133250933c6334801922b620da209c0850dbe2d7c42f872d004e104c635816519e20cac38b8231045215ec308861717663df483f84eb09e6401c3338963195706e46554cf18dbe217c5af8c6b0e2e059436f820712f22ad43b28cf109d608cc0388d4f0662200c7c290af221e10bc0d78d0d2329353e4bc8cf1046601c4198819107ad33c6164822707ae0ccc4b14c6b802e3b9a209c0850dbe1cb401384130e2e081c118822918d644cc4288607159a339e59e895898d70cac36f8b5f10be15ec8568c6b140a294461581650492185c86284eb09e627b40388089021a32ae0c780ca8827021436f8b5f10be1cb420991331fde21448078c2b02ca10bc0e78b47037e040408691408827104c0424ca5883647425afc7b716bd31ae85686070c320cac5d986df10be1bac40c881d05720f6c8048c6b02ca185c65883d709d610bc3ad856324b931ae303907f0c321cd400d80171c8e124c47880371bd635f4333911309fa1e843bc8af111fe109c67e46078c7e470a209c72d004e181c2094c4d8baa3b12303c6df10be1c5c4bc87610f421edc303841b15e229042178c2a8c0f25e42bd860702ca3132209c6df0e5a009c65287170826379c1038979148a28343b087651cfe0c643d087c909d620e41ed8c891466106c4ef915f18d63b12652c6df10be1c5c6f3820712f232943b08a0514361edc1248e7f063230ac1b783db02ca106c1ea4ca58af6217c4bc87610eca1e843db84eb15e2106c62681650c220f542fe85ee989b25e446480190fde2f5e678823288271b7c42f87170826379c1038979140a286c1248319156a0dcc86284c1020227b42ea85c2970724842e548c9803631dc7f0485f89e21ed43af44138af61b7c38b89790ec21d943d085490f6e13ac4908af10836217c80084131dd5217e0b28f151ef9104e20d8979040e43d400c85c3049208cc2ea90c51d062772042c08524ea2324529872d150a02140138ae30b0a1b545458a071512256c4e986690bc619ec346869114ee434c1688cff1cb20e0c1248c3d22c614dc25c841321ca27bc02490c510be0982573c61920fe207435382a924092b8e50386d514c24404545899b12b6274c33483ad0cf629dc67f8e590c5e207440c86a70ee63fdc0cd9087066e45924d0c42d1f8523be1f38f2891930214334872d004e19ec89988c9065623bc33488370f4619ec33492350af6263c4a78a83149a29c42df85a30b5616c407787f70dc21b8c48c48ef810a19a433d91330985233e843881c919349b426186eb0b0a15ec41b883b173648d41728f3b0f46263c4a78a83149a28045388cff1cb216fc2d185ab0ba203344f490c700922f5c0d288cf15321a8c55c886587ce20722dfc83b106e0b9430c907f103a1a9c15489a0898720dc3d1812f907620dc1729235131e253c5418a4d14b629c43178b83189902163968027010a04bc5038a850daa2a248808a530aea16142f18249187a12dc25d84b9082643942df89ef12462b448624413940e092454483831336274c50e9165063232bc58881a5016a49520fec7af19f904be0428575004e104c2df84c317f2183c2d581fd025d16fe1958575003a059c56680ef0b7e191433fc23122b9130e19585750c8a41fc80a823106c21c5c2ce87eb098507f604280270826439439681fd149a28044f48249218a081c38b86e10dc6246456680ef0c8a45720fec413065607f489980850aea26e44a684b7083619fc00e8167159a3e642df467f810a009c87281fd0aea1cb44918717046241fc5fc860f0b56057c60488ef06ae0d6422f44138e5a49b404281fd22661cb401384128987336c2e244138aea104c4a684c308360ccc0b38acd0c133e6483f44138962379c5008a17239e0c641248d7d084e0dcc08086090ba2168c20985c48c132804526898f138e27a433f8049042241345868260898715d44dc894d096e106c491871712f2181c26185d10b46104c665460797f20f54164907e89873be434f85ab0b96104e30c886483fb02142ba802703bb18f42e685a2825f41e438b8231045219842738962810b077420991330e5a0eb4013857b025e0cdc04289d312b629845428a77140e294c54582490c5e1b5440e88190e4a1dc4843817902ee165c26186aa810b44cc9368085159a183c308815f0c1208c4114807109ce240467d8918810b12c48ab86eb0c32207440c8deb0572021420d88390c0e20ec4a687af0ce6271c4c78a4d14022a641c1824906de23b43f38faf0ef1021617483ef06561bac55083d102ce057c30286091866199c11484fd05420b44045848b096e26e44e3898f0ef235f4042412f882644cc39683ad025e274c4ad8a61150a29dc5038a8b143a1b543178d85103a206488082b90ee22ae446481fc8e07082c18e8e7283fb2a2450e8a07071245942158319049206941b9412f8e5a49b42bd81dd082644cc396802703fa2b343078611124204bc4918702825f15ec3f783cb15c617042e585e1025e04c422f4703882644cc396857b004e)) (q (ReplayFast.packedGroup 6 0x4372959c57b02ce0ccc1a88b6507b21a4414d80169bb31b9c1988dd8a5630ccc1a852af935a059c4b152ada4fa41444e5899312a61e843d78a99157205bc03886671d3a2b344b152ab810a1cca857d07f215d4aa666b8a28a54f0a4c11252a5995601c2951ccd7144d4a866c28abaa53f186483f881d052a0f6c5d1513597f22cf45ee8d27229244d2775d0150656106c16c4559802e3baa24ec6a70d4a067467e88e50ab2127428486f4a53b3e8c4154263841a098a94ccb9b1c4a20ea946cf351c494a1651383e51c494a0e05f8360a35b363c8d6527f8f6e0c2c2168d1f08c149f680a832b05b30f4c1e8815f24cd0b5e16c8af105ae0b8412e526d8f06009c92e49818dca2602935c2470f5e411a934c50f0de9499e14a8070a4bb1e0c275863f0a4902563ba809520c1495601f803d0e4949063668b53106a06a48238721007a14d44425205958642b28fbc6411c213ee61f48fb8a3eb2da451e51f380ba2ae44758a990ab206743544c8b891a322c013505f857a417a467d0630c5e33fc77888cea39f12743ba86f4a397190485051c78a623fa28e1d0430fea44828d5cc531b5e2c1462189b916a6253415a850b02fa3e1a8cac53508e612f28c9cbdf147546364dc853517fe1e2c61a894d03520b847c38a9901ba341c7518c84a2cb3e5c3a6515b842a314a8a0cc2f13fd4486582841315dd07ae3d18a2a810b07ac5ef808497bb03bc6934085948607ac0428bdd22424a2a89cc3791dce3752777ca9f143d02160f5870b0f22021489c91410dbe1c5c1188229158640d477784eb1f4545068a08e2303d545060f58791010a2f7c3969267143d44e60f591210f220214396870b24e61e4436f871710463b0c1648ac2a2431e4432088229e9f3d3c76b500f90b21fa27c6c22f0dbe3e3438b4ee781e20d8a568cebd160e1da45684c7b87c23af43b48c7a9a7f0dfc506499586fe283a0f5c1eb0e161cb477386df0efe26545188a071a7e1c5c1188229206a13ac2798071217a24742c1815d01d6032c0808a8906423856124838306e534fe545872d15121dfc3858a07143a28c41f0831b0dbe1c5c1c48d3e932b3b9c3bf86df0e5a07ac38589950e2e08c4114903509d613cc0388e15140628b44b18583065e057407580cb02020c84124810b13d60e041b94e158e162654773877f0dbe1c5c11881eb04521cb470a4cab8aea32aa70ac207206a13cc2758071201e15ec70a890106421084197815d01d6032c080810b1baa0dc270ac383206a13ac03884f3040e38548074cab81ee32aa887c57b22662144303867b12b243d60ae8610a1a3040471a500f944227cc47d8f290b060cbc0ae80eb0492032c085825f0092276a4cac1eb0e5a2654807507990d223ac83c500f945a2864501824908420dec6f24c7b876a20e413d8c7a932b07ac773877f0e5a1c2c4ca8fef201e21445178a0506360e24844d203159140b61f0831b07693f7e1c4838d13b13b7e1238ede932b3f7c36f8995153d3f7e6688de716d61b7c4b989ab13e628241248ac906e6109c7ef89958f4226543b04fdf906e1c8c793872713621b5c42e80ab1f0b2b441a34ee78e5a07ac7738f8522663fbc7ef902d146141e626684cf0a0a156a816ca850daa294c5038a891336274c8688383049227bc024825f04c2440461e91631bca0ac429b841f16193f7e3968fdf21122a1a7efc72d10a249b27e1c5d502853e160f5872d1f0a28c454286d514a6281c544899b12b6274c190838304922b2420f841d1622458c61e83730f4a12e405a910b010221fc42e88bf11260a0c0f9820902120c047494f8583d61cb47c24e8987c60f941d78e891c493ca61c189f28e171c2c0134ee783d61cb47e18f291516287451883e115123f0c7f791331dce15ec33d926522be1844490869f0b8617348164fc38bc63e144e9895b151228c48d38a8b150a281c50e831b07c21a741c483451622330475e8e8b0b12350428788f69f0b49ac5408e6f14593da667d89f09dcf18646688ee7226618f479489d312b6266c5448a3115162a145038a1d2342298436a83e1162224c440f8e990ad21dc476b4f29a11249b2773cee714622a2c6608a1c9dcf455c40e901f153e0f8479d4ae387ae1d5481186150fea16041eb83d3053a106c8e3470da15a184c3fa875507ad17962ba86010b62168a261c3f105820f420f5c0850e1a1da43bf872d0f2a1e4c5cb87d102be07ac84b8ee709860cac55085b50bca10b493f44c3a12e057c57181bd085a130c2ba907f0c2a3ec400d84f6898719ec89984c29dcf425c0af8ee702be32e4571841b0c32181c89991651032455a571c45d08c207441d441eb83d619a47f79282898719a42618a8515c6294a0f5c15f03d63b9e19591cd197107ae0f5841b1dcd3c5683f8bf89dcf3fbc7b441eb82be32e47f7815f075a0644324860707a61fd430b84d303d53a0e5288e73948a18bc5244d4f8f76343618582fc99e310dc21884390b6d1a4e3498ada89db006c1e584ed0c2d27063dc87dc810b02144e088228d830ccc3604caba0fe16aa305c6110c1e057c273807088271864269860e86a3059c5668f9907a6185c83f8607032214543334085804e1cb404286df10be2d7c1a890d30d221b7c42f8b5f21a60594209832b0e2e08c4114857b0c222ecc30b84eb09e601c48038cab1239) (ReplayFast.packedGroup 6 0x3a3c20880bf1a4d10465fc8b3d061e01ac0138169259e06d40d582930822118c1cd8fb71a4d3a3e2ba860f061e01bc89a822b0f421d6c69390e5059e0d540278e8f04dd327e042866901a6099492d82a92556186464f896f903a20643ba91b30ce219cc6528cc107ca269c497896f183932964998ca4a367289c6608a12994b28244b989ab2365327e30c806f045643c464f86190aea0c3c0358027194a1b94279848b1b8a12dc3d08b8ea4b715d4037863d168e2cf492d917f1da9099603582a901a619a4955825704ca0ba49638957132e273c5288a5f14ea28bc3668b010ce219cc2bd86110c1e051c65389210b861784901811306422a7c49883bd1bfa1fa40f2837f1f754b1e95582e9167a01ac8ba92c9259e160c308860f194e058c4909001258e2e02964c30f1d3a0a4c3d083db103a2a7c8d2517585d22cf4955830f00de4b242c186110c1e058c278900122e94b2665291a5223a3a74715c7a1153d3296115806f21e20a4c0458ca484cb38ac06992ab04ca01ac33492c90cd22cf4187806b25964b3c3738e9d10be1f243db86c5039e0062967c915011223ec18d81690d9a1fa42b28610a59710441498968a593160c308860f2492329c0b18921002e4004963c28f0ec248863f585ca8527087c14982ce84cb19a4132901984560c3c035806f071e42cc8df92bf24a20d8c5c080fa84cb19a459e826512d21b9c149832d24410996115830f0b06184492480bf02c6005c800828f0ec243bc132843d05f938ae15480d30e6a4aac12b86191c56406495dc957132e294452f8a1b0d9a126c580858f041e15ac2b488611c5e334c481886b0b2e1dec06d92baa58b012c26850198c320c3c334919d103a0f6c80c86e509e612cc42f922708c2073c00d50198c32467418792c5039e1aec96087dd20321ed43db8018a58b0c3c30c919d103a0f6c334846108ca106c1358af124a211148c487a117a213043ee86b70b854b060e786bb20021f7295fc39b2573075c232501991f6330448a4e2b8bc64aac12b80d305521a7419b928304560c3c03790f11c560b3c372828f10be406400d528392ae265c4e78a5114be28bc366849b1602163c3f38fbb03c6079482388350a721ebc1de81a3110938ae115869d061e01bc33485e321e20b3c149828f194a160c715861709e2005c80cc195203246fe0e78ba8a03328d451986cd24aa2d4c24d8ed9110a49045bc4e2b865e4a0a652c089011a0104022826f0e1b0e3c2db40d38cd2021406987690f0a363c857815f09260d4453e44938ed2206440d861907b61c321a8ca510892297a134c1890d89034e3348085255609b40698a7d06a215d485782690c322b345fc860f1c5624321a8c08501a629f4955866904da009c1a8912d103a15ec1ed8269215a329414e829b121a124c0b3866709d6185a652d0190d82199c486860d89d626b2134c06f052a09a21a8ca7d04da49741a8860700e22b34856815f194a24321a8c26d052a18341348619159a1844924890d02ca4b02134c81d14760f6c57086c1043e2432069c0852556034c13483509c57059427892c086a319a48578295258a19a485792b5061e0a5403782a90aea09b495c816706660d44360861707e20b24278856321ae38ac0748255237d4ae64b28915006e233447889590ce219cc04a91b39b0a3072134c5750cd209b431e8b4724922b34856815f02ca4b044b4863d0aea4ad41878295004e49741f88ae104d611940eb80f91da9034e95580850cd24ae495f826901a64b2288ec0230c5e2592306c7f50fe21d843b287a10c1a2bc4889c41b07b1034e3669255165e19a41369113053a0a6c2bd84930cce13ac30b8167122a008c4b2891711e22564338867316022d4c7c5820f01a5124e0c7815f0c2e13c44908e2b12b2022402184930b9538ae19983511c56005a889c66904da406433384eb0ec61d943da87b70fd61fc430b81651191406630c816f02be06447b983d70d82106c3f9833110be2d7c044911c84d34aac33492b9257e09b413492c884db1b94279885f16be028a134c32b25564ae433492bf20321f2c134831304da4b1c8d9806d09d6444c3f8835b078e185a8d9c071202a063c1b150198d9a4aac33492b9257e46cc1c7811707de4b2c14e901909d64b3c2c18ba0a59f245c020804523034604580501987de0cac80c8070a5970cac88886c107a213ac20d89ad0ec62564961c7a115e146ce95592b90cd24afc963829d23660a7495c92ab0cd24afc96584eb2586185a965c07125964b360af8616a59713c43ad9174a58f19a488884eb135a1d9496187f10c2d4b0e0b38968a2230cac8888070a57f0ba41878b3d159a0a5403786cd257e4b1a910ce9d25864882652c7f119494ae6013866925564ae430392c98af642b2652c29d100632943b052b98d9a49743348295061e2ad495f92b9159a4b1e4b492c58dce087c1988e9d040a4b0e3d08e8ea5831b9c5af8018a5730a5455a861925714afe84b8d69022d4ae695c8a40a57b1fc430191faa577012c28484d0a57328d46598d69859e1b04103821f1ad13c86013925d256a40540388f21256f07545d4525d8ac24972790cf2104d209b480b52b587ee0c3c95a4f21865649f480a92b500e2181c0af8b3d07ae0a741798f2108854ad614a822b059d2b8e195901515c543766ec89630dca)))) (q (q (q (ReplayFast.packedGroup 6 0x265c4e78a8314a2297c1a88bff13722534580849b186a1dbc9654265a5a20994473cdf7215618bc5268a1717f63e2c4734265a5a2473c1d6833704ca25bc833862f20c62cac4e38a4d103a126c8bb918e92df29c44a389bf2355099619b83ad04ca18e44b790ab8ed63f9c5fd89b3235525be8e786690c0e2b344e3894f149a2c045fd82b710e622ac10c81e1123215ec30544b59c520aa425a896f12ae265c4e78a8314a2297c5178b01093630d45ff89b9129a40f617081e30a6a3e1c96482e292df0aa471485e3231a25bc9418a71137e42aa4b7c06f05520cdc115921f25a640f479a862f12dd46361548e2904ae178c34e92d5236637dc47386f71fce3af440d833f1456288c4b989ab23194b5634e806f0552178c11592d3866e38a412b903d22564b4652d89b7127e46aa895d12b259f3f9c5fd89b323562932895c639239e1dac40b89c7129e29345158c0b10e649045a98b01115e22ac7ac8219064e0ed281ecb0521e211045268a5b071e126c81e44b5855238a433484b50d3a0ba4895928312ae265c4e78a8314a2297c5ff89b9129a30d4580849b25970b840f18f8713624b26751922ea50737dc317863512df24fc4b7512b959a01ac19583f7045644aa25ac5e3096a265c4e78a8317fe26e44a682e10a6a06a444244b5855238a412b85e3096a37dc8d988e710361bdc7f386f502fa0ce428587e90b0e26dc47b48e78ed61dd440b89c7129e293452d849b0c722e7c55c886d11ce012c29551b3942e269c855d241129937de582881d149a296c50b8b0109360d042cb44b5875a01ac334832b07ee08ac1328619159a44aa132c337160a206440e89c7129e293452d87752365034e334808504ca1da43e787851b1e034c6fb8a7d14b209ac8318a6e81a709943c18d8f0f0a1f3c3b480d30cd202149558257096a37de2ba907f1e2a183c0c08f231a4d12d60b78669096a09ac6fb835110323af48d24df79fce37dc90f881b10320f8c741896f0892295a4b7c6710ce618bc319897f136e3072135c6070d8a05fc65c426581a619a40428265219a25bc135857520fe42ac78a426b81a602144b78a2914fa0994013866914b209ac50a831b07c233045f08619225a279c92e807103a648662ea86c284d725bc0698265219a19a4042857b04d61844855c60f09d601c40ac815d10be2432135d2ab010a29f486690ab225a28ec1c7881d07b64864197826aa4334334486822106c6063c96450ab804e497430380711d1e43d4486496f84ca009c06987350cd24aac12b8c7b12de255c4cb8a5114be28bc3668b0106a20adc6fb8337206f0c6c10792bb0fd238bc28788ff0ef537de52f8a510d9a2c041a882b7093628bc4e7899712ae1cd42f1903714ea19c43398ecf1bee48bc7104ecf8fce15ac7dd81e303ca411c41a87af077a0ed443a81731d9d40de52f8a510d9a2c0415b89cf12ae1cd42f1869d24ba4a0c038850f02de388263dc57520fe3c5430784eb0cc2349a4b7c0d304ca433433492ab04ae40dc90c896f0c324694855911d0dce217c0ca8c7b0ce23cd4317863312fe26dc49f8a0f16a633f4963cf8b181531ee2f189bf25960c6c9208c7a92df207440c82b912dd486686680270cd24974303807121ea05bc34e866924323a3c3348023122a245c4b4849b07c2457c5cf8912a433178c504893312e626ac47d8f8b012a2d4c42f8c0b248206545bc8cfca06f09940698669255640dc90c92c72157160c308860f02ba42aa963c337243e43343348257259619c433992c70c5e44742bd885f0c22183c51a81b5035613ac8598b66a58f095c866833725963cd440e881907b60ae43ba92c725923a3e42f81591971217e373885f1d1e0062965ca49128e295c4df898712ca1b3404a849b03c22fec580877704323eec45692c3a45e21da90fca2114464694224921f1039486695580d304ca433433486192586207419783db04d748642758071031e09ac8e65219865e160c30b80bf243109ae135835ca19b008437290cca587034c30c881d25560cdc13290371032487c1f2877505720f6c96186710ce64b1c110832d239a4b26196822122554b1e01b88f1119a3072961ca49128e295c4df898712ca126c60581e11c5e163a90fc7751442288c49989ab2367126c2cb917782f2421a81bc0270cd249743038071206e43d62c190f4a06f19a4013925d206e01c28bac49b146940de3038b3d0af6499492486111efa060c0bf8ba912d216dc747c7b72419099601380d30e6a19a404292ab05520c3c132894b138629f45148e8f14de19c479a9175206e28546608ebd0c663f5a81bca291316270c4a5806f0552439402790370c3218cc89a928d258540de115806f21e228ec1499251071e40da8bac085145229f4896917519822852747ca291386252c154873524b629647478a1519823af47dc86371fad3a3e92d830f00d601bc1158e8f203228ea747c61921e228ec64fc38f17524afc1b192c101f5099603582a9004e034c3348085255609942ba925b193e294453a86cd0ce219cc7db8e8f143645dc4ac80a9145e0c6c4e7899712ae480c54f837f06de37f43d7823f0e3e2b5c54c84911572155c26551779d3a1e8490188389d1f01bc1158e8f12b245dc5204fb78dca13cc2458c5d1b893a3e74e87a1243d327e33480d304ca009c9558c9f17f2) (ReplayFast.packedGroup 6 0x85c10792bb0a1e1dec47f89051c5e4b0a0fec6cd1bb62cbc5a99255173648d40fe8c3f012a1b3424d8b0117f60adc8bb88cf142507f60fe8a449bb71b347418b53173620dc41d90f524aa1e8461f841b165e0254366849b16022fec76c82b70ed245dc5058313212e1f745d184610abe0a6c6ed51779f72083c6058e2f0fd20cf619e8592a1eb291450689b312f624ec04a8f8b1f72302c4b7c42919f9127639a80d3010a4aac24e896f132e273c53e8a5114be0d4451786cd17362c0415b883b0836290417190ab11da29d4716877a92df034c04292ab12de0cdc4a589c31316292c52c883b083628ec8558a6f1c5a233a855ce831dd525be24e833701a61b344b78b9b215602545979255107648d487a8a57144645b6473928ca1eb20ec04a86cd17f61ddc4678fc1144d42ae4b7849d01a64aac74190ab00e205bc5cd883b08363bac51a86cd09362c04015809517f63b6492a87771c4a287a855c2a9173620ec20d85a5143e28d44bb89af126e02547e0ce251e6718e479945a5861e16924b7c6cd066e034c955896f1d0620ec519841b1dd70c4c1c790b308b93a0e2b0926c92df29144d9897b127629248e788ce8b4b0e3c200845c893b021424e8a5114be29f41a886cd16020adc4e7899712ae1cd40698b9b106e25bc3d78a751c5a1dec47f890519fa21dc0ce8fc0893b034c042849d066e252c4e1898b14b220ec20d927d09fa1e0c013925d119e29ba24ec0d325561b3424e896f246a169461fc117146925be645883b24ba3baa2d2c6cd06560cdc58082070056025464592551076106c93e88cf24ba28e41f78c3e893b034c52289b312f61b346458b53173620ec20d927d24ba07f6741849d1491034e04280d314f6293c54381fd12de29742d28a8092df2a0453d9073150d07f60698a870cd24aac4b7857521ea28648558a2d03fa41fc78a8b3d0c1e13ac038815902ba258c42f87691d7907f6042866905521e1492d8a73145a272c4c9895323d218cc0fe50ab8cd242bc3c2830f04da42aa87ac96f0aea19a404290f520fe2cf430791f909d64a9287ac0d3255619a44b78c9f145a2a1c0428a7b05521e1492d8a7321ea45963198775103143d64e5899312a607f2878c7af049a411a64fcf21215d25be0698a87010a29ec5278a5d12de43c450c8f8b145a0f8424d86cd103a18dc37c89cb12a61cd44c985e3193d43c6069896f145a29745438a4f010a29ec4e5899312a619a48b28a7321ea034c04289531326272c53d8a4f150e29744b78a2d22ca29cc33490f11d13433474451658d9a473c224877703f93a2601386071d1143c6069896f14ba2a1c33492ab00d608ac8788a7305d218bc2bd86110c1e329c49085c30b9617843f78cb322d943c6955866901f308ac187806b00de03e480c8a3e92df034c52e8a87149e021453d89cb1326254c334896f1432459453990f121eb1f3c3c2826b1b1d43c687890f4a2cb1b348e7862f0d9a3e2c557512ba08e0b8441c4aaf89362aba87ac26d004e49743038071215a2b340af87f112c6200c14e885f035e49643b050f184da4aac18790ab9d1e0fc451f503d8b2e163c06e8c3a92df034c52e8a4f010a29ec68c92ab01a6293c0428a7b14ba2a1c36691cf08921ddc4b74f218f0a4ad20fec6710ce63cd49468c0b03fa20e2747c2950d820a4c4b14e89a4ba01c474790f512c5327e24d86cd1f72083c6058e2f11b61fa418f8ab7097211e429884e092df19a41368f2114e619c4339857b255a13ac957861681f318648788c9f147d034e04285e301a638a407c89c3228a292c53c8a7d17fe26e44a682e10a6a26c425c88b111ba303c2108f970ee60ab440d40f981a6021471485e301f2273c5418a51233609965ff89b9129a0b8429a89b1097222c446e8c0f08423e5c3b782ab0ded03e613280d3010a03e4955424f87ee08ac195835a81f315d471486691916093c3b488190c3203e43cf84138a2e183a07cc76910361bdc10384130b4a03e425aca1707c228aa209c06f096a405c1c785a51479093e645824f0b4a28ac20988e78eee3cb225ac2a90b4a104e4e3898f129e28ac04a8b5303ba25bc33886731e6a2aea0eec57503b9093e2ba86690b4a271c4c7894f012a2d4c209907f1e2a2b34307860b02be059448c80710a22138c00c8309049e239c50b8f8b096a19a42e686be91cf088469380f5009e09bc1c78a3c88271694187841301f116962ba86690f46448207cc2a9138e263c4a78a17012a2d4c07c84b592de19c433992a081f30c3c03585750cd218f45668a3d07e24afc07c84418b9a1692209c06f0aea19a41fb822b06560b3c905827b147a1dac58284130e95099606980851c52178c132894b1386262c8a28a4b14f229f452c8bff137225341708535097206a44d88885116223743179063103a1dcc3b88e8909ba4592132c0d3010a38a4132876906a24b3c9684265810a034c71492ab0bc612d4132844112ae265c4e78a8314a2297c517835117fe26e44a68b01093630d43b7903c888338a412b92d111ce38a496891cf066e110490f896f0ce219cc79a906720c62cac4e3898f0eee3072220c33725a238a412b869d0882314c6218b05056a44aa220c69d066e4b447148257138e29345808bfb040e0adc969912b2482158422091d1250d099606980851c524aac12b826512ae)) (q (ReplayFast.packedGroup 6 0x2cbc92a812f11da126c5808ed90b1e180c3f39255165e29c451585bf0ce219cc19b8ece905338a41d68829138645145258a7914de20e48b18721192219c417084b9136225be45888dd12533e5c6074829965e49544149235192229345388a5b1c5a126c5808aaf0b2e081c50b80cd22b920a65979255025e20a4476ca5b136e180a414d255165e126c5808ed90b2e163c10380cd0fce24a42df86038f4609922dfc49b0b2e29c450b8aaf01b620a42ab886d258904be4d98a4d149229144a689b917fe19c43398c3505c221a467e8c0b11b212f48ca8495245d00be01780d3010a04bc8c98e110f022b0c32385ff0c0216fc41b87a112fa1b2c92a88ec8b7f0ff414a91fb0fe60f5a097c02f01a64aac04291930c0647dc2df857b106e1e840978b3d0f02184430784eb09e245242b188370f42335c4b74ae7893620a24b7d029206104be366857b025d16fe36692550b7e23b6320923515860aa430c8735102220ec5cd8bdf1466287c1718a39146a047644488ed023920a63f48fb30df100be04280d32556464c01786038f0230a2017c781005e208a064ca270636284a017d1f70f022b0c01787f10c0603243b245bf95861e0495e812e805f16fc33486cd025e49545978619105220e4390904703520b8429a896f09362c0476c858f03c600ba4b7ca9f144520a6561830f0c321b3492a87810e6a178c41a85390f5e20a4339896f133b027c04d86aa92df2b0c15486190d9a4954408887510d22a6444689071c1604763669255165e126c5808bfb0b1e165c3bd856b1d4601642ab904b041e134408e80de9053289c4df8a57110a126c58081a30b1e081c3f383b7077a0f6c75545bf8cd21b3409792550f021cd44d98a49148a288433886730b7e183c275929d141a0c6c3f48829106a108c390886911b24652414c31b105116fe5108ac3153e0aa4339867113661b3492a8b2f10221ebc4348a9911b2241c5da8a0d06361fa48ca8ea3171a078c60884e18df214343bd412f8f0209b490283fd061e0a541498d690d82008a07ccc911499034e07c80d32556021409791eb010a07742708e29106e20ec5cd87a30f5e271c4c7894f149a29c44b7849d8eee1bdc0fec2b5103504be8f584e103fa38a42f1883710762e6c3d087a30836271c4c7894f149a296c24e812f17f6285c9328769147a0c4c77585110fb907f60fe84e1a33620da0fec6191c5220dc41d87a3083637dc0978a3d0b4a181a07cc1fd01f228b40698cd681f307f407c80d3106e20ec3d0841b256637642ba90dd12c61e146c784f320fe3e720fec0d3010a07f4954808503fa29f40698a4b01f20774537883b083620dc3d0898b1386252c2df8dd92566267448641fd993e07f406984e101f24aac5738db91076106c41b87a10e6a1b346458cab24062e6c3669255165e48d441d80951a0245b45048f8b08523292680ca271f82284a655c57521d6349c07b92071b1e13ac89a90b31b9a2d9a573c83710760b943668b2f24aa2e6c901907f0552186491a809515ce4a1440e4c9f81f22b8e04281dd8c7a499479181dc83fb03e406981fd0d9a322c2f2883710761e8420d8dd9256625622f2c57509e63edc0af86490c2907f665581fd09c203e42ba80d3010a4aac41b883b0f42106c64f8ae30bc9267637284f3167a00cc94a45e59076106c95988370f42327c91a8dd905ca15d43668b2f24aa2e6c2f28f8b133a174468083131bb61e0c27590390ec60f1c9194ddb9bb215d46938ef91f6218542fe856309e61d549444d01947225be4b78f30993f41fc3c2929e8bcb495491a85751426245457384f31f3a3eda0fec0f90aea034c955808506563c8464f81fd20fe01b43c184eb20722b8c4d690231dfa179429290eb03b636943e4876323620f1c5b38968995703e404285750c7a2b8c2e6899c95c7009c7918f9d1b1d07f679081fc89c3034c9558a5109c22b8c5068a21136625ec49d873517363f02571ca21136625ec49d88e7173620ec20d8a332156292479a928d0c663bc2270d2ab14a203e406984e1141a2b8c52480951f16361449d89b3149225ec5cd88370f5e47ca571c6cd1d06322c31e883710761e8420d899d14660c4c84b84610d7a07548d6499d8aea168a270c57506563c8483f81fd0f0613ac01389ad2046168c48b86e5133907f683f927d222201c41e68cab15c6009a07cc73501a6021495585e303fa254c4c989cb14f6293c5438a5d173603e450c849d89361b3458091cf1f163ee41078c0b10e6236c71784e10fd20c7c43084b908f103e65438a5d093a29743668a4f09362c0437a82070ed203e4539862f103a165c51f83db019a441a07cc67b01f23a2224eca4f0d9a126c37a8769106e20ec3d0841b21ba340451f41fd81a602149558257093a07f495487350d9a376c4ab899714a2297c1a88a2f14362c0415b90369bb71cd46ed8b9b1eea25fc4db893f1446283c7e0c31b07c2025466088e710760b8c71288b102f605d41a4820f22493dd63668b9b09362c04015809517f63b6492a883b0eee45dc7e08a089bb724ec4bd89b314422914506809511ce3ee494c48cf8a6e14bc7ba449395261f8c7d741fd83fa29f441b883b0f42106c6ec92b3121a1b94279897d1b8a1d7c3b3815f05364a5424941fd8e6a095c36681fd12ae265c4e78a5114be0d4450d849b1602) (ReplayFast.packedGroup 6 0x47614a826d1d3a1b0448e402f823a388c01742698f9e09a45c8416385e60f4a017c02f226619ec08e8a87005e44cc0428a7b149e058c14981dd14b9058e0178fef010a047489981630e660c4c741857b06a2075c0ea81cf1b1e01c442f82bf156a258c960900124ca184455e869f124248821a8c02f22663fbc0b1857b1d06425c1a886c524ca18443e489210306329c03885cb057e1fac55e4351823a021453d802f22663fbc0b18a4f06a2297474190972166286439986190c86181c6c782bf07663abc4f543b3956a0c4c1cd893b08c5058e017913315c604740b1808514f62a1c52e802f149e0a4e24d913a851f0a341e84163805e44cc33d802f22663a0c08e8a5d150e3fbc0428a7b0e66293c18992bf0936013c4f5857b02c628b414992652492184449084b31432036c1d981d5039e363c0388ca7229a0a3c2e587b720150ece18d83e107661192259c3131d0642ac5d491bf0a660754097807085270c4c0b192bf13d618640228c8f1431011630383130c86363c14990ab175204bc25992c10089058e0b18b3d215a1e1474741638c86181c6c7826d1d1d047608e81630827191c5fb8e1110462e4466a818321f6349a1eec5db1ea10d467418b47212e42cc0c184171b1e496a0b1c02f226602140ee811d805e058c2de867b0239058e62b811d805e058c08e85bc84d71e64203882c823b058c08e835110461f3c1358b9086a31e644114163823a0214017885122663fbc53e8a5f0d9a0d44517816310522a0c95583dd082644342b086c522be073c02784e30a2e49924b2cca70b95138e1c7856114a20c4c01385250fba138c5fe91808c17081c5804413939e265c4ab90b31436182c4b243dd86262a0c5178a5f010a29f44e7899712ae4afc4f683dd03aa01c42098a1b0c171e2c30544138af60c4c1c7845d0826158401385250fba435c27187c087bb0c4c95f89ed145e273c4cb895708ca2ea41bc8a1b19a2182c06d83dd068920a60b1802f06a20214899811d1d062cf4038873304d61f3c3e48829030632e2414cfef062644cc0ea8461205615ec8878f7d10bd058e017885106a228bc0428a7d14be273c4cb89571fde44cc08e82a900de058c54192ab105242cc50d860b12cb457c4f6482995060c441548a2f14be273c4cb8957257e013c4f689650c171b3418d80db07161fa461a8e991a0e30ea0b1c06f145e021453e8a5f0f0a2cf4399901914360c6c0b182bf0c16073c36287c90ec245243f886108c172cf43c2806b10be25642c19001249218443b084c1194e48820b1c78506221b3495f882913da160c1c5861102c609945c0820724a10d46017885114be3fbc899811d159a4aac1898351193e32942b086c50af649940e7860b0a2e138c4ac87dd18560cc414b82fb17fa0f448af83db07de115402789ed143609bc06d838b040e0d2a652c07102be09ac243853d0c25327e5668e83167a42b4038909712b21fd40af829d07ad0d460178fef10a244cc9558a5106260474566808514fa0fc4414919b193e1da41a84c9f959a0c4c1f88829150601bc52f86cd1602081c9328ae109a609ec3a6482980d6363c1498ce6823b00bc414811c98eb006c723411d823a315e93a802e9853363c3db8de295cf425c2168460823b00bc08e88298c8216f208ec0850e66047430c802f10a244cc7f78957132e273c53e8a5114be18fc30383130d9a126c154882915062b9c85990fd14352b9e95f804f13da323c4b2ca1b025e08f45ff48298626181c32186191b1e20a450d8c8f13da0e6c95f81d708c60afc259893b8af6175476291890f9213043b087eb0b8120a63218d8f0626181c31f8eeb21662ea42598293258225622dfc2150712099674387e8823b1864042802f10aa214408e8e2904ca2b0c32082a9176a29bc5388a571492251c4df898721fa284a132c0850e6618648998fef14fa294452f86430c7e181c189909709364afc02789ed191e286c775838f045604bc216836304aa007407d412f871e08ac137411d810a1ccc08e864b158619043c09091061e0a5413682930d82259208ed1331fde3a0c32186070626425c6c78295052609b4360895881a731d419987f6805f021401780d3255604bc33491eb0cd209942df86691c52047478880f9106e2e540f58f3b063620ec6488b2f24aa2e6c4e38a5b15ce0b8a08ece290c322b0c32082a90239099633482650b7f2da478842659c52095c132866901f220446488b2f24aa271c52d8b0117f619ec3b482b714e241247168ca5142d09962f186190c962b0c32082a9105104be01780d3255602142df812f24c20eb453c8a4b228a270c71485e317fe26e4648894d05c214d425c89b10af622c446e860f181e134c7cb82af0e8904be017808501a638a42f1812f12761e8c6148b69192226bc1324c298bc61e8c6148c90927704bc01780852556034c2df91f51c52315c52d412f805e327c04292ab01a616fc526893b025e324249dc0d316d228ca097ca4d0f4628844bd893b1c5232ac2bd860f09a604bc13e874c995728848e58a0d06361fa42b28afa994b1dec55789050c6221da64fc0d3010a4aac01785bf1ff130a613288ed936e180e24d8ed88b7f38a412b85e30c32192c56186410c8e0aa44149261023b204412b85e324aa16fc91a8c9110762e6c5268a7114b628ac08e82e28b7f))) (q (q (ReplayFast.packedGroup 6 0x38b653f8a2914de214c8b44df7927a1cc42718df71c1727dc5268cfb14a537de49e872b0e62138c6b48df70936382c8398a2b14023a7c711c4211f8d382e49e872b09c636ca6fbca571446296c52c8a6119d2214c0cb83932385376e00f81109ad32d6449e4d4f8842288a5acc7fb0ba615ec5ac8d4b8b82248464f4d059e762872680ca4d0f46294a676d14514fd33a652d87a314c1339e16182c908c132e63f5884699571e6c3258822994b0dec50c4c9f8c1e415c30b4c8b886610d4635479d8f3a089c38b4c7b84621c5a62bc54909ed30ee0c180709843142c9344be78d9a28525eec38f1f192e860d781b902852e0e6688b1097030e3c1108362967b0e3c8e44ae3871e0d72566c7bb08662132560c5832561265e231845f0622105a0bfc6c5035605fc8a6498194463eac6f249659d220f84818493d89c600ba49dc43321c524761c4898c8c13006400d890c8c031804304436b8e4a0dac3f4485fa3fa2a0a21dc09101261ee421d884c89c715ec34787fd09c61a4c42587bb11921a3c0dc81b50c2e1ff45c1482983aa1b123c6c39b08c5183637284f3127917963f881671a0a1b022dfc7ef06b916f62198d4e89c71a3c63c44b38b022602085c10b008511061ed83f5068a0c6c51843b38f1a1934178cac1104d07ee17881fb04a908963f38590843f123437e416986fe3082042c29d040901160c3818906b900be0178bdf132d00be0228669010a00bc53f86cd1512256c4e98a8b2556294c10f913314ee322c4cb844114c20ecc5188cff02d228741f0831b1f16310c3f48f31112e22bc50e85e30d1a1a4486982d123420c6c1f08b07068a083c7ac80b1224a490c8164169862629fc366838f044a4394693868d0d22013c07b8dcd02d236dc37b881b040e0f6c137853316cd05a669380f71b1e05a21d9ca7f0d9a2a2c529913314ee110453083b3143a0eb45298a7f15161b348998a77152619a44ad89d30bc61a3434890d305a210b42598db7150a452c7c586f709223cc410788af11b6138a259c5e50f6e4acc6ec891c876715d4366838f044a0cac5d3904317ba375c11083b315091106317849b160220742cb820707b603341a091071439104605880e082d315d46938bdd0d2203dc0b443b39f6e2472194c7dd1d6e1d8a10fc67b008905a67db885f123901164cb8bdf00890476416846503a22e42022c085005e29fc3668a8b023a28c4022857502d244cc9558c8b043e287475e8cc10ed236dc30c8c7b19da104210fc085005e29fc366816922664aac64580450aea04745458997071e089469380f70652410c542821f080231ea194c7ef17ce18444908964844b0e3c2ba86cd0c32192483f8b050802486c5428fb72179087e6c7822482d30114017811d14622a2c4cb808514fe2a2431e873302d2287410f83dd13dd087e18d83e10c7a15d4366838b19160d14066844082d318f42ba821f2166100c2b086c5039e05a400f91f917b9087e8df8ba903aa18f453f86cd19162f740b4c169168d0116017811d14622a2c4cb808514fe1b345308045226629dc3178cc1103a087c50e4045808a00bc08e8a8b132e2a24194915f1462287418d83e114c22f844f74329805e021453f8997008a1ccc366832886a30e144f7432994c229fc529849b17f6452c3b48e83203242cc95b8070808b00bc530811d14622a2c4cb808514fe1b345448619008a287418d85bf140e294c24d8c8f13de0ca48998cc086530c4c30381d7257e0afc16683b32295011630c802f14c22a2c4cb808514fe1b340229133103a087e1ed8733071e2b8a0eece2f06522ada022c02f14c204744cb808514fe18fc30390b306224aac95f8a53009e126c022914a823b021408e913303ba087a11bcdb714fe1b342de8a60843f00bc5308085132e087c2598236843f00bc0428997023a44cc31f8607043e18f48b94237a2de29fa08ec02f1516265c0428a7f0d9a047450e8237096636dc542835114c215d430784d30c1a294c53f8a8b150a1e2c6db83ad0d9a256c4e98a772296126437b820f224236143a587a719d118365298a7f0f161b344ad89d30bc61a7440d83e9152623dc58244b3959a12cc59e9097123a1e0c3064351951629fc6db85bc846f00bc5458997010a18644148a6120fe19141a8821f87e21e1414a826d0d822b8449d891d043e08dc1eb48298c3200bc08e8a8b010a29fc36691cf143a266c4ad89d31f162abc529411d805e2a2c4cb808514fe0cac1f7811d105212cc6db8a7f0d9a1ccc1c78aa706b520a636686190c9241fc6458b05150a17946c7829512760f5a08ec99707de0cdc1d6802f1516021453f86cd12b6274c530811d096636dc54291cf0dee2c1462182b50c723f8a08ec02f14c2265c1f78a8b010a047453b82e910512b8e5299045160120a60178619010a29fc5828a850d9a473c19b8a5308921ddc1a683ad12b6274c7f1816f1b1e09b430c816f02f201c42c885150c1a1594414411d8c322a2c08e8350932f00bc52149638662352a49dc60502ce466448e482997422472112c5750c1e13ac5fc8b3d004e44d43e5875b1a4e2f743308225123916f65fd8a5289c70a143a3874b0f4a1372259cacd167a247414e83311a860f5c0da815f1b1e217a1a8cdb71031047632186071b1e047414a826d0f6a1edc36090d3123a0594149c33107ad) (ReplayFast.packedGroup 6 0x1dfc3db87d89adb0e746b68c7c8df71f7c37d87d8a31b1b3451d4c2d886630b28c1cbdf185546063fc893aa2f7005c00d8019122d34ae1d08d2aa2ef1b7c3bf9166890f1cac243516f809e09e28b6c0dd0c6216428b4c0dd0b213bc64298ef090e31eac4384aa590aa2a9204ac851012942de34e90b6904320846a95069880641a2874c39521d142d62b390b4a163017c8584c398ffa30e28afcbb518ca42825f9cb1b17e62cea778ce131de13fde7098ff6a29b214c8b6487190a621c28a5c321247509a602f8268961b02745864fbb80563eea88cc42d230516d619585b4a1771ff488c4821904242ea83bc06f20ed41be124906ea0d301ac8344d89865636228a4c42d232144e689c8de695c301bc57046b180de1ac28a1c5a1236944ee3fd9142a2031b5488050e98ae643a2628c85318a130a60358c28825f0c3409747038db21c0a491c7f1124544d60af9238a2471e647ae51118636484a858c2cd216144163f59104a07315d481c4991871226426e3c6e71b8d1e76371879c89ff13fc8e3510f866e2a3a87fc68521fd430619690c09fb3024c7ec4fe989fe3fa2883c3c5249542260d592569ef70cac7bd4fff83563ffa765c47d1d95017e166805e9f831e1c74d4ec38f4e09348b14e9f815a4492744c6df0f0e32ae3888fc10e25312671487e89673122437444159d3e29fa163cb39082a0b1c7088afb8c82441a163cb3917be3a1c16386411892208c6258e891721121e76187911956208c3708ac305920b1469291230fc10b1e59c84152112441c5ef882315f6209c5c887970fda16040c188090c26121c1d08c57012614f416351078c9619345618b91104a43361628f50a1132ce45ef8e87082a1fec2bd880915f60e8c325864d15860c3c5c88f518fc2355c2b14cab99561e445e04c8194f232045004b39882a1fec5a18f51219a2ce4349839f073a0e4c1bc841520473344811910715164224502510799a249cc89790fd220e0f8451388531461441e89791e110a6279478989fca1fb295c4298a60a1eb28ac0f58c1313e5433620a8b39219a40a43498a1f1486475486e50cd8d2629048ea90cd14690c1e809822f04f209d41838254a1bb39bc51e50cd947218bc8ce50138452404a85ec51f0e2142ae17d87c0a047408c78150578bbe415a83ec22f072e404c184c27904ea0c2412a4f038dbe1dfc3888713237a3c0a82bc3a1101d41163ca8710a06f081c1b150298dbe1dfc3888713237a08c41149034a0471b7c3bf90198e221c4c8de822d044640d27e3c22915ed3f068de8b59a44e23cc3b241df8dc21c420c9c193035e077a59ccb59167138de2ef8e369f6f0e1c4a84d6d862609dc13c81f520fa08e423282cb1ad93ece1be89dc96732ce4349c7f915d6380c34987bb0ff215ec46481b5037203f430b4f9d884226f44fa4b3996723a0a7c6c0bf030203ea7bece35140d3aae5198eaf13b9352e53f8a071bee27ba59cc4151a96186459c87fb100e175c50f8eab072e47548ce8a409d57290c4b9c97313e9352e30c8d4b1ea20de41c9839d073e33447558f75896229da767c5231d9d3d4620a8b389a9710546a58313073a3d440c8818b08c93d466c786671d9f146c3f04d4b882a18646a58cd10ff6390c4048379252e3aac5378a27142627f41f08c809d574a5c7558a311452214c7474eab832e214c755912f14fe3ade6408a069d570f848974ea58806063c2df4d4b882a340e3fd8b12882b10546818d4a9d13060c0c484870c2614f43624d4b927a1cac49e8731127a1fec74484151a962f7c2eb8e9d9476334474e8a349d3f28745038e6513dd3a764fa8a0b1cca2772747c1971aba288c4f98a2113b6126c73287e70b1d3a2620a8e87976a2b0c8504e838ff615ec308860f1242450a723c2f704a903f649080fc9bef08548c34d6987263f6a64fd22514fd319e24d8a5296530b0c16283608c13005c3044415927a2ca449e8b59127a1cac6b48bbb082a29fc5458a310e62281c6338a1d19070c6c1f08c8298cf24f46b48bbb082a319c5214415927a2ca449e8415193e2d6449e872b145e35a45dd873123aa319c50d831b249e175c3fd8d4a993f24f45ac8415127a28bc6b48bbb0e62065c5208c67927a1cac6b48731193d105649e841516531fec2e78d4a882b24f45ac841492e7388c4ee460b8c160d6a20ac93d0e5635a45dd87311bee10548e9885313fa289c3fd8c9f1a9644bc06485d707c232041c389e4882b37dc49e872b1ad22eec39887fb12e6352c402917b0af61fec6d38c671242185c307818505d2363c20a8235165240d26a5c57b1a9617124b9c93d0e5635a45dd8731193e065c49989ab13e6288c4b991a514122884557cef30d9a473c5574c9f8af61fec1c98da718ce248430b860f030a0ba46c78235219a40d402380bf21dd319e2bd87fb1b4e319c07e91430966327c308922d09d60ba433381911b4137de49e872b0e6224f451d89ff1452388c7524d699bee138c49e8d6915062a2c8548e2d896e26e26b4cdf71ad2138c49e872b0e6238b472387fb0b9e3a0c6db8a0718fe2872741cb7f1485391e49e873109c635a46fb87fb0b9e42a425b89b9145629c4429819716fe28f26fbcdf7148224f43958a35147628cc8398a3c9bef138c49e87311bee28bc5028a8b1c46390c4f64df7927a1cac6b484e31bee)) (q (ReplayFast.packedGroup 6 0x174c2e28845100e202c42089210e561cc43038617203a336c09686c70abe1f3c3ea8c031d621fda349cf8d07ad1a3e0d786c68bff1b543a345e59ac62e5a2ddc7311ada415c02745b3859608e2181c30315cd061e0c384648b5f1b7c14a87890ec913b682287110967145c03841ff86322ec207fc607215903ee0478091233103e6019868f0d25028e10a82648067028c01982c70cd203ec3fd8bdf1b32390c07f81ff01f243f42598a7f1b6e112452944b390a6289c4f28e2313f903e60ff917304da49848d980f920e628ac7118a0081ff03ec72187fb1b322f7c019872b164e20241bc9022814703ec5ec8033058e1a4434687fb0af6028c6cc8e4301fe0e4c6d38b1316fe16bc24284ed0fe60cbc04584f30966489c29089c489db32d44c487b70616022c0758d8f1b9a0ca41798462890b40c486985591c463f220ffca8b145e281471189ec81ff334494b80ff225e43f427689e513fa399453740ff832e46947478a28814700cc07d87fb1b3240a43958f02806703ec01980a30ff615ec07f81ff06560fbc1c991490fee368c37441ff81f625a44b98033014619a472186910af61fec07f80d302221a3459b8f7509da07fc1289127252a10b4185848505fa1bec2d98ea715ce148c61145b3885a1fec2bd85b307860f3c22e8615100a24842e345b3851a15ec3fd80d30fee2ce44da8805223107fe19880190fee10b4185829703fe0bf4242c7a1090913b689790fd10a60c6420a4485906e45ca07fc0fb12d200cc0518e430d221a343fd857b01061cac5938809100e16cc07f9127252a1b84216830b1caa394c3ef84a705ea2b9c60485fc81ff0ccc0b380170196058c0c680fe84db47dc52d4203929e263c4e38aba81fb252c4c589c31575028e07d89731d060ba430c803312d21fec2bd8e4304da034c05183310fee07e41018d17166e03f421781110b9612dc242920b14c112168b989b9129e263c4e38a79142e28045578a4c81fb2cdc1e883db01fa33a47d5893881fb3dd442f912f10a6352a051ce430ff615ec02184850fee028c217842d09d9028e2bd87fb0086028c753811101fa172c30b84bf220e4a42136ce431d061fec2bd872b101217fc226842f085a3b3c4648667179e4b32021c0470086172a019c97312d203ec2bd8c3304da00cc2f287fb1dfe390c0118917121a16ec24d8d17040e2c7a2f2c6910d1a4acc21680168b77008c480890d122637dc48a426d8ff615ec2dd8eff04d916ee2bd85e484db16ec2758783227609b402345bb8af616ec741497397be03ea4b4cb5b01f517fe2bd87fb01060ba456080a3022203f42e58617008e057c242847b0cce148c38840a38122023c0b2808901460a8428a85fc8bcb4acc0b3842f085a2d9446445bb8cce057c30b80fd09e6010a243c973143d0cd64fa83811f3903ee19a8e8723aa03ec16386690b750ece75f8a7c866b03ec163868d0cd21fec66885e5090e0ecc19a864d15f62e44398882514763a741ed85d710160de45058c811d6e33ec4fa43358af6209c4118c4b1722060c30a84f7003e008424483351a690e8639883a08bcb47542ddcdb914850ece07d82c70d221a347088ac30bfe30a42db43558af60cac3fb8eff008e059c2f286910b76005c065835502c5020e371808282c7058c1eb40338dca13cc94a87b7006503ee52183b301f51b063f087d705de0c52242c489090a44ea1d9c3b30af61fec1958c331dfe32d457a868d0d2228d45198a3b12d216dc224900105361da436091cb0ec50ece52183b301f703ec9034eab93ba27d451d8df71415311e52f89ed143629f45028fb714a10ece1d98c3301f62cdc51c8a350c5e24dc4bb89af146627d451d8aaf14152cde52f8a7d14a2126c89b45ef8ed6285a07dc7311ff247542f787fb0af63aac1958b37072e0e848e880d3188e08ac11091c300da03ec1ae83db1482217e40e881b10be1dac896513b8af644ec30b51d1809e15ec1958da7196a0c2457a868d0d2216cc19589690b6e059c065829b23a12bd61958cb50af6369c3fb85e515ea022c04488c89d5717bc51a873107423fe451c8a410c5e28ec7558a0a9dff0cc477f51f984720c228d9c9df13d241cc4f345ef8bde290a83ec0db02493e8611e820704e517be39883a1009e41f42f74cdb8af6336a2f7cc330bdd336e2e085c5124247e2619c7fb0af61b7c8d8877f237a2d7c7d086170c2a4a545f445efa3663c44334848723661fec2bd8e8305d217bc8d7841b158230cc66d87f70b9603f419880470c2e11ec0af8d49972e1c421d0c3a11e1d336e34f8cdb02221fdc04781b91a91333e30b8ccf0c211ba694a86e8a41726e452d520793ea33ec51e51f98d3e185a420c57b0b82248430743b387662102410c821014d47de7d58bfea3eb394c3f051f38ff22b7a8bed27114812ce615083c722fa185459c87f6a3c30c9443051d186b20f5a2f2c1670fe2179430b91cb89d640528e4c6df065608a404251c780d608c457c51c3a02a01c40af85b4a02f0cac80a901706ba08c40788070a37f1c5c0138712a36b3e6415051b3890e47527fccafb1ff146c63958f06a35b10e442551ab838a1a9a420c8411045466627980a2a32b13cc3b34af589e21ed465a8af50119464e41d883708361e846ec4cb58dca32d28c8cd8f0fb93c1e36f8f06a0531cac814518f8616) (ReplayFast.packedGroup 6 0x1fa458091d1056e163c91783230c4648c2305c14118d60c4c00d8019002e19a4305927d0b6220dc648883b19ae1e8448c841b11f6347c6d4846118560f6c84b8b45903a18647b3460b8626006c00c80170c161824396896900461734944460b8cf63834417917b0036006400b860b0baa17343598fc90046126c2b392371d222ea46388baa8c171b348bd814118d6006c00c8017008231dc5e68dbd25123f242b287f50046126c91b8e910dda0e3c3058c2b07b62144173497397be23e24b4c01b0032005c02084f904ee09cc1bc838f0736081c74891851f9105062db80190036005c0a084e30ff238344b48b131d2239dc1a780231856159c3128e43180a3f224b4c1410036006400b872b121a45ec2718e0d0ff20d3c9488c2b0046159c3128aca828313e400d8019002e010449181411d220e4c4b9872b0ff6325494884851ef625a24b9c4f90036006400b8041124605046818e9092471cc45a24141a2f6006400d8017252a008c0968559066e010463b8923121a3edc7e4839f0bae0502491c0190036005c023872b12e62cd449152958ff6006c00c80172523173c94449238d36248a946c6511c214a262b98dbca50f03cc0e9813ca50b08bc30449b58032006c00b8c770ae63d044da8df90b4636f433484ab0fde1ff48698cd7192223ec48c85b7212e20dc41d87a10836244c33083d2a4fb215463a80190036005c428895922be16dc93e8bdf1c1a008c7488da912322fcc48692838d9e474293ec01b0032005c428911596d225627ffc3ef07a21fac00d80170f421e8c48c8ce5222a0b62672caa107de05ac7ff806d03022d9c27a915d19ca417a480c8530032006c00b8b530f5a23c446680371afa2404319863515322ae43bb881b24eb0ad457f490190a635f400c801b002e240438688f1119a00dc58286ff103a37ac48c82b90eea2d4c54c8ff70b6e2ae4334866d1b0a3cd447c8e9111f6093c857470d90a61a7400b80190036008c88e849b103a163c2cb83db019a39e410383411d221c341b14ef59cb233fc7988be51dea33f288dc8530d3a005c00c801b11e2233401b8023223a20ec6be842710a633fc831881d1bd6446a66dc54b19b549ce2d4851f1a2949c60c88664a4db146428f86c4a4d329843178a8a992b1fec64a52658fce0e2c1a25261880a2c6a0ecc6bf0d8e062c0ec44d989b21e943a24f8386321fa40b4836f0ade15b47c1469580be06443728694a373017c0c886e50e2e1a5628f847d0d2a01c246ac577095216ac02f8716849f0e3c127473b9376138c4e944a18ace0b9c40c858f057205e42868c0b10ce017444688d5120e1cec25080df067646e48e187e88943002c05784a08e77159c2c7850d0936123c3bc91b901be02bc05687e90e7642d28dcc58f0a1a3ad48dc8ab6a4bb19b441b525b85020ed292cc8391485373e6e78a8aa4af290430f8a36a49f295c54e858ea00b401451e524b87ae0f440da8030a4933a5c50f4db79b6e2a2a922ca6514d61dac533524380d2164c920ca51093629f257bce7715ed48f65208625146948ee74b8de4a473024c18a52298d0a1afa912cf6d173a024482a4c419f3231041e94dd38cf6374a910d21f20a9484e2e780bd24263db290dd21b00e13db62e785730ff63db45be52138b9e15cc909921f812206ec5ce90a8a427415408885a7003e196425750df8e6239da05ec5730ff616a486f80bd003e2df491485c6a417092465751f7897212ec54d51ab8c4246aa8facc6d14d629d430d8a5ea3a30c6457e51cb904a208c1fe8c64a3873eb436d8778a3733e2418e8779236b1b743f451b39d0221fa8ccc5230cbd45f60978070a2e742cc8738070a29306e4222513b98a6083c3c586cf160a310c610833907d21fa44398e8111ed449e1038b590d961be22a1c5430a9e1b1a88cc0af02f22ab2729d10701260bbc72987d6a20f355c8fa50c98ace29b283ac6df0f121c5c1188229206a41ce28a80708f1b106c0eb878c8337066c0cc8370a0af3fa4142874a98cf29846338a7e9d633ac452e40ff8fd6244c07f503182a64492814c7710ee621ca48cc01b002e006448c5023970e0bec63c501d8fd646fa802c6cf147540060e5878c873347341cc4ccf82ca333a7fcc15303ca0eea7cec24904c13c0e15e82a09d7f08bc1ca835a9d6f126c2c94eb1949e126c53d4a9d94ae2a745374ea7921e1ec274ecaf91d1f08b40384e8783f208e2485c8611215062622e8463212e42cc1668189082d3a0e17686fa983f307c1394e6594de215c53e4e458246267a09ac461026a117269acd350c2d09d61398275061a0e9a6e6c05f20e9368e5c78a7c9adb0dfc1c289d89a9708b41384d358a8a120c6674c8184524012147c437051d141628585050d49318654186cf14f930ce21987bf1099308e48990ae97b308c47224bb18dbe41123c7c6470f1e46e25b2c27b24892d6e92183ba9673154c6304b3792221ec257dc6e3044e1c4a57ac0f506c52b0691e8c74955f45f451d49c5950229ec3b58a8693130cac8ae83f7057a0f5a382cf230ec63c8c382876692e72bdc72a823300de12b24b4d0c9131124e604780890666245248bc6b515cd24568da83d892270a543c287609083314c75d8a4c900b0c6450a46e994c2294c50e8a0713de3edc53f42c78e62415a096c0f90cf60b1c3fd867b0af6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a459283e31fed0c1e18386df09c6019400d8019002e1dfc3d989750ec2244c3af871709ea144411990f308623392183c0650ab2092448c91630f4216dc2188d5e82db2da42db404180ca15640a08c6b0036006400b85b70706010488a80650ab205046358c77070601044088b2d158101060a08c6b0032006c00b8023060e30ac2718e0d0c4a2b042b380650ab216dc2c7848d00823a441e387e51a0630bc0a3816d0f423d842188d86878f01942ac824909c6006c00b8b110fd20dbc48c86cb08361dfc3d987170ec2339447940418032006c00b802309c6383403480cd0c4a159c0208c77180a3f240eb8e16860f138c706856700ca15640a08c6b0b6e006c00c801711e2233401b86ed17e63a4463a83890632186c3c88eb522da20941ed83f5167623ec27e8f4e85b3083c74087e8857b17e4281881884df23d42878c0b0c760adc62c406580ca16da09dc14115e231aa032c14118d6006c00c80170c1631d45e690d310aa01943768c2b04de23ec1f78cf9121a04ec334866d057a23e4578857b22420b6448c413b8036006400b806504de23ec67c890d066e3dec1f7813b0c1631d40a08c6b179a434c42a86ed18560e3c41d911b0836375c0ed8b66857b006c00c801700ca09bc47d8cf9121a095c3058c75179a434c0a08c6b0dda30ac480917a84df0504635860b18ea2f34869801700360064032838f008213e42108b5511f200bc591413b8c1631d40a08c6b179a434c42a80170036006403286ed18560e3c12b804122f609bc47d8a9f084204ec4808b5521fe246430488f917ba1c2c183426f80ca45ec00b801b00321bb46158bcd21a6182c63a8cf924f21c34486413b828231ac42a8e6e80cb05046358e9106fe3a443058c75028231ac5e690d310aa006c00c801711e2233401b8d1f11f20c640328f45027623ec13783f107ea425c1ed8c2b09fa0d0c0ff881b1b0a008c3b482b718160af448c8871107220dc213867119f90af683f857509d642bc30a8669078e20dc13ac7a10ec509be00d80170032182c63a8bcd21a63a4468f8065027623ec47c826f04ea24643058c75028231ac5e690d310aa006c00c8017005e0b64578883d12b219a42bd9205061a1e3c15e42d98c1631d40a08c6b179a434c42a883708362f340a0802f0036006400b86690af623243f783d1052a0c4c85782bd92d2008a13ace9100ca09bc00d80170032182c63a8bcd21a6347c0a08c6b10aa04ec47d88f90226010427c8735107220dc20d86690af623243f783d1005e0a8415e827484df2f34869826f0f462462137c60b18ea05046358bcd21a6215418c8d7f0036005c00c8d1f027623ec47c8f4511e20104466803709f209bc41a831317be00bc61587ad04e633f4103834307ce3cc48bd426f8f4215ec1b8810306de3d1400d8019002e23c4466803710762de433488c90fd6230c8428c23004504ee0a08c6b10aa0c647a2801b0032005c4788037153e38d4210823f1bca35fc5bc8a99113222c40cf894d04960ef468982ad050d01967488319002e006400d804118ee13e47e4806507360f6c1a18345040e033413784570275019600c801b002e01944ac8e91002e006400d8d1f12e501967e4860b18ea05046358bcd21a6215474880190036005c02388f1006e31dc032841b107220ec5bc86690ce6170c18c836f1bfa174438d8931004501965e690d30c1631d40a08c6b10aa3a4400d8019002e23c401b831913320b6447d8965193a2a7c2108345015a019216cd0411f920e6c00d8019002e010427c83d105b20a8418682bd04dd327600d8019002e23ec4b28d1285b3006400d801720823f241cd8e911a3e23e45e690d30c16050402083d105b20a5427e84eb193a1b7c01791f8993b0a5463a814118d6215400d8019002e32742ba90af0fee19a464690ba993b0c6442a89991b0a23c4466803700464474627881d0ed20f9c3af8be50f423272820c0170032006c7488d1f11f2182c63a814118d62f3486988550fea0c5c3f791831b0a266482088c8a1ff1fbc3fa814118d6215400d8019002e20ec3348042a0833f2463a814118d6215400c801b002e011c01b8c770cd220dc41d8b5d05ca44747304d1f8c1631d40a08c6b179a434c42a801b0032005c01b866d16aa20dc20d82e50632266466b88fb1a3e3f241cd904112b20fd45e250418cda187c6c28e619bd627343534d1f86320504635885513322d54336883705ca006400d801711e2233401b8f9f2356008c8bd8f711cb633f46058b691856219630f88649a07006c00c801706320c847488b5711f52f368bd84e31c1a182c63a80190036005c0238c770ffa2f347e48b5d0046186c2b3858f09361824189872d12d12f362718e0d0c1631d43fe81410036006400b8113179a008c2f0861b1f3e159c6de85910b1e3a443fa80cd09364a149154bcd89c638343058c750ffa15cc4648669028231ac00d8019002e233401b8313179a24647618b6918562b0430f8d4d103a1a9c15c81c383863fda638c85720812f362718e0d18ea050463587b31c1e30ac560861f1a9a1a943b48e608c1731dc00d8019002e182c86990ff09c61ff45968fbd1c1a010c01188fb0ace3f9419087b316222462305c0190036005c3058df90b9a008c8bd81410626095c47888cd12d224f43968e0d121a159c3668bfb0936) (ReplayFast.packedGroup 6 0x1e0c2b087d68cf3425c21784608c770e7c78740339c861fec4f7803314c22f4c73b8c7d16fe1cac5038a1d017a29fc246903e80671fec53b8585006629b42b3861b1f3e28745938a53159629fa305ca5d0c4a29a2304ccbb13e116de41b8a888ab31a144264535841e0024683834302f23862290c6990d2e0062282c83705ca20ea27cc39b16c512163978d6a88d3053c89243c78dbe1e1c1ccc8230e22147c5e0436b904e195c68843078ec62af43ee84890abe13d2104c5210b45063e19583fb07ae16d4035806f0582197c824416d86ba417c349413b8ff615f42e240ff8b46169c290866081470fec41380ff0146191c09640ff87f62094413852307620cac00e80ff1a2201c46c480bf20ed03fe035818f1bfd028e1fd8825104e148c1d8832b1d420b0467b80710732063c0fb8dfe808f1a1481140378c6e00be3b8881880470d1c1a181790572251200dc5050b1d00662db8017806e006400d8017005e256401188fb00830fd46cb403780ca156402090d319f62462011c14118d601942ac80170036006401789590dda3a441c4804121a642dc18d8c75006e246436a8e071d922f7c01185671c1900de707896d0046243436680a2805f010486980650ab20504635801b0032005c017924d11f500be02380190036005c0178023028231ac03285590082434c42888f1119a00dc07f813b10762de43d78383049247941ba80430fca2c2c1b581a708d221a42c788fd0c4a0c1a07fc14118d60104869885100ca156407f8b9b106e1ebc00d8019002e23c401b8429153209241c18c9112321e8402388d7112600bc01188cd078e1c94498816d0fce3a8c2b48373097a042402490c504c20824586416d80ca156400c801b002e008c1248725119a00dc3f4816d16150f1e01188cd006e1b2c3f187e50db21b5c489837310c202ac034859111f2186488e857b0cf642b207fc0470032006c00b802f0046050463580650ab20104869885111e2233401b883503523c9c07f83830492010c617829f0fca1b5c434837310c223f405580690b220c1e317867881ff010421390d2808f050463580650082434c42880190036005c02388f1006e31dc183813b10762de407f87af0cd223ec43f8d7b18ea170c2ea8484860f010486980650ab2006c00c801711e200dc124842708520a7c43f40ff8082434c0a08c6b10a2006c00c801711e200dc09d883b129a2de43d087af0cd2246443f86730cee31d447c857b01fe2322017c14118d601942ac804121a6214400d8019002e23c446680370706092414f802f0fca0c641908325064630bc74888fb0f5e49e47e4830710c221fc214810506e90c1e01780650ab209243f2872502db12e48bd402f828231ac03285590082434c4288249053e0e0c017801b0032005c47888cd006e1fa48f2899906e61b3436c86d7084e108430488fb10fe2184081816d1f9249e4748429f97361eb429a872682db01942ac814118d60104869801b002e00648f2842111f6106c124838306e6011c63b810301563f241a28b5d0ba20f6c3f789b51bf20f4c0c286011ba61a6a017c0650ab21f8c0b6802f08e630f20b6c7e700ca15640a08c6b016a3852017c02f0fde1fac0a08c6b0082434c42880650ab205b448c87e70036006400b88f1119a00dc14f8837173620ec3d087af08360e0c4cc8cd710fe23ec4308d1d1ffe09ec3818e90853f050463580650ab2010486980438fce1f8c617883523c900be0a08c6b0082434c42880650ab205b448c85650032006c00b804711e2233401b8c7725122d7402185cd22f63f243348c750d3601241c68837107600bc3d087af08363ba477a82a91de6182443786df0efe01c43b087f70e2644d414f83c3196208ca0b6c04121a6019467d8558808305046358c770036006400b84e31c1a0104486816d0ace008c3fe8b2d18ea16dc7648c2b158231c41e38db1123105b600d8019002e05046358041121a1b340b68c2b0fd220bc0328559119a00dc1838c53163e1b341c18249185e0c941918d9d171a14dc234890b0f610c1e00d8019002e010448686cd09c638340b68c2b0fd201942ac8ef311e2233401b8207041a0c1c01185b70036005c00c832111f60c64748831709c6340c1f78fca860f189403491cf0b1e12543799119103d05b600d8019002e0104486814118d601942ac816d1d220e2418c821518fe0d0c3b483db104905b600d8019002e1bb42db40418036006400b804112b20c1c0b683b187f62c6a0b6c0190036005c0b6802309c638342b38065076231d430d858f091a01044ac8e9106322c4448c87870dbe11dc38b84f500de08ca23bc7870dbe3c121d8c3070032006c00b80411ffa2562183c4e31c1a006c00b801911f601044ac816d0046159c19085b70fd21b2c36a8bed12321e1c58a840720690106020814118d601942ac80190036005c0b6802309c638342b388f1119a00dc312806905ce20642c781790572143455c830711f60e0c1248de50762442c85a85310be90c1e02080190036005c0b6802309c63834173806902f2189440c82b9119a23c42b3858f0a1a21dc4828c0b112e21cc3758037075a11dc2358b0b16221de20b6c04102da30ac18383c78036005c00c88fb028231ac2718e0d00ca1564466803718ee0e0c1248de5083e10742b987fd165a232463a8d3b22f6)) (q (ReplayFast.packedGroup 6 0x28e410909f1042028c06984130732296451186cd184d20860698413104234648468a0f1bc71b346424d1999a220842098df29043034c1cc921314b10d3e6769140830f2b2c50640d3830e034c1a7882119a20c646a98d19141920862098df3030f2084069c0d3069e1cc41cc81868d731ae468f44878caa2cea1a7c34f090d32fe1d1880a890f28cc5218de3197e028c0698731090d378e64a8cbf81a61cc41cc8a3b13ea282c24d903e8827104c65f85671bc6390c51b4de3997e159c06984131bc60d3c398839911e6028c4a84cbf81a6104c6f183991c721cc451a8cbf2502061e1c98405030e209265fcde301a61cc42098fab1ca638547218df9070232fa47ac8f514a9394e5238567148938e6532856714b138564fd856713f137e64f0856713c5197e037806b0cbe09aa6f1cb691bc62b0e64a8ac29bc70e6484f92129a9f353c5304d3197ba1f72410cac3073228544028821069e29fa410c39901a61cc44ff837b04920dbc20d8421104228a2561c399158628ea183c2bf058a0c1a561c0d30e620d3c5198a0b13ea09241bd923b143e40fc84691748827104c096495194da27ec4f18e23144923ce53289fb1422278c6fb8a5488a728245118a2913e6254451043a18122023c3e040d38ff6202440383a108a62e440698827081242842eb83a2882b07fc4ee40cb819602221d0c4531722034c41384090f021da41cc90df200a28ec6988a3481a70d3c22980d30f3233dc56183990f0218643b487fb1012201c6f185d707423664226882119a210546688df911e6283a6fccdf91c2a28526fcce291c32159c6028df913cd38665338beb99f627ea1d0c7fb1bc6114c3cc8cf715860e643c08beb07421fec40385d71bc60e8c40440d388a61e6467b8ac307321e045f587fb1bc6034c6cc83a095db10d423040d3869e034a479ca5918fe27e237dc1851ee60f4c10082a081a7114c3c083990ff6378c403879919ee2e440c58ac317d6017c3cb87690bae1ba440483a308c21bec8c480d311e62d243368a1118fe27ea37dd0ab0df5034e230841b15ce19e400c8d651c32159406981110b9614fc57687de9c33312441f83191a0937e637b8df92501385e518831b143937e66fc8e15942e34b45084df9980a278c69689e8882b10545304de388a61e6467b8ac307322c4c30c8dd3146a34be51d8d2f0b1d374e51a8567146d25ce8648a6091c310848d444538ff6208c4128191100e114c03882c50fc21adc7a84453901206440378ecf0caa196428d84530d8225cc56f840e87331cac3c888e107321fac4048823104a0644162845300e2147c28d8d2504ce1b021ccc7910e560e62470c7910e561f8447087910e561f843f5880710461adc5e0cecf1ea123865fa8bc085d70be417587d8862b441c18a871289ff14c414288b711c2020433b84fe9b7b10d400c42cb8a460b2c6c78b970f3d3686185843308c536263dc8c789b0f28043b589fe9a7712a438b492d8a46017c4964d1f98ca101c73d4d0383ae0e442028ba908ca41a41888b9118ca340a68ec7130e321b845f4882a98ef0cb463b4d09872a3b9a681c40510593396413919910491e1e01086e31f8d061e2028b910f321f440c38da0862b394c1618314865f0cb419780888d173194411401187621e1c2068b150022064483a40eb81d60222344c6890d15336e3f5910699771fec64ecb0b252531de195832f206a11f40444c6b8dbe1dfc71c447795ca147c23b468b8d160062199c333011131662ec8b3298571dfc14e86df0e222d7476589ac81c71b7c77f8bb31caa0ccc25480888157048c09280ab01c52f763da87b700312f4e19583d696c7298c4298a6c96bb1fc447dc7610a921d921aacb5d0ff60cac049829b02c60f4417d869f16c60d841ae8bcd1dfe1fdc1aa823511f61b942e7806f1bc604b427a4bcd8fe215f42bd8b718ec21d9c28b84f486ab024c1958eff0fee171c11a88fb0dca0d5403784f51bc52d8e19581630ff602fc7c685730b9e369477f8dbc96bb2d743fd832b16c6417c14e836116161fdc3728089017e0f4c5b880191806022a5b8c0911872110a5b1c3d107ae26d40da8c3900312d763fd832b1a2e0fbc1c9905f06ba0f4441e83d7085a006405f81811f1a1a7c0b585730b9e336c2e34b499c8627943fd8d9913fa29245098b491f6e295a5a4ce430ff636644fe8a13042a173c591c0bd091a2c7a585c57f0afa0222581c1bd00312b0607981910b4d26d61eb83d1036a110a4b9c12d0cba028c4b983a1946a0e8451c8a0b146e3e7c4ee49758cda28e24b9c12d0cba0e741fa8d530a46197c0c58b48925b0f4c261818500e103b607680889123425c1e941db86322242022c04503b503462b380690b1e3ebc06c80d1125925a63fd8a7714ea474c7218b270e5627945098e7703fe295a4b2c095103620745a9877721390a4e14e829292b31ebc2118838928b1b5c7344017886a10cc00b49358fda2dc2486c6871269242e81d90ca920303dc47ec6530b4d23ee165823491f31fd458148f58cda295a479ca7f14de19b453248f19fce252a466c7ef06b520f621783d08f1f10bc00c472580e2197c18692be8b0745cc0c58ba88b03160c2c08088811706f468440898112022a046c38f1bae42cc90d408b811a022c00c471b90322a2a386cdfb0ebd1bb60ac86148d27) (ReplayFast.packedGroup 6 0x46066db880d8ff246046c4880d028146167e285eea307445440a81fea2f734dc34488468f9b073c3e685610cf145d60b28aa0a26b45ac6be9134a2db28ac3b58a28a2d71dd43b88a78a2831a0c3438018a26b141487f41cd839a050a890c76b0eea263c4e3894f229a28aa787c811248a337488c85cd0baa445487186250ace163c24d91209c731a4434680188f831f646ab87c09a333c3c1cf8a40935338a44d4812d1c723f1440287e8935320444d48db70bb231f489a49a98bb23f6c4d486851a3202f49128f4d0c9e34527edc7ff0bae3f6c63e8a3a9fb720444e28fdb073e28ea7edc811138a44d46db85d71fb544d67148d87228a30ba897c31120753f461c890b301e23f4422f5121a22a29e43b989c31296262c40892451c721894068911d864646d213fc27f181d446688c8a6ea1ff43fc53c8777040543fe3b9876b01f92abe87f8d87155e0e0c4e2511b9cca215c88cc76b14e143b63b58777138e3072557caaf1c8643b288aca5b0ed62962883ca4d0ed6292a87fca0521fe0dec50d50ff940a43b41c18c95138917be2f78a14a1db43b4502838113d943b66c3838121c727a43b589e6a1ab42cc22f845d03aa434e1888070a1971a244264b9b973606cc00e4b9b818a06cc00f4aed839e2bb201acb9b0f5a00d2864cf7112c942ee24d87e30df22fec10a8217041e38bc4358c0b0a1e14242cb84d101b6012a468c3e711a2206a85ac19d039142b61bf8319133142ae3d68b20a13b075c27c4d918eee21ca378c6f11b2141ee6d38088a0eb177c5df4cc39986287a820c5d316dd330e6619075025a289451180a3145e18942b3900513b61fec5939040a0ef17645b750759c9e330a69ec5cf1a79413e3708088a0471fec70e4cc3a046173c3fd8a290d9a287c6cc8e4316fe02f4661848d0df141066028a08a04728a40968a251446028c5178625151a2882802c39f0e563c3a38ec7e50e3a0dca7ffc20f04ca3e22183c4e30f021ecc708865718ca1954183836a9fcb17343614fcb9a3a20b41168c649f9318e47e3c0d90b21305660a858e983b025460e4fb38ce6067435344a1894201a27c1c31f01aa0d1a132c7e30fce09927bdc1a3035246da7a7c1cf0d893d26190886110ba21fc885925a9e63176c2d38ed301d10c0e327903b0d5e0c0a782c37f1f05307e3668c1e8007000c8e14ddd8afa377268ccd1910892086010882089b31b5426c493982c224e2623cb0b242115e62c091c0840b0cb4102416b8aea311a077c57702d50226077808882b7056c044416182c20222072c0e5011103a6074808881cf039c044416782ce0222061c0c3011105ae2bc8088817f02fc04440a98152022200fc01f02d5007600e816a822300740884ef5940a43145284ee793c2278c17389ec9d9327ec31289f89d5748f451b4d8d8ace188c6c64ea186662eca748c0cd00d139ee2b38a349bbb37742e04e6d8fc630ba616c29b05f91ef63fc8521235a050234cc7f9185a1ef461c869902811ef63fc8c2d108e212c3de8435028139a64ee838113e9081611482049aa335446d280889b9349a453b4d118c5e30120aec15d01110cce198833299df1f8c40c85870de932fe0288ff0988f03cc32485a69857187c37f4bcd86321b341bd8e6c969309241bd8f489577053455d4af7904e196c68849698862117a374ccef14ed16ce1be89e4847316cc11c806f1ea111661eb81630541114e17b8252852f1a1463c423b847615cc2bd8565052e028c50591f51cd10a5e11d857b01462f3458587fb1b32114c5088a13143a286c897866d052e32448c98a1688a708ec2bd8573014647d42b2845313da301452f44538af615cc5e6823b08a615f43f8872b15ee081c3fd89691b32028c8fa8b0b0aca11645a48c2b0dd230144f189db0cda32448c989e89857288c7d58bff1856296a4b4ca7714c225a45364b49a1fa2d8c374885312d33e7c4f746e993ca461c4fe44598ff63664051819700660f84429896888a715cc11d80a30ff636642bd91f511e6114c5078a0d151a2852229c57b0ff636642b988f30476028c6238bcd0dd247d422c845306f627cc5c589fc88b315ec3fd8d990ae623cc11d80a3188e2f345858b490dd2214c33686e9232632fc41b4453988e1ba422c83e108a6276a5a4cb4914dd32fe3748ced0f4633a4500857f9bee27a222cc297103a214c87e89e513a2289a14bd12f1ab908ee2bd857f0afa2c2c3fa85650ff6174c65f8b3510160e74051872b08b2130468c868700320a5c6688dc9047601bc27a8c2918913726668801916161fd42b287f11b920a646244d1981462cd42e985730af615fc2e1904f035a1b0c36385610faa49c45e844598ae615ec2bf80910d06157c08885c30d8e1afc2a6845903aa199429187dc852f0a5c21683d920f60f4265fc5d30ff632fc3988b34979b028c58585731a322f343fd8d8922d639ec398880906f2395273dc3a310121cac7558a349b131a5c6c44e69946a30144ee4bcd979a1a5c7014399873229c25e6cbcd1c05395651a89dd21aa282a5e6c7fb0d32438c00c429996160a645e64e538f7a1efc00c4d199a321a6434b9181003137e64f18a551422461c4fd4d199fca2b0c70143998732296a561c7b9002d208637190ec88273ecc505439993d2299c7cf8a1681a706e42e140a381a6390c05140d39586))) (q (q (ReplayFast.packedGroup 6 0x33cc8838acb23d5009e40880df138a04bc6db8027222a04b4922866d0c4a44644d48fc5220e17bc2dd91991b0e3edc87140279022037c4e28e29004e44644d485d918fa361c8c281c586321fa42b28bcc804f204406f89c5025e36dc3b4866d248a390c3fd8e770b9e009c5bf80bc825f204406f880d1389037e0e2866901be1e84097884d0387362400b412f838a037c29c81c321c633cc408812f2232441c8b58db719da2d4c33990ff0c6a361479a881d0bde45b40bc92791d5a445206fc1c50cd2070c8718e2919e620440979119220e45ac3918721096e12ec06f8db712de2d4c33988390ed61ddc87f9121138e36144d885ef11523c6493c8b012229037e87184e30ffa037c88a85d1199507160e190e319e638a40e284e3096a037c3d087bb222a1c8429085730ba212dc67141c59022441c7148db7215633cc408812f2232441c67f8db712de38a492a8bc3038a43b225accf3102204bc88c87ff0ed2138c922861f0d4a154c3eb87dd06261cca0e2ccf3025e35f488c41c399e620440979119220e070c3b58555096a36dc0e28cff226907166798811025e446488381c3096a36dc3b585551c5249543ff8bc30ed219b4339924521da24f431a81c5103a1aac0bc85530c0e1e843ed83131b0e2abc5ea46078e42131c1c28124896b33cc0979107223220440e1876b0aaa1ddc8b584e3248a1ff425a86690cde3ef48b68f3512ca080c3dc884d08360e141268de4896b33cc097911909c61ff46dd881d07b61ffc3b486a70d4a07042a986071f7a12d44b28ba90f721ccc3eb4555a23238a440890ab097615546db872109c614e46dd86a4838738a46798811025e44648839255178629e43b9896f1b6e138c922861f103a36d40e1807d0cd63fda6dacec314f1070e53c8cf3102204bc88c910712de36dc27192450c3e20743b98e2924aa2f0c6da81c30d4d36d64088cf3025e4464883896f1b6e45ac27192450ffa19a43378fbd21fe3cd48b6496f94f21dcc4e18e29178645ac855914517fe26e4648894d19ba0b8425c8f8713623cd44b7436786ce1fa24b2c7fd002e212a303c769233e1482097d10712ca0c4c097866919e6441c40886851b6e20ec20d88370f4225943b487dd0ac21ad4775846108c617bc1bc8db4825f33cc3b48811025e138c56692450c0e2dcc00c81cf15da0f6c40e82e70c323f9488a46079022181c871910705fe0c4c8db412f825e25948834cb38ee632444a68f87137125964088aaf1b0e181c87187ff00921ccc4b282ff1f392596714876918621f62097ccb3039e07544b2841b062620446db86070ffe33cc7148bc30ed2013c92a8839107625343d09145138e40843ee893d0ac2157c9228071003214cc33b842d025e12d48644965996607540e788111b6e181c34e8cf31c522f0c8b58f0f0ac2157c0388eeb009e006415485ef05a2495401a8fdb138e29e44b283e9215a43b24b2ccf31c5220446db803524aa1ffc5e19183127a49144b2911b12a9460e189876905d609cc88fc2071cfd446e4088db719e62f0c21489649fb71dac648894d1372270c0d48f87110a360e3158d829e1f0c4c4088db70ffe33cc8b587690fba1f843d0893d106e491488386750cee20e478786bf0c3220741ed845d071e17bc21383e921fd32ce1898cf3196611842318bab07b60de42f78db50d8a3c1630c881c9b6b181c8718cf307b60c645f088111b6e1a745e1916b0ac2425c8b684211db6207473f83451ea60adc0bd8db49967106c4088db70c0e438c3ff8cf31c522f0c3b4883b10722de43d0914520421dac49e898f138e491433b90c91e0a0f6c5d485ee8c0f33cc0eb8607222a3f6c8e083dd0622186488d911f19664afa88fc7ff19e61da4399881d0fb21f041ed82fb08c1446e30391151fb60f742ed8ec50abe18648e0831119e62b3400c8cb315d93f6e0eb87ff0ed23f6c344830b086613e48da4fdb8ed2075c3348607222a176c3ff8cf3102236dc7ed88370f42446c3648f5d2075446e2ed85610abe1ccc02887d906220c2c038801903764a1a7edc8111b6e075c3348cf3223e13e2303c607022633cc06f86690ffe33cc3b4881109c624f4340867d1b6e00641858c8d0fb1181e0eb81130ffe33cc3b4881101be138c6db893d0c0e01bc18887c10fb22b9c3d08a9f22d9181e08980df0c0e486206fd107102238a45e1924505ce18942b380690fd2163c0bc80af0676126c06f8a791386222c8144cf39c52204467989c510a2446c6db84e3248a3f6c2f7918306220c2c344918721c647048e89114a38340ec1ee5187a20e20448c182ff230e46de5578d8700923e728c1c81119e6271488d876910a236dc8c39183236b1eec39987d8a30f204467989c510a236dc88d91870d0a2b328c3c769102233cc4e2911b10a236dc189918396e6006421a8b869fb7204467989c510a236dc88d87691fb6361c1899183086610d45b98018a3070c4c5d58eeb039e15848cf89c100313f6e4088cf3138a095c55788511b6e138c922911b1c5209247ed87e90ace4454596810106e53f6e4088cf3138a21446db911b064245b42188b8699e720544088fdb230e17644d48c7d1b0e2abc67991849fb7204c4089115025a49142b391831fb62b2c883519989360e7c2b382c700a23fc40668594a307438c8c185ef1f8a461e408911910a6) (ReplayFast.packedGroup 6 0x32fe1f08853103a3af42878d8508d20c6c06f8735197e252c7eb84210d4132fe4298ebd01be1cd41f0881d0a1e361459286ef08d23e2c65f8943146e21dc43388b7111a349c10382151a2227ea693c58507c20c6c61b834906fa2d3a65fc8531d7a037c1f0881d0c321bbc18d8cbf1dc20d2265fc8531d7a0f8440e86190dde15d47c587350a1e3614234831b0056083c43b88b7224a051c3088b638cd2335a48fc07b02a51bbe096882f0dde247c52a8a65146e2d8c65f8fbd13c532fe3958e3696c720448fa8b62923f1bbc48f8a590e562e2c59a8a56923f0f842b382e710a6381c36583e10ace189418d891f14de28ec0ff89e7073e0b1c02889ff1fe20dec6ac491f87c2207c3b4872b19b21c42377c82f07c20c6c36687e91ba61bbc52a891f1c2a31f407c85d316c72d8c660491f842a39e41a446ef87c20cdc2b386ef198243f42e98c7d2502386c4fc46ef8ace0f84408831b066e0eb48fa85ed01f20edc63e841b25023b2465f8c37070e2782234c9af0dde26dc23489cb123e2c1c1038d111346085472789c29a2331f4398839d062617748b7491fa0460df44cf446987c20c6c23480cd244511a637789b707c211a43b48ebd103e215c30c8fa9137d11a61f0891f137622d44df805700a601d403b805500e611a407e86ef136e0c6c36687e90aca17347d485a90c32147c40f8cc101be21444e98d39095d247e37789b707c2178c39d8851103a18644af8d2688d31ffc37789b707c20c6c1d6846913761cec2ba88511d7a20743b48619127a247c2d5895f891a3b6248fc0cd0692081c8df87190dbe450a234c3e1116a11a44df48b590ae2c92234c9af08d21bbc4db85cd0aca0f8418d88b5244603347d485a90c3240ec660831110a2274c34287fd16e6240e5ce8cca916b17343b48795172e3af481d81d510a21b0c34289d288d31bbc4db83e1063611a475e881f10ae18644df837f068a03347d4446986361fa4375895f00ae247c02a83e106fe2c1c0f4894516221de447f88af08d22ada377c3e106361bbc40f8cc1116a272c428873b0ace31142b387e912be015c48f8055128a2c4436c8eb50ef2218448148b58dde33048da89bb0ace22d44df8d1110a6267c4d789d3073e26cc54689c30e5635aa45ad1b51376159c18d87e90d9a246c4e146ef8b0a18944dd86ef025a272a377c3e106361bbc2c492228ddf22d418d83e10c4a1cec4288ebd0ed21ffc4dd87e91e1a03541a482070dde270c49e8def0e313c3618d87e90e76214475e807500e6014c786889b1166054c0f891109e1b0c6c3f4805507c222ac4c18ed786fe30da4c1c6ef1ead22d6312873b10a23af403a807300a60f8418d838908420d148168ba501aa16240a987e9113a22d40f8403b870e0f847bb823f04ae0cdc7868ed71142260c03c803b070e072409149838ffe204434e8857242a2c9427189829d8311b476051f98a1a142c40f51ef8c5620728f5c30b03ae4ae4231805f21ad479e037806b0cc9470e8e1812ca3a731f452151c389c6437c01951c1891a021a8dbc33307ad46d62c2812ca33300cc5038389151115e61c18a06867716042bc8ded0c29089619d8224a30f1fd45f88b0aa30b040c1b951838216032a57bc6d3064f0c9c3f442f185e2422c57b4ad38fe60c5c56942f185e2208a8c0cdcf103a2a2a376c5810322063437684f3019545b631e81650d022fe28b5c17702f2049289ac0e90b51448601086e721d932ce3b88cb2a2370b240c68070a2330ccc3fb4227844e01c2854c4a91d4140fe05191d496db03d45b64b2381462c8a772c1291ed92c8e72191d48067290c59180329b6b173c25a80bc98b315cc2e787fb2152171c0dd8db4964740fc59184b514852c8e5038a1d207e31643958a7f042a1764591903f0ff63b9281fd119143a174c50387fb16de29fc633903ea2333f14521511581d2169a883c1cf0cf143fe0da801c997f0e7c0eb846308be44341628071031a32fa876c7610eca152427a50e380de148c36050c981120d722aac5730b9e34542aa85a8a09f17645bf4ff78e0216a27edc0f30b5915f62e9857d0ff621142e386871bb53ef61f081fe81f3174c2e780f918d93e4607580ca9e5f0f9c7978f909d3f48b48824b6d8f3608c45b685a906ba12a4197479b86be1e6c1b14b4f81c2002474f48d5a3de20723cdc7f311aa0cba205ccf708161e6a3cec6e3209d1e6e32d8cf7169e08c43cd83610fe634ec197479b99ee08c432d8b4f0b421c5c3ce904e818301bc3cd80c09f6f1ff463c8849086e1482787c689235a0062701c7150e321b8c3708b970f2a0fcc0ad84589b6b41546ed84af0b51361e0c683d49a5b0b041ea4cf38c5621ca4d8c07120761afc28c85a28d1f26c42e98c1b19e6380c17d87b90f921a3c00c4cf393622f0e3dd868895d30bec8f34aaf8d0a1eec3dc87c900321b1c0d78b8693631fe434288469353376c260496f839e00624b2c37b070227623deca5b13d2285c500838713a11dae1908d2c81a31894068460793c6036c52a44a18c4a12822f7c6351039155628f8c06825f2ba46c487bc81bf49bc40880df138a04bc2e785550bde204406f89c5025e31f46c38aaf0492390c05e8f6d020232ba2aac81101be271409784b58ff6173c5bf412f9022037c4e29181222a204406f89c5025a49142b38625004e)) (q (ReplayFast.packedGroup 6 0x49b427187cb0f922bb436286c70b3649c2294c71707471fac42542d98d0a035e271814107c20c6c16c869714e629bc55d8ca101ae29c436f87b30a521d8413d83b508362ccc91f40d787c20c6c0a0869714e62b644fe8389068a0334583820b1ca20e8c4a3898709c62acc2348e6b18ea207c3b882db1c3e1fa41db91110aca159c2b7841b0e7e295c01285f701ae19a44f2884d0ba2019c3dc8b9d19c531d64a3898708d20c6c314862b18e9328634b8ad913fa05045398389160e394416c8a6f128e261c27183a3156611a41f0831b0ed21dfc5cb881f1b7605bc3148c7590e611d45884ad982821a5c53982d914de251c4c384e307462acc408884308d20f8418d872d06262b6420d8435086640b45d28c75029a053c1bf85271aae2c1c3b4877f03ca207c6dd8e6b1e912b6640881410746210c18982d90d2e29bc3968a731576138c559846907c20c6c19b837f068a2b643b4877f0f26207c6dd81891cd60e6c4f28f77194221343ef8d650ac532864a389870f421ee43dd8c7509b217fc0ca82831e912b66189872d2042355c56887bb18ea295c8008ad895770f841038ed68d2f050427183a31566204442182d907c20cdc42b861f14f6207c3b4869715762a045e6c6df0f661d844bc8b658e5a408255dc3e10282138c1d18ab30c3e207c42b881110861dc43b98bcd0282138c1d18ab30a4e1fe420d8b648ff305044a9899308d240b45d2828102962aea34bc3e10282138c1d18ab30c3e207c42b89531326204442184690ff22a043b88bcd0a4e1a5c20d902d174a0a040a5814d227d1a5e3dc869710992f366458b65999a357c3dd90708ff30f840a084e307462acc30f881f0ed20b6442b8a7b1022210c36f87f90f6648fc3af8b338a8e3b2c38b4ad18e5a0c4c4b28718956729a442b8a6287470b64271814108d20f84408831b1d7a2074287861923ea377c1d1894314c6361455990290ee6222c4558c0b06fe2c1c1a28b110b0a159487b80b1091a03845238883001a250410d4ab389c60e8c5318d8502820f8440e8ddf05b2366c40891f514ce2acc1bf86df12860f8440e8ebd0a1e1da4234831b160e0d1456882b7016212ac2548c0b21da225c5b24ab385b2138c1f0881d0746298c6c289430282377c75e850f08d20c6c3f4837f1e5e3f5a1d1c4e302820f8440e8ddf05b2366c40891f506fe0f845928947130e207431585851d7a143c234831b160e0d1415b887710e622dc44584750fd21b2c28881e915a2123452482db169e449402483a31c3d0b6e735873d05b511d62f68e8103ca44421d1c47509990b6627186eb02820b645348a6310ae3af406f87b307c220746b786190ed20c6c29483a3083640b413d87610fe230e400b8ecb221e43da1d1c4e3109221343f685471d960dfc87b42d98dd605041f0881105b2210c1d188570c3e207c06f87b31abe1fe60a085eb9b12322a294c7630ebe09ec3f58ca107690e8e0a083e114e60e8c10b8ed687470f841d1881f0c5218ac4a3898709c611a418d88730a5236ec36787e90bd63a04141874a8a53251c1f083a3103e18a4315846910e6222c43b88b7181618940a08a73130e0c6c39a837f160e0d141078b4f1d023ddc55943a39022050416c884314e624744fe8313128e261c375846907c20c6c3b480df0eee1dd43d987dd1bf60dfc3b18b07128a09ec10782db9c3e0eea16cc4e3028211a41f0831b1d7a20747c58b250a1e377c315894710e6251c4c3837f1cfe3f3c16c414187c20e8c16d8529103e037c0a086991475050629482db07460f8440f80df02821a642e78e770ae61cc45e689f48a530b6c18d83e102821fe430c852895673eb43f44511856e433c4c142db82820b6c5598510882b1cc4599414185b610540a08511a3a600ca0a0ccbf07460f84408868f0ff247d440f876901be2eec3d98849083606f4816827b0ec21d8c3728547028213d428890d6882b32fc1d182db07c2204466d868f23ea207c06f84150d3228d220ac2db074632fc66d83e110221a3c8fa881f01be1a642eb841499b729b453089730c4a319c2c74cbf85b6470a559c2db0bba27bc559803287470b6c72683a309c600cc09685dd13de2ace1be8b07040e3444521496589563d4247ec80d146d0e8e4b283e105b6393447e87f9066e175c40683a3163925961f082db1c9a23f43fc8b411a5627740ff85cf146923f640880330e5e174c6e79181103e47543b4831319b63662377c7f11fed16ce1ce8ab285b71bbc2d985d907c20c6c16d896514761cac4078379160e0d1410380cd11f9259637782db21be320c4fa42db8b661bbc2ec846907c20c6c63e902312ca2c1c1a28207019a3d2c65f898d11fa29944a2898b1a26108416d902c91fb17643958b6f0fd61fb447e8af885b7176463e902312ca0d14056817104162c5c01288610c5222cc40f87711eb20b6c1b74cbf87c20c6c4b28345160e2c5c23489d712d627ec6898421019e251481682ab03ca387c55b8629114e207c3ba821a92cb0cdc4b28eec8b671bbc1f08cbf147234945378d27186e0dec4fe87311c7616ca693c207042a34444fe4d259c9e1bba65fc6ef08d20f84408831b10a6361475e881d0ed2143c30c8cbf0dd6349c103802b056e34946358877115a2ac412b8d110436495c0f28f1f21f5349e65f872b07c21bbc61b83791a79) (ReplayFast.packedGroup 6 0x5ec015846907c20c6c15788511d7a207428782b705a6247421083891a823d4c7eb42d390a205041698967069224f44f1434982f63af415b83e1103a143c015846908ea33ca169c3e106362f841a442af82f600ac0a0846907c20c6c4c989eb127a29a41578a030e5a29ec5278217041e251436687e915263a0470f88b310e64494315885a855f05040bd893d14d211a41f0831b070e35e47bb8549149e18a440f85090a060abc25d86750f5a14ea157c14102f624f418d83e114d211a41c38d791eee1524314881f0ee2084401589930416251443088b3224a053442e8a4f00920b8c4ea8a9b205a0b4c130427d8d3a05041f0852704fa0abc211881f0c2624f453446138282264c0bd802b08d20f8418d862b0c5215341db9111055638922a6c6290c5605044c9817b08d20c6c2f6814f0a92280c3968a7b042e403a2a4c9930056251401244238abe09f434e82af0a9a05044f589930a4e02441f0831b0ed2204c49e8a690846052c2a487710eea2a0453d8bdd0e5a3d7450183871e260d1452e80cd0bd340ec7d4442382f600ac23483e106360edc8888833084a108c0f291b30be915260bd82b70ed205044c9802b08d215222a6c1411326149c048817b005611a41f08ebd103a1da428782b7127a29a431585499c4a1fe45408fd717ba08543ee831314050abe293817b0056050423483e110a23af440e850f056e24f415785850692259c4f1894f0c563f5c439821508e90d260bd88511d7a0adc1f0881d0a1e00ac234831b071635e447b84210bd10abe0bd88511d7a0adc1f0881d0a1e00ac234881106363b9c1c58be11af225fc52a8e250bd109f62af80910d3a05ec10383e1075a0abc4288ebd103a1da430c8d570fae0c443da854f0a92153406f882904fa1c6403884a70692184c80e857b15e6263606285ca869305ec4288ebd056e0f8440e850f005611a4408831b1dce0e2c5f084211af23b6c47b42af828227ac1578fbd14b90abe0a089eb0abe05ec103846907c20c6c689842106fa051c81681e505561a0c13e8a7b131a280c1898bcf0fc21f7c3b487b5103e2a0430c8613157509f62af83491aae1c6418884ab207620a4038417b85b205041f08c3702f60abc13e837d13d50d263ca8b97207620a213ec2d902820f8461b817b055e09f41bd8a0284fb204416c814102f644cc7f681d718ea0c6c1f08c3706920334157899306f211a4189872d09f230cc20d902d174a05c40568cbf003214cc17d918f1a9609c43ec8a8104461da413e8283103e2b6452e80ef21852b6601486370b122b644394cbf83ae13e40dc8ca18baa42fa63ac2d902820c6c1f08c37069205ec1578a8908d2344c1be8171015a29ec3668a4f14f600a463a858501c2222c37b8a931b2131d65278a7b16022972619c1d703e24ae24aec5ed11ed0abe19b8851234107c62af8d570fbe359402f895c82f70c6c1f08349005230dc2348ebd103a143c0bd81f10dd60abc63a88671fae22744468ca107161fa439e83b5077606840568c3302a5328623483e1103a3af4287831b069200a40f886eb02f631d47eb82af05b205046508a8899733af418d8ca18fd2108439e902c98eb0f8461b837f02820c6c35082d908422a22157c31b07c20d2440e817b1d7a30dc2348589016231d415786a1077606842f681531136222c6504c75816216240bd850f0052219c4468ca083e30c6c1f08349103a05ec0148c3703e216240588c7519430df40704c7587c2207475e850f05b211a418d8887111a225c4338f8b055e1a8453f83bb084a17b40a941f186360f841a4881d02f63af42878029186e050423487e903e20e2c067899314f63eb496341f186363af406f873507c20d2461b8141066e07c49008a7a98670b9c07041f187c220740bd8ebd0a1e00a4234831b1f163e244338877113a223445b8b4f224a18940f84b338d3a23da48fc6df237d07c67dc83e1103a3af418d858901aa1fa40a981a1205a2e9448f81f088eb0f8440e862b1d7a143c234831b08ea2cca5e6cf5920592cce28887e8960f1a1461987fd18723f7400c494f88d20f8475e881d0c56253c8144ad99e3a1fa201dcebd0b0a1dcc1f08c43103a1864287869d08d20c6c58b8b07068a350447b80cd205239ac2d388ab0bb6253c003803912ce00ec10d494f8a1e11a41f0831b05b611d43f442db8dba1dcc16d42d981ae0f8416c8769103e18644a78297852e17343e2922892df2b344b7494f87c20b643b4881f0c32035c27188110d0a3aac566894f12df1ee44b7895c8b37426c07742d9929e1ee43dd801905b2035c271831b0b362ba421a8b2d15b1166e5c380d687471eec34483a30f720064389859b0e2d2b666e98b109537264c4a98a9a9577264c4a98a691cd605340a78e1f1e921dc426c494f852e035a48cc84d002e2dcc2af831108a240ec36246979092211c219868885b3035c16c8a3d0a531ecc14b42d989c6050423483e106360b6434b80df14ce263c4a78a790a52207c58386290c56085c439847518911a5e06b87b3170e106c219902d0d1209ec805884685b305041f0833705b2081c61b8bcd0a530dfc54042d981ae0b6421a843300321a245b9855f0f720c4422886c50d8e40ec2948cb90e2d14a67f591bd08f6154216cc0d710220b64566923f109a1ee448c85290b360e8c389459b839e)))) (q (q (q (ReplayFast.packedGroup 6 0xeda0a2c2d9000a05045448337234100ee16c800502822a241f08337103a46846a04005828a00ec1f0814105b200147f6881d066e42dc6f48ab105a6108a0a2c3e102820b640028fed103a095c0a2910f1a8105160a082d9000a3fb475e83e1103a143c0bd82b7005611a418d88670a2222743f48079084a25dc1a4800700123fe203cc3e1103a05ec8168ba503ca17b4003403b828228fc002c17b0056081c16c814108d20f84408831b066e0eb413e8005007644cc0eb807914060c4c1cd84f92572106c886902d174a07941558145034229ec10d872d114e22b461982710a6606f40a4887723f2054c05c814f14d20abc52e86370b290abe31e83dc82a7075c27c831307361cb41388c330a66065444b8993156e25140a94149932605bc0a4814b172e2adc534871908ce12b431e9170834305040eb8a0309f2106c5d2814707360c4c95c817b040e204419b83ad055e06840b7814b082e29a4166893d186609c43ec85d50a662ba485f81bd1c8e2d1c77142af88362e9418d80b91be506860bd814103ae280c27c841b205a0aac0f28ba505b2264c23483e106360eb40d082af032a06f423a881f0c32486223ac7750a910abe0eb8a0309f20bdc222414582f605040eb8a0309f2106c81682ab03ca2e9416c8207075a03340b880ad028a29ec0d082f7229232820d0c14114060e6c0bd82070626264c23483e1063609c4527893d14d221640a6854d1526152440f4145819a075c27c839b06261cb465f8c330a6609c203cc81105b2050401d913304fa17541f08469028205ec103802b04fa001401d881105b244cc10a8211063601e41bc8345019a344c0b88421205a293c13d80ad14f6082c0eb811303422a041578585028a29a4305881f08ea3f5a0a2c21514f61b7c3bf893d0ec205145ee44758ace3eba157c77f1326038448f888714d2251455b41a1819a082c10889930342207c30c8ad91dba184c3148a688343264c3b8873d0c262afc3f4414584ae014409e821514f6081c0dd86c30c32207c3b48719091a16241058211132600ac81e861280f3050416c827d102200ec89981d707c20c6c1bd8345019a095c02885d5028900ee0a08005132609f40bd802b08d20f8475e881d056e143c01d8421205a079403c8257042a3f5c39e817b00563af41f0881d0a1e0adc2348c0b05b20504408831b066e253c3f492151c5e2cca03ccebd07c22074287817b056e00ac23488730282264c18d851108ea001c3f4403b82820f84408831b066e0eb40b7863502ea350453983b706f2075c20d8996800b0f84428881d000a0dfc6a0400590a23af41f0881d0a1e05ec15b802b08d20c6c433887310ee227445588b700762ac412b85110fd200141a48007001207941da83bb084a054a003c17b1d7a0adc1f0881d0a1e11a40158877116e21cc4558867113a0c6c10d8c43224a02e40a9807b03422f32002c00500f2001c4c3821b116a310c818403b82f600ac4288ebd07c2207428782b708d2219c44e8c0b04fa0c6c19b869d03ae0b4c288803b0fd2379c27c841b205a2e940f280b90bda23dc0a980791c5d09f60a083e1102209f489e82af1562095c3fc853b164a261c1a4453b87c20504408913d103a47d42c28ab104ae3af4287817b056e00ac234831b13c6298c1c58d791eee219c439853b113a22ac621895c8ff309f40a08811227a0abc55883e1103a3af43b4817b040e178c49e87f90dd61c6424688b315a20504408913d1562095c75e83e1103a143c0bd82b7005611a418d8a5713c2216c6c2838b1eee40a443388ab113a257610d8d7b1ff11fe62f182af07c20504408827d227a207475e817b01be1cd43fc912d0de6216c459c62f173e279242dc3e113c20e2c7bb853a8ff30504408827d227a3af406f87350bc60abc558825707c22074287817b056e00ac234831b0b0a0dfc1a28d4110ce21dc288888d116e1fa45a780b10a773af41f0881d0a1e05ec15b802b08d20c6c1c58d7910ce21dc47b8fd7113a22dc10791251af6054a157c141102209f489e8ebd07c22074287817b00560b64234831b1bbe29cc2f18d85055e14443f4817b00563af41f0881d0a1e0adc2348867113a050419b83ad1a2602e40a98f7b19ad0abe19b8257242909f60a082af0a7627ac3fc827c90671dfc48f47f982820f840bd8207042a29ec18d8f13070e0d140668f771af211a430987f914d218a440f85898ed21dc42c447f99fe62972309ca5d132600ac01289451fe629a213ec1410a7627ac1be853b028227ac1f0831b068a036c7bb8d7913260abc13e869d02f600ac2348d13084240b40f282ab0c26207c3fc887311ee22ac43085ed04361b443f447f987c20c6c234814102f609f4157853b13d635e47bb834501b629746898421205a07941558613103e186406684fd0c5229a43fc889b1e8a054a3fcc575132600ac45588610436119c3758ed48c27280c1898993040e1da4810804f04e62ff40ca85490eea1dc453d85899d362a022a4c02b10ce21cc288889d10c21fa42b681528a771a741f08851103a0b4c1bf84239a8200ee18d846902f600ac1f0881d1d7a143c28887e90aca0adc43b88b70d3a0d142c488f7069217b4003897f00764492169c17b10a23af415b83e1103a143c0158469063624742108389174a0d146a08fd7197216244ae42af8d3a) (ReplayFast.packedGroup 6 0x1444341855f0fba15443c18d8f0eaa425c7cd88288a2313b43f689bf246a15245aa8669139e48144dd42af855e26bc28889bf0a92273c1fa87ef014e24b441245498fd6215c70986690ffa26744e9861f0c5e253457889bb136e271c3d08c228a2326cc04e89a3135e14444e7853b0fde019404e89a30132026c04f8125019a1ff44e98af1099e1c7c1b78319134e0fbc571453ba13a267a276c85510a226fc7fe89ce8967056c03842af855e1ff44e942af8fde1fb43ff809b013e26bc15789bf10aa1aa44ce86690cda20d430c89bb127a18440af860f09da130c25944ed8fda183c308815f02ca1fac04e89a30a76270c80e84ed045a49ea29dc4d300ee01d4039805700a601545ef803b139e2bbc10142af935e019403b807500e6015c02980550a22273c428853b07b60fbc40d89a70ed20c641a18207055e03f43798ed8855f1fac157453b8fde0f4c4d7853b00ca02744d1809901360c4c84e845d133e0e3c09289a71df2036c7d489b68a771fbc4d78511139e214404e89a30c3224b440c831308c2051435d80df0e5a1f82288c7ef07ea472c49688268a0f215c7b289ce81f30e8407c4065935e01941bf89a680cb141c4df809d13460194417873b0a5a14444e7452d880a2aa45d4451190ae187c4ce406580ca0e144cf406593a6141c4df8511013a268c1bc853b2166019429689ce80cb0c4c5e28465231207440e5856300ca2e4486b453b93a6141c4df8511013a268c18983790a5a273c202879708ba119408e91890396146c86b80648a5b215404d809f1db21aac246862f21ca26da288c09d134626cc03b807500e6015c029805519f249e447680fc8a0f0de404e89a306fe0e144d3899f135e075c189909d0282106c85984050ac2273c21189d310a211a436284758cd220ea234c52318aa20e2211c5611b4210d434480190d8a148c4e04027862620e441b841b1756435422e81cf07b62f7440d8027082f1cb45c943a19ae2088407740f981ea35c411590c2813b03e44e5809d01320e0c7ce42d38202391207cc2d3135e026c07c89a713663b642468e431b6a267c7a389b681f326bc07c87fb164d03e6039807500aa01dc029805701fa1b344d789b30ff612d45bf89b701f21a6406f8bfa81f3274c7e280f9137e214c4ce434990aa21444d789bf139e0b6e328879121b10b4e05189ce855f257c38b42ab857e319213ec099013e133a11cca8b2336368a0d0c5ab091a449a0bdc81b15fe33bc1f283e315ee48c20a9c32f0119053e7938243171a14dc25e41498a5a1a9a0a2c1cf0d7634c20a0c391257100ee278803b16be006209ec29507ad01e61c78ba680771b9437381670fe61d74275909707ad00ce03c80330e5e2cd401d407980661fec01d8adf0b76290a01dc03323a6175c3fd804f0066290c5a08033000f0e74189873112462b7c13c81f5047100165cb879524a5000e1f0881106360cdc0a082d9000a001c5039199242a0d14066803b000608fc74c89ef14c2075c2ed805100f1000e01d83e106360b64002800723320d1406681411512281c48e817b04163a2c19b8811242a266c0158469000604f44398e810fd2051440f86190c4a3ea4530414585b63f5a09ec5e323320d1406691f90c52207c284813d14c225cc2c7413da332281c52980511c6627bc0eb85db00f304f4080920a80070f8418d82d9000a001c8cc8345019a05045448a07123a29fc19b8811242a05ec1038a6d000647e403c881f0c6e141c5308f4b14a6176c8bc40798ee220cc542400385b200140a08a89000e281c53683e1063646641a280cd02f63a2c19b8811242a266c2348079103e000c7f98a60800700ac43b89051816082c71780d50fd2000c012407982f600ac16c8141000a2a240038a071d1611a460583371022485434e83e1063646641a2820b133623dc71780d50fd21b5c012403b85b20014521400785b2001400381451485001e01d825705b205040028a8902f600ac23483e110220c6c53b9133116a3af440e82b70a1e219c288889d0fd201e4003800903ca2d6a0a2c2d9000a0504544833723420b64002831302f6081c1f0831b068a03340a28a7f0e5a05244f7804f01b609cc530814f1e821cb4189903b0ca61e5457c902105d6355c7b5414f85b200141f0831b068a05244f780db0b9a29820a4c2d9000a051453f872d07c205ec103831b068a033418981d70736427461982710a6606e42ea813e828b0b6400283e102f6081c0a0831b068a05140568313007611a410b820f0292053c4f7839b213a09c420d823d06dd053e18d846902820b640bd80050076083c1f08345028a02b410b8149040e294c189802b0226013c139823d195e0dbc082841d029d05161f0831b068a00ec16c8005028205ec23483b72222106c13d81e505ba0aac84e89ef1eee036c53081450292075420d909d062600ac1038a53009e09e41398455083e15cc2e6814f14fe242c5cb82ce829f08f44cd91f71719052612b899b005624f43968a6d14fe053c5294145868a42744f780db14c23ddc066831304ae266c0158461028a29b452981490e5a29fc0a7c859128a2a4c5564149840e0c4c0f8804f04e63ea4329805f20421e845fe8c1f14fe2be436f83a0828b18f433d8fe480770b64002814107c2204418d803b1fda44cc1898145068a08fc0b889ef0f1a)) (q (ReplayFast.packedGroup 6 0x24ec290409d807233344cd409b8072070c4cd4039813600f401c803f0e522e34393898f13161e843bf87dd0fae0bfc396896b0706098204dc55312f600e401f84ce813308bc1c783130e5a404c13c827100ee4424723804f02662d9a03bc38f0e5a08bc18982792026100c57c86e121de039c02740758dc61b8489a407386464782032c29d052a05840ab84e900e1015e04789b480ab01543c08b09014629ec4118b15078e2cec396847680ab1e0441280a307ea28b45ef80531c1e29742b38781161228643668e0680a7028c534403b8c6e37d2003c9af0076272c04e89a3000e174c63e4007813a268c01d89cb0ff61cc431d8b41009e001a01dc9af0076015402b807300ea01dc029809901fa01944df82770a21019603289d30076027c04d82f7086a1a2400c87b90a9a211a04dc065170e274a032c5490077027c11e805500ae01cc03a807700a600ec1018bff007601944d789d300aa015c039807500ee014c04c80fd013e08f421890470f420abc424406580aa015c039807500ee014c04c80fd04061b3c04f823d00ca26ac190809706e61fa44d789d30e7604042b389b7165a2da44df8c71139d00ee032805500ae01cc03a807700a6026407e809f047a411c3d0803b1356025c6f289d308361624424403b935e015402b807300ea01dc029809901fa019404f823d208e1e840fd809d134600ec20d8e4706de371c18c83f3134e2f4c0c08b80807726bc02089cf00aa015c039807500ee014c04c80fd00ca027c11e90470f42376412a808f012626bc0fd809b07b6425c1f983ef157a20743c189a70fe218643b1803b06323b2c4dd90f705ce26da04dc05500ae01cc03a807700a6026407e809f047a411c3d086cd03f60f541e88ba30fe61fd418b83330ed21e0c6c787850ece1fa423e86611ee633bc2d589b6813326bc04c89b7024a02744d1872d013e0c4c5c982db0136274c0f88b7320420bac5fe843504aa07d41d141f1824a026c4e98099136e1e5481d82968137049404c89b7013a268c396831317260b6c4e7809f047a01941a4809b0ed22e5c0ea881b07b62ea42308a95134d077e40d8c0115e1026e04e89a30626027c8108d570fc21e845fe87cd153e26aa04cc125013a268c3968585013226bc1898b93013621444e7879116763f2a04dc09d134626bc09289d317e6273c39d85670e5a0c4c5c9807700ea01cc02b805300aa01a406687fd160e47742dd8b8304050266092809d13461cb404f823d00ca026404d89af06262e4c0ef8097135633e484b89a7257e41f44cf41df824a02744d1872d135e0c4c5c9873b17e6273c03482e7019a0f6c8ee92bf134e036c4cf4125935e02744d18313137e077c3968125139e07c413e8769172e0b2c4db8e1310360f6c6a6881913761cec30c82d30cd21f7c3d08839083648cc5fc42d3813a268c189872d0ac637ec6b2853f12c2054c4d380031356057c5fc42cb8c5e267213ec09d13460c4c0f882238e5a3d420f8c09d13461cb404f879305d61f8428c871904460952092c09d13461cb43c88ff51a1e04920efc09d13461cb442b89af139e141c18987911d9e049659d8824813f02744d189b3013e077c09289b70c06270c0f889bf10ae26bc4e7850706261e445e041f1824a26dc13e89d31366180c4e181df09da01942dd89ab135e02744d1831317e62cc44e789a713a2267c0eb839b213a4afc6d081f11b7909f604f89b3024a26dc30189c310aa21444df89af17e6273a092c09f04ee26fc09289cf0b9a13b404f8277137e21444e989af0b3626cc34285c1096e09f20efc09f136602744d1807700ea01cc02b805300aa1cb407e8603136e077c4df827790ae26bc5b489ce83bf26cc02a805700e601d403b8053013a268c39680fd0c0626dc04f81df139e21444d789d306261a1458385cd155e24642ac8fa5052e1f3c165844f1d8a43820efc9b300aa015c039807500ee014c04e89a30e5a03f430189b7024b2da44d740c58c9e3d9a04fc1df013e106c09289ae813f13b406289bf04ee274c2dd89ab06421a144d9809f0132019426784b706e226bc08081250b9624d400b4277813a268c03b807500e6015c0298055135e049420d894d138e11d441c87a120421dfc16980fc824b019476c848d1366027c04c84cf096e03144df84ed013a268c04d909d0626267c027812504e609dc0668207071e269c73f80db07b626dc23085cd19961abc2d641df80e601d402a807700a6015c4d9809f0132019426784b71db203144df84ed013a268c04d81df0e5a03f430182d3136e19a434285cd13a6171c080883b024626bc20d853a83bf02744d18573136e126c39689c2818b26cc04c809f018a12dc26740c59c2619a416989c3013e026c355861909da1ffc04e89a31db2123430589b70c3618bc4dd89cf127a15ec30885cb104203143c881de8c17019404c809b199615cc2e885ab18e6267a169c9b309da019404c809b013e180c26789b7096e332c2b985d105a6172a2ddd17b1a6e1ee478744ed89da26ac2a6858993661ff44e9842100ca2a7c6f2871f04f915364d787fd13a6152642a8851137e273c6d48bf317be2da48af8e29137626dc8e889a68a2326dc30189b289db0abc4d9841b135e10c44e9842d085e006427689af0fde1fac04e89a30132027c18984cf129a12dc4e38bdd1226) (ReplayFast.packedGroup 6 0x29543fd8e1d13c6265c4fd83871316299410a8a4700921ffc0298a6b10a6250c7c58d8512a20b2c45d8f3c92a3214c8b248f38ffe014c51b8a6b0b0a265c4c58a65148e390c479895108920fbc1aa80de92e7400c4b98d14882b176420a49978ff6366451b499392f22f5a4c5ca37101a262a4c7c7ff00a5262e39587ff1cee29a43fd9005164e29a43fd8b4113f609240198df9040e2ffc6358a66930f10c451b497f889e2cda4bdc32b1fa925de1c08ac8890b0e742424973a4423db24b5c091011e1304010825492d3487c7b649678a3e3d3462c496189523fea360c6c109bd257e46d82ae927319648668cf6922b03bc2d548dd8ae63c5a3cdc39521cd1d5e04485a68e5f03d45b690c101dd1bb6254833287431fd41d046c191ba141a306c0f5072a08bc3cd46018d823d4491c8562854312ac15045178ff641da21fc0f70f3a31ec03840c18e5a030219dc5cd14e90aee37086e301cd0a863c98718842308441f38e7e8377088403c418da02a058a09cc2b5026305f430940fb89c6023c0b2916d054206ec010813101f604e41958915037a2fe430c864723aa476209cc0fb037600840b285750272191c77e8bf90676139c0c690911ded04e627180fb026245b48ea82a102ca023c71c8bf90c32476207dc1bb0aea03ec27986e51dfa41fc14a91fb059a3f4a098c1bb004205940478575085e10fc48a87ef027234d409881ad0b9506c6540837f142d04c6217816502722fe432285fd0a2e3c52094c131025216a209cc43f085e45d40dd802102ca15d40d886011dfa0cec27385ab0b46063484b85fd00d60aec829813908b518060d8842f02ca41fc32285fd0a2f0aec33c44f78eda008a21fc42f037605942ba84f31dfa40e483f82950bf9106606f881887f3411c53f41bb87f205940dd8f15052a2fe427183331f3210bc02b805f08321fac3b087a10c8e45b48ea841b24b110660b281bb17f20ccc78a8f99085e138c20c83f9052a015c162805f0aea185c3fb8757127a1f6220cc16503763c54199843f1f3106ee1fc83330aea06f40dd860108323bf21fcc57501221a4466742a182ca02442ba83f912c20a84199895f1f320f643f5907f1e2a3bf40dd841909ee24e428b81f7237d10660b283d31f3213ac40186ed00e10a86150877f156a183414a907e854312a4370802107f225840b2808f122a0cac150818d1e290a8649e9044831b0084047857520fe0a8477e85ab1fa6139c848818d212e10621fcc165011e15d43fd808307f241fc78a8efd037a1cbc2d5895f09ce13cc03882a1031a3f4a4afc0831d4224e2397c57509523a8487d43f98ff605942ba83f909520ccc7508fcd1f310fe62ba87fb010605944af8f990fe60cac822872f07f21c5c1668d2c92bf15d40de872b12bd25860b281bd1e2a15d44b3896102ca06f478a81b90aea1c2c7e684a90efe0ccc57d80ca92cf05940de8bf91e2a15d42d08961927a257e048904517621b84667495d8b02059c30a494f821e032a310c7730ee20aba2fdc5fb0bee1e5431082d2926b379c6528a02925b042c2e2492384523dfa04dc8530135247e28c84ec8a93152444e491d84be0984158886892331444157417b89362c0437a82b710f901ce23a82ae807300e40394007800e05ea482c007153523de0038fd691db00e400390ba894300e400384a09187001c65940158072001c00a48b3800e00e460e44ff8072001c27f4535800e14d2012c00700720092443c039000e47da068c039000e0342442c039000e3ed2137c00704dd21fe00380392275008e003802290fb001c9184877800e40a243ac0071c41077601c81dc90e7001c01c914c90e3001c7f1486980722c32433c0391f75218e003803911092186003803920f1217600380392079216e003914a8773001c01c83b890b3001c01c910a906700e40038e1e88df00e4003846e904300e400388c29013001c84347f9800e42123f6c00700722a923e7c039000e37c23cac0391d011e3601c800715b91d0e01c800715551cf60038f868e7700e4751471f807238ba379c0071d191aa601c80071d650b8e01c800705c5198601c8007157d184e00388f68c1700e40038be48c0700e44e6425b8072001c12d458980723bc22a6c039000e37f2007c039001d152601c88628a7f00e442e453b8072001c725451980722182288c039156d141e01c8007153113b601c800710fd11d6003803919f9113e01c800710d10d2601c800710e9020601c800701010c56003886685d7001c43b405d800e0172169c00710e50b2e0038ab8855f001c6054297800e00e4438427d800e2b5a13cc3ef107909de6298a7d14be318492086f884cf26b428a912084070fec7cd8ce483f30c8451641f59476314c51e41f18ece151c5b8413f8396043409f41c39736171a0b9c10b027d04ce003803906422a7c66b84211c6a36fc4cc85391bfa020405a80b3116e1fa468983bd055a1d0a092c1f901ce1b8411a401d89c60e441f7832b16ae10c4092887d0396007c00e80e706b904961f78968813700e42828cff1cc100fe0109034807b0ed41de8173033d00e601c87fb007a00fc92a86cb0daa1b344c7898b0efe1c9c3d0872b18d62d0c3ec880904ce0c54593809a813b212463c91670a41026e73b87110e2646f44bc87628073264c4bb803913361ff404d809d013f))) (q (q (ReplayFast.packedGroup 6 0x20b420283f51e762ac40f5426b84ae09ac59d8071105a1da43c88ced1c522ddc8348a16838b20bc0eb85d51a0207147b390d90ed21e446768e2917f507160eb865518ca347c59d8311072211840e28f3a858f448c63242c386264afa120c097048204ca14cc0a3228e20bc3c88b910cb633b432686570dd21e8c52d87ed14cd097e10882490825094639683130bca40820fad1931e21076631987710dfd038e0688a350b9e09444fa80e3184a28ec10a81f50ff6202c1bc87b31092071620d912881c709440688a350ae6076440891d500662ac466189f501a228d419b825f038a1fec39580e284bf481c019425181a2437c51a41d9822217640ec89f50a2e071651d86cd0389076608885d9066e0b1c009411181a228d2087ca1701b627a2068c5f5021e097c7e280d10b0a28cc51d849b025a374c3668cde821f097c2c2812d070e159c08785df022206b46f18a3a835b177c3fd8e0482231fec7028a0a821f1614068812d070e159c0878a0d142a2f9c24d8cde821f043c4088585025a0e1c2b386250222279c06d9242822304444ef8df713ed044624d8585025a34cc1c3410f8b0a04b41c385670c4a043c1ce8d2e821f097c39885d3101d034612f87fb20821fec12f80d120ea06b43f885d303b2043c08880910d0e300c42241d98fe2171c2e286831805043e068825f03b206b43f98585025a0e1c3fd907510220944087808f20aa0d841ed82e682770a6c889410f8ba604ec2af810e84a3174c3fd90750d3e2b7c128880b16861fcc096868f06a6417c11a83d700d60b0c8f3843d1f1e1f242af82fd021f300c00c857d021d07660688fc504bd06b6068825f1f8a06b42e9825e835b0a6412f81ad0abe00640ca80d104be1a3c2c2812d070e18943fd907515be00cc63782e708320f6c15c83551986492451d8eef07ca2de43ba87af126e01ca0d6c29901a2097c3fd90750277076404886870d8e06b409d91d683b3006434181d88533161409683870c4a023c14c8bdd08310a66068825f1f8a023c049858501a2097c09683870c4a1fec83a85d305322c2c4068669108a26a42e2480d84be1a3c06880330ff64a4c6dc4299811e024c01081110982171c14c84188baf00642af86831899061e24d8dac81a3097c3fd880d0bae17d48da8187075a0e1c312856718de0b9c15c80d1190a24bc50a89d90eea3f1c43848f38a1a163a068d1b5070e31bc17382b90bea1b3436c894b149603444f34187870e18942b38cc31982061a406ca0b0bea16140968a3b070e1ef62b38de280271fec00945f59236097a2ebc5df1c09114e128825308a60be46ec45958dbe32ec14e91c90ec20be41294485805a00a42ca425f82e2138c1c387fb025e330c12f869917761ecc290884922ee159c8c68c2684bf05c40978cc309c60e1c2b3825f1c52309a209c86904c1097e0b8812f1986138c1c3856704be1b2c613425f8e56104c3fd8b2702e232548f984e3070e159c4df862f04be081c66c871484bf39a44fa8a330492097c02489dc882705c4209880d1415104e2fa81710826121472185850d32138c1c38567025e330c3de86d51c0d104e2fa81710b0a2044612812f0bae104c72a45f58bea05c44df862f13820c6447949c18ff61b2c71486990f663edc04e8aa30ed2207a479c17109c62bf41c345f582e2138c1c38567137e18bc0c3c18714290e7e36f877f19550e6650680db13bd05c62c28171025a23ca0b8c9bf006619b42b385e30bea214c2c2862f0ff6163c24691b11e222c9c4e0839f19220e620a8c0ad02e205422fad1b5070e00cc4df88530cda335c66188370f4220ec20d85670c5e271c2f985f50dfe207426981470ed20f6c65b49c79a022a348a249c381b612824e0c7fb163926fe4df8e43147126fe51c89bf142616143fd8b27025a0e1c6368567249d26fe4df8585025a0e1a4dfc9e51377036c03449ab8146014a4d3c16107a5265e4df8a5e80a726ec2e989ab025a269c53e8a511356297c4cb8053137f47d454649bb937626fc50289ab14be265c09680530ace269c53e8a5115960b1c8fa49bf9356297c4d389bb2482095c89b87fb177d26ee4f68a411356297c4d38a7d0ff631f45bf8a051bee286a4d5c9a7135625cc52089b792ce36d24d9c05d11d526be81d85ac93571fec70e8a40934f1cac68c89970ff61cac5a189ed14822c4c73b8a1b14be04b48fa8d2911e5268e33b883e932f20345204919865a2fc206ec7932179035606a80dd1231263e23a8620908f212c561884693170e4457a48fd897e348232dc65b172101d63f8807487272fdc421425584aa07ec3db876083670bac45f41ab835606cc0a1438791fa014e51b838714c6014c7e28a1080a70e4c66187ff00a629ac1f0898a8727263c1ed83931422262e4cb89fb131629941bdc21506320dec1a1498f872628444cb89fb131629944c7876918fd263e51b898f1346269c216829b1745268e51b838714c6263c5ee842f039e268c23049a7946e0e1c531899d13470bfc1c98a11132e27ec1bd898b14ca267e10a8bbc933b1f742af8561220e00624cdc06f06220a5489091588727262c4cb838714c628dc0b6c32b0ff60e4c1f78d172316413c0b6498f870e298c4c78a111f8a28da4c7ca67131629944c78a6b132e456c4fd438791e6295451b8387096a28421c3c03311e6) (ReplayFast.packedGroup 6 0x29ac52a804d0862009e0018a24802f0e1c53485ef004e214453681230f421eec3d987b914ce005c00c86d5039e2eac61789fa82470e1c53485ef004e21445368007024605541c38a690bde009c4288a6d024610d40a0824913f60c4c3ee8769070e29a42f7802710a229b412489fb013229943668a4708622894190841b000e0dc40808b2d17f62952091c38714d217bc01388510ab229b2013c5ef000e009c536812313f609240aa8685109a48fc3d0916314cd055620d84311bca28920a0c55f0ac200648598acd08660c2c9044123804e29b452383130bde1a7404c8a650d9a04e43d98123101e157c00b80ba82732994549894314ce037c20c8c430272314a091c5ef004e29b404c8a650d9a0e3c18987b305fa1f74407835b0ed22a9a05dc313071e1172013c0bb0f422a7c51283ef0bde20e420d802713f6050409181cf13c60e4422f4027871e009a091c0bb0f4220e421388370fe21a740918a4682832f740aa412380923cdc43140bb8fe217bc003838714d20cdc34e8943101a203c0a089e3043e0eb405d8553148e013c0d789fb009238cc26784b705661da44ce89a103821af435a81230202170a159c8191036142c0be8871056a0aca05dc5ef000e1a744078141043e0cac1d689e30fba1da440c881b0176299467c877f1c31055667d8a66817705f419b894315fe081c15a887107d6308446087e30fca1b4c36888970a2205540818b4d01750ace1598dd0901f0f6c859881b0ac232f2406c80d0626014418583110bde001c34e855f0ac200648598071039e3f4410f8157085e32c2406c30b2282291c18989fb05fe0e1c5348c4d13c6092420947f1870e29a42f784291076069c57887a1032a001c71a8375144a08f440687f1003210b414d8d0c901b2534533413997f604e23f8c38714d217bc214883b0126069c0038e35144a0fbc1ba8af10f4209244fd8313175226740ea8d8e8eaf066c0e445efa2be29aa1cec09913f5087e512838714d20e741908dbe80ef45ac2f740078de2087c03b800714aa28dc1bc838714d2160c3ab47ed81de2d4437647c384420d6407785a68b07075c2ed80c5195242cc5d4805080ef087c3788379070e29a44288a3714da0e141c189e313f6075c84e83131752108c8594007843e1bc41bc838714d20e141c18a3713c627ec0eb909d06262ea403b90b314ca15842118a6d13f60c4c10f8583144a1bc419b83791286009c3ee8a470ed2124c00340278f42009a2c1c38714d21d5c51b86f1043e367c1c3858314d1087e1c38a69043e160e1c189fa843f0e1c55986f106f229a4408821f14aa47d42c18a65045e0e1451b89e30576207440c83db0ed244248e087168b070e1c559821f14aa20448fa86f106f220741ed87c30b1e165c06690371cf1087e1c38ab30de20de45348385146e278c306927901ea299410f876901be1efc40e83db232e1e6c5c087f30fea0cbc63b90350b5613a42c147bf8c3243aa10fc0f51032206c30c83db232e262c3fa8207043e16aa3abc38513c51c0e366803511651bc63788a10867f1bdc19f881a8de30e1c1bf8a688d53080c536436d866e08cc51b8313134219e46ab801884b7041423a41ef82f221c20f4c6d90a3101361c38a6914da214418c88d1070e29a45368851063236fc8568fb90b0a250c354824b009a141c0f48eb504b5013651b86a912860e1c5348a6d06da27ec42883191b7e42b47dc8035170a2de43f181ef14c6106c026909d13c51aa64a1838714d229b442883191b7e42b47dc8caf053e21442c284750a0e0d2415781e9112a206475a850d191e04221b6c851063236fc8568fb900061614108824919f60a7c28388b103d20a2475a870304b50cc653284e314fd096618a88f7118a20641f641ef90a20db40f7883b16f21aa4431404d8632036c0ed859102420964026408586620212376c0ef0ead1a5e7d9809a8d07148442345f5a206263a2f5d09f211a334204ec7fd013917963768ad2857b18a415e409d8efe1ecc04e45df936e25ca2c4c4910de9147667f86a5103220742c485091011145e2f58a3e887344c421d4437887210dc00c87b90f02147456d85470a2e1d8a28ec7810fd61d8428bc3bf1049080e3fe8d891a6e006429091ac831f0fec1958ce5040647340c281f7031d10f66918a5c83d307a43148625127e0b2a0f4c94314aa18dc165404d8c7218dc2c98347068a1bc40f483e7009a0b4a0d7c55f0ac23bac8598ba9035e0754299917c830f278c1c5860714aa291c2b08b3b030e436430c8319148e29547568c8914ca081c3968d1c830f1da43c0879114ce061c5324413871a3a4a1cec9e3144a0e1421083211e8a005215dc2bb21dd0d563df852086a70c2c3e390ca85fb1fbc34b4299810222fa135c0f105762be20e2c39b1b01047608e81c5053220920e2c2990146451c3d0882f080a2cec1fa8f3b0a3619540f587dd0dd20c4c85b411d8146451c3d0882f0f4607144168b3b04d60c4c81087dd127a154c2b08a670dd20474336885521b507163d180a3228e20bc3c88b9103a2102408e8b690586340c67492771e760e240e2426b8146451c4178797105a10141fa8f3b03d642dc37481d70baa3d9a08ec0a3228e20bc37487a104d649dc189839b09f2047420d8b3b0a3a24f45aa8a6684d7028c8a3882f0dd2215412b826b0f2e)) (q (ReplayFast.packedGroup 6 0x33ec53682b30ffa2b6c177cd0b11910b663348cd714da0acc290418f814e2da40c742b3811e005c53687fd08660aca152c2a51c5a29b2159c2b305de2122152c35308661ff404982d9096e1cd42de8d37098212040108249054a16944fd4353896e26e4196ca6d0ffa1a0a17ecb6914a90b6611e84b709010ace20292171729099e00b8a63070e29a442a8a6d0ffa24ea0f8c39d14c904e62028d9680c72c2c14e8b5c80c30acc53581390dce018451282d914220cb403140618272261c030413980c2106c13386e7002e298c1c38a69128629b409c829d03e229ac578919316f21e843398dc70ec205bc3b4877f1036299493a88b28273099c030841b14da289417e8a6506a60e1c534801714c6250c41d86730ce23cd4100406184ce005c531838714d2250c09c8a6503e229ac0308a6d170a0db45088371144a239c6bd8f3511650dc614e897b146d0db61c38a69002e298c5c289431f16000c6c28a25116619cc8c9406180c248fa133c017070e2acc1598a6a8273018491f86e700420e1c53482fd144a0a746a1880307b6060c3c4812304ce01bc09c8dcb223e284217eca6d05fa0d4e0f88a6a85fb0e1c53486e7000628443bf8bb7249a27ea100c8e71165018600b8a63070e29a4030820110aa1ecc536420180c21e8433487b3106e29b20f8cb69146d01866ec8a2500c20acc1c3801714d62acc33487fd19ae29b2030c6e7004207c410080608567383c51b41418d9e299209cd01509561c5c11483591229005e00b8a368247499c876401782460e1c534801714221a744a181390ed21f1410f8a6b02821864159896f105229b46c78b9710a2299c5328e2910361bdc04a878b20c204c419c85870fd10ace091866905662f0c53642b3824604e410f8a6b0f420e1c5348851106d087e3e287c70f2e2e4459d865703aa118436282fb037a153c00c4141824604e43e3838714d205044288a6d0f761ee4344801912de017c57641419cae04e65238017142204e4532821f14d61b340a089fb042a0acc3288b0114a90ace00b8a11027229940a089fb042a087c53582fd105a0f6c1fa8c371449050609c821f14d60bf453280171422050441683db07ea2894159831b213a0d1406689a50c0d0ace09c821f14d629940a0882d07ea4364189812305f60acc14784470846478a0a0c01714221864328814114aa3abc4f142b3824604e410f8a6b05fa299400b8a11039e112c5ee882d0566299a17ec0170de10ace4a186190ca2319452a82a909363ffc61a885c851f21ec86c421f870e29a453281230f421a7410f8a6d10a220dc57881a910a21b345a9803510c5087e09187b3043d04e609c8bf314d509a6189841684b338d47a2810304f904e609c821f843e299a128c3191b7d087e36a81230f420e1c534801714221a740018a2522c61c8425d86a910a220dc41c81a905c2218a09cc6eb02461e841c38a69002e28444a1873512da1ecc36f8bdd14d629b40e78851106e19a40018a25085e1f343628619103a0f6c1f483e704b211846a184fd0f960c441b687128247005c5088123043e29ac134813904a20a3c533877f0dbe000c5128d4317461d7c4bc806507a60ccc54b8716851f0a3c0918269027209444fd821f14d6005c5088003144a33ec536884d2196467c35a89a0830f20e416e8186851f0e1c534821f14d6048c1348139172e0754230835314da21443e987691032186484c86c4827309a410f8a6b0246005c508869d070e29a45328a47000628941598a6701be1b3c8ad813917f627ec4288a55062629b42cd846105fa21348658ac7051e1ad435986af01fe467a159c0171422087c535812314ca000c5128269000e0acc5d1829b133a0bfc189899f13f50ace00b8a110246087c5358a47070e29a41348003144a0acc53688511f161a744a187691b1e206c40c81d508c20c4c4fd821509923aec09842b3909a49fc8654269843e29ac00b8a1104d2158484b802684d30f6c10f8a6b002e28441348769056629945cb83f3004d0ace10f8a6b000e048c00b8a110d3a250c15989fb213a278c52386cd1f262a4c5fd881f042e184c163c3191af10ace10f8a6b000e005c50882151f2509a61ed821f14d6048c1c38a690fba115c18590cb14da214440e861922821b1210fc21f17e6299210fc123043e0acc16382690d6a1f4c23042c78566048c00b8a11058e20b43b487811722299c0ea86cf08c20c4c5bb89fa85670e1c534801714220f6c1fa8b3b144a15843cb87dd062627ec1c48e40843f087c59d86550ac21e5c36284570fb9087e10f826917221f4c6b142698ac2398c86c87d50609087e163882d10522e42032c29b052a019400c84e51fb212ca0e0c387215a29a20c3c7470e921b6c280853112be1372091c38714d2005c508837f02450506328865718ca1954203872482470e1c534814114da048c53588510836005c508869d15e20c644cc8d7f0029048e0a08a6d0246106c0c387dd058e1e045c88a67105219a48d441878836061c2b08b3a830f2da400b8a1106320e1c5348ac913f60b0c0c34155885a1e3a0a0c123086210d42198689144a00640a0855f16e61f7c1638269104d050600b8a1105b229aa091c12305da005c508855f0faa1f4c00c8e63085e009c535412382460bb48a0412386221144226801714221b1c36286b92076) (ReplayFast.packedGroup 6 0x1c42d3818b100e1f4423043cd8b46365429185150ebd0f2e3fd84a5152e01c474287d1100d0f263fd80311bb23694259803107920f4c6ec80ef01860a540c88071099a030c3fd80311bb20a541e483d3032201c428f80ef1b4a41ec074859d01790f2606187fb006237640778da5052a056c05f84cd00e103ee14d829501f642bc83f80190a8e3ec44ae83cf1969030e0188dd90ff6030c1df87f3232a0cca1dfcda502ce0f62061c0311bb21fec06183bf0783369405f83d8877f0efc06180311bb203bc3f9832b06661d9c23e85a30bba414c77c8d86877f030c0188f730782363c6ec8ba30ec2405484890970fe61b9405f8c4081870efc06183c18a4614543b140c380620efc7b980c3212e363c5d143bf8062376407787fb0b5642a438240c380e2244c01880710d62376407787f30dca1b7c6bb80c30027004c33140c38e0a16aa018c3c101860f343fd83cb1b4a0efc0778167017e056c0da80311b1e1d8c1e484f51d9614542d543c9a2aa151c57543c18ff6030c1e583bf1b4a059c0778bb302b602fc1e683c102aa0a8c3da8d991b1e1c144cd876320e616aa061c0c3077f1fec2b98efe8187028c1df80c30896014a009c0ef0bb2004c22b8bef22690efe1e483bf088e2d821e4c1550ff6369437284ef07921ed43b343bf82aa03bc3fd83331d4244641eb82950ea61d741df8554899b173c93943bf8ff603b4916807116fa15042a583bf0b3a311a1dfc7fb0a4a167c62340c38ff60cac6d283bf07de0a8c14980c320f50efe2b987fb0656369477f929319d641ec06581b9099a00c42688295077e37fa268cbd30ec6404480a40319ca600c2266c75d17a6405428a85130b5512ce4b9845781de177488a40858dce0212225c0e3141510de6a68a38886b362c03844338146014c0688c3e884703444d54417805200ac1a54405998628b21ffc03315110fae80489b4870f0c3c167437198b60b4a1b6c77f0dbe1d843af8dfb21e50bf637390328183030443742d996f20c8409980090a990ace3ce87091ccd097e3f18e9483830a1c01e418f81ea465a007c00f1101050641583db21ed048e3708d3a814f20ac5d1829519ed01364248ae5158901063d98781104a10dc424909107fe1fac5728dc4804f0c7c28c4007800e28da00bc297106d001e0038a6b009a048c00b841b086229b44a6804114cd005e0038a6b004e013400b865f07ea33940538d971552268437d40638e461c9c36b84bc809b001c53582fd009a2994523849b002e298c1c38a690d9a28940318a1112862c0410b820f028221ac436871f0de6163a0a0c6cd1602085424d814100960e2c91b823f11d905063668b01041e085c5fd849b09a2133428484b910ba035431888ed0b25048e00b8a63070e063c534404d870e29a400b8a63031e027c0318017144a065c013800714d6013453380618e5a3a22026ce6f14d9009e0038b6914d5001e0318a11004e0e1c00b8ab314d2018c5088a631286027c5368d85170a001c5328f8b1afa22ca003c01714c6027c53681410ce60e1c559804d14aa291c5c28063142236140038a6912860d4c28381c115e2106c12f89fb0e5a018453381d911de0b2a030c0610dbe1dfc78384a909560ccc091815b1121097e28382490422097c39382cb098e012431981f18c061aaa0e0c06314220c641c38a69002e1e8441a87a323ca299c4fd86df0efe0c4c39681618ebe37ec3ed4141870e005c559809f148e29b45318b8500c628446c280071286141472c81c10632141c46882ca809b027c0038063009a2842031c09f03e20fbc1d682d914d60acc1c38a69000e05045338337002e298c4a18a6d1afa2e141a984750a0e13b41b8806124f2278c03187a10f6a2f746a38155154230240b08b6708ce27ec29f803904924612031c14114ce01840f880630fd60db448983eb1b1e1dfc07b823487d70fbc3f5875f0ec214f4277806501122a848a885be86e329ac1c38a69002e298c52a91f5189e0cb440e4353884e1662196c2b91182239447f83eb00b205e40bb832d0ef107c6159801714c6289404f8a6d1afa2e140f8406385660504533801714c6027c5368d7d170a07c4512832b07de018c3da8bdd02aa20f46a187591939018e04f8a6d05b229ac159838714d2005c5318d7d170a07c4512814114ce0db41a9857300c629543b48c4e86a7027c53682d914d60acc00b8a631afa2e140f88a2506da0fbc0a08a6706e21b7c37286e7073a101414a8235011229548fa8353103908d61f7832b06c20d741c78234880b2f4c3b1815b1b1d0e7637386e50eba151c2a2898d17a50dc69498a2486db0fbc0a08a6702aa350c4bd8aa105360194706816102ae1b946e241f185b229ac159838714d2005c53189431e6a493410081f086a70e1c534801714c6313c15c832b12864a4c5d986cb14ca473c5a988b308ea05e40bb88e5065b165c24d814885b3050409c8a66856705045338017070e2acc09c8a6a83fb1dcc0fe402f8c6600ba152c7731e59050604f8a6d066e050453582a501322faa152c01714c60e1c5598d7d03b21cd44a18a650832310c6298635056a0abc438826788de2a7a04fc7fd013e1ff44234141802e298c1c38a690282063e42a82670659050600b8735031e289419082a50aca1fa49308140854b005c39a818f144a0a9429689fb05b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a2a1e2c01322650f0e00991e88783004c64d43bf802647c21d5c01310850ea6009913c874f004c7f643a580263fba1cec01307550e5e0098a0286f7004c53943558026254a19ac01315010ca600983a685db004c1d242a380260ea2144c013150d08ee0098a4e83ef004c2f041ad802629720c8c0131431063e00989ea8317004c53d418180261cca05bc5f30bf2068c05b41719436187c50940e389be17e206bc0ef01121bb48d185a8813b092c6a38b8d0a6e1ec203dc4e3000e2a8c45a8a2701ae284a026cf6f0b550106009804100f6038a020c7b300821e047088825013a101c0268b3a813b384404e878100821ecc2718191081e0b1415f843920ca1b945f69080813b1e0402087b3176a20942068fa3009b013428a902a80f7004c294809d09c61cd40b8809f14762904421925700f6004c366893709c6001c417910f0632207440c83e907ce1dd415782d30fd224243ca824b1a8e2e3429b8d7f0f6101ee0b8809f0a52027451d807b0f66004c2718a411086495c0c08818806700cc87541818026138c00383ad1482210c92b87fd14160cac49b87690eea1ddc17e8b0b11aa0f6c438817902ee33fc334866b0cde01a4355884f146a154c6788da51aa202a483d839d14660d842a88207096e252413e8b8c82e314a404f8a3880f7027c04e852914761b3450f84e3000e20bc19087e90026210c51d8a1f1472495c52089370e6a15b42b7832111aa0f941f18d4d0eea0abc165888f121214441258d47171a14dc3d8885900f635fc1bb8385021105b600990a7147d027636f809c826f187c51c412d8216172a072c01301c7027c51f40c99c521d1c5008a7916ee285a061c013147d02f619989a680cb1d84032875e8147039406540538b1e164406c88848067439428f818f1ae243a480a906c8027030c00984b5084602f40098337127e295c0518053025a31b4064803321fa23d428e40c9813e030a05ec0c31f8a004e009812d0ff6030c70e8db516c239dc3858967026d004e21180bd1356283c0098003198502f606187fb1c3a004c064869d01c600cc00385cf0186330c3fd80bd12e63db44b4851f1bb612bc2d980a300a62e2c4298d5c81c7173c0618751017a25cc61289668193108c3ff816d14ae032407183fe8193032481180c28193004c66184210b9e032450989e5017a0df46638f6c82db174c0b684230026330c4d58a0f07c2030c3fd8b6f18fa29641bd89f882db174c06187fb16c2387473b8137017a193c4b0896682d720cc09740c38146014c061844a81a3138c00340c381862d841cb80d0825f17ec30e85f681a3028c02980d1146a05ac071812e82d7004c66187fb0d1e26ac0688a35082a17644fa880b06f249244de412fa07e004c6618033025e32540cb412f93ba004c19a8cc281c7038c09741378b9e15cc2d390031dca25ca097c5cf184a306c0b5873113e9038e071812f0d1e1fec5dd87b318720db442485730b9e148417982ed0e0a0ca46b98d8e825f1a64071c9ab025e173c612816b01c6277464a8a0a825f173c124801319860e04097816d009204dc51e8d690006285a0b6c5cf0026330c5198d690006283209bc1370492304c3d2891c826f004c6618321083a2b22097c321020a0dca094c1f71e05011609b8044822300e416940138146014c097803301a204a4009826d025e00cc0098129240e04440b5ce430bbd04a686f84328223393c08881290846045a094ce4f0026246c051812f00a600cc0b8826c8223393c061c0a30222014a05fc10b2209004e05f891b135603440098c3f018503ee0aa8f38818726ac0688013146a02fc4d580d1002629644fc816d141e06b452289e100922d2205fc013025a001c39a83ad0ff6028c02980d1127e295c05f811713f23eac07d8a5901861b345079281063236c401990fd11ea0dec1f483e7128a1fa44a8856f055e22bc28881f30a0a0a2207dc72b0146014c0688013017e045c3bf85950ff618ec07d823b010503ee051805301a2004c05f81170efe1b7c38887130ff62c2c2ca8bb3025208ca061c0a300a6034400980bf022e04b419583ef1a2e0a8c82f8bd307a209e47c68181003e43fc07340bf8146014c0688013146900c651a861b1471004e06180310ff615cc77f80fb002602fc0ad81c2817f15cc2e78d7300d601b43fd86e5095211f423d8c59244e171c2e0816b01e6430c6ee810d0a9e1a6a009c0fb0ff615cc77f80c30062004c03884cd017e062c0e1c333192e44620c5c7fb0ae603ec0098071099a030c3d08da50dca1294274832b200623f49139053207600640868b7d0cd20d540198b23106d02fe05f8da50dca13a4806401381f61fec2b98eff0b9e00c414a80130b4634541e081298fe60ccc23e91fa80271fec01885730b9e03ec0c583fd052a01bc0098f990fe60ccc8fd8ab50d2a120c33185c70afa04a440540138ff600c42b985cf01f6062c1f883fd07ee0a540378eff078a36945d983bf0025062e14a83d107aa1fcc19991fb156a120c0e140fb8ae6173c06180310e9e42c41ea8d8f00d63dcc07f40c380621fec6ec80ef01860a5414d80fb000e0f243f983330786173c1e58769079a01c46b984a908f617046ee8c5922822c8c07988dd031633dc8a0843700a50f36291820887971d7c54b84e91ae601c20c5ce0f0ff60f342528a970796) (ReplayFast.packedGroup 6 0x63a292c4210af61604038854506220e5c564897706f24ae40c742818b061594140844b0b7a15ec2c08071076e0c442e585c117a2175435b8ddb18ae3d72140c5830aca07e4140806d03aa160436184570baa0edc8e24281880a10841408ca70322171404c85d5072e063c27dc381241d120e2b2840508420f6c75c8583080a0a242de857b216618ea203c37d031d0ede2418f08850310140a38ba4829b030c1488769104a101c345414b876e0ed40a6814b0e720a04157883f0cea11d21d1c1470b790b6e061864705221da416d83a30c9a01b403785610c9e242c35f85251da611a42a384fa8c9b0e8c3b4864705b60a44326865702461c5c38c86e31d3e1bba32bc2c9223626ba326c64d031e01d428b82c30e2e06442198319040e2b3c033464d822615cc2d48d73019a10fc7af8191220a0c641be8f848747173414842db8522173432384ab05221da416d864d07fe195c5b98aed0746006438787bb0fb1195e188830b207601c434483cf83aa1b0a1d1cb7315da0f3c00c83a308c2213435a919e8c9b0cd4417864d0c3a1956161872d06262d9402787c105f209ca326c82f09561c3c384863d06262d942a287c105f6358a16dc2910c8e12ac16d828921660644325d0970c93000c202464785221da475483e085230a4407283fe8c8b1cb418989650e21028e87284a9065e15cc2e890e5204e147c2e991cd030a08a405145f986ba0d84117839c8bdf11fc67a42918522030a2f6c72d0c210bd639687e10f821f6417d82f507aa0f440af87f317ea1512148c7690c8e17e43b485ed03160a442f7863d0c860cd40d6882f0c8a191c67c819106f60a243b8877306aa3ee4165894d170a35f421385068c8f030c3b485ed03160a442f7863d0c8620bc0d6837b0c8a191c144862f01320f0a323c7690be119162f883c48c8710f419a4641a11e20942cd90908c7f253419a463d872e181667d83348bdf17b40c58335018617bc30284050512187404c863b8006064230eccfb072d18162f783a9018617b40c583350026181430e8c13072d18763b4872d0c020ccc30881670c2b11a441b894d0cd2106c2de83d30b6e425a308c6e31a3518161d48e7d06f5180637084a90e21171e2b98e5e85671cb41178bb705661c6220ac5a50c090a4614880c2881712ac8ae870f04621802148c1f9063206442f6818b052233e41cb8335003a1842148c7690bda062c0fc8319032210542e3840b0c2a16dc2d9807104622b84148915d0c2f048c04445c78bda062c0fc8319032233e41cb83350b8e0344308ccfb07fd171e0fc831903221da48248614882b0c640c881f90ed2171c82485ed03160fbc30884150c2b0dec04f83ff078a004c92e441586f60c640c8876920920cd42f683250646062c06883ff078a324433486730ce225342de84270829184618c819107de461c0d6837b051218bc3f38ad48c1f19b428e45c783f20c640c883ef0ed2171c58482888b8f17b418c8191064a0c8c0c5837b066a20442e380d107fe0f1464886730ce2253420d84271962105620a8f8d08ce24640b3460789a6115a2f6c7690dd60f842f685f9080918162cd807082532f4c0b1812880af023c09480568bf3354c06145ed8dd603941f087690bda0dec1ff866d0bf117ee2cc8575003117e606185f1904a208c2cd8b3a8bdb0cd407288e107fd0eee6a3886682d71b3c141820f049607ca097c12f0be217b40b5412f87761cfc141812e836f115c0db80068bef1e54169416b8e9a17cc141856d02d517be5b480c28a9b15344f645e3813e282a1c3c6d50f4a2c82153c72d061e2bec3ec82a7045a0e1a153c2f5054d1786372848a8bbf35b484e843287971b941e542778e6a09da000c31d000102de3f380b68bbb159c92145d9878a454a017c857005d0e9e1d3919c80cb0bf403245af80d616ba2e9c5e30cc5173e2f18664803f178c00f45c78bc6197227ac5e309e913ee2f184fa800f185400345bd8c22001a0b3c167000d05760ae80068b6f191400345b38c92001a2d2c64d000d167e302800682b30564003415f82be001a0b2c165000d1676323800689cf139c003459b8c96001a2ccc691000d165634080068b0f19f400345838cf6001a2c0c643000d15f632080068af718fc00345778c7a001a278c4f1000d15d6346800689e713cc00344eb89d6001a2acc581000d14d62bd800688d315d400344178a3611a2137c41704dd0f2e2bb83ca829f00340a742778dd609da0efc85103bd0006000853484a30dfc128407790ae01da1d1cbf3074515567838e028aa7204442f455192a221ca1dfc3bf2339153e2f189968a9b3bd4144454b878a469a051cb0b014515163968e9c8a830e345ea40d58052035202bc83d00ad14f628d90e2804b00ac0124531805a2212294c02b10f9148e03789888a2f0e442c1450b8dca23f213cc32b04f114063f98c7689df0e3c8b944e5856e260a102c6e30409138e732818a89bf34fc11d44d1a402062a266c995035912d67948404896746841ff44af975e0d5223ecde7072d115e30780068897185c00340a38216028a009c013228d111e0098516887b004c21e439380260e4a0d8c013036110e60098a8e8867004c49a442380263d0a0fcc01303f110560098904881f004c780440d802616da1fec0131d610f8600989c4879f004c64543c98026)) (q (ReplayFast.packedGroup 6 0xc4c02f84071022052c1d481d7213a17540aa842d0a8626720a5c4b3013610e40a381b10322017c219833f03161cb42cf814b06f5167e19f818b1856324433488190c3218bc1fa81ac867f1b5419f44f98fe61b940b383d6899b0a548fd81550b3e17f222dc6310c5a0fb418a88c48747351c1bf86d70a310dfe6a387230e42093444343659a8e221c393430d89e216bc4d6867a82e70ccc44840e98c021844074817282e34afc416830d18c9026e219837f0bc628740b883db06f2101c21c83132572284c42a809b036234141b29162813710cc1bf85e3143a05c41ed8379080e10e418992b91426215402f81130e6a026c268872d0dbe0e8c50d8487170a35f41a982df099a1804783861101d212ac2a285b311b90b7e227890708ea18bc83182b9065a1de479a86032095026e39a843306fe178c50e817107b60de4203843906264ae45098855125e017c04d84cd0746286c04a862f20c62d4c5c28d7d0eee11d415783e50659026e219837f0bc628740b883db06f2101c21c83132572284c42a892f00be044c5b48a1b090e02545a98b851afa11d416f809b0f42411c1b2c36510710b7e42a881915fe18d415a860a813711a4509892f0226205c3bb809b055e19a40b783e50ba228246e382bf0fd61b9449642bf8ebe244c275807082e3116c268817105be0dfc49785e3143a10e43d68b691436137c15f8a1289bf214440d881d1afa1ddc31a88b2857f0b7c20385d10ae605c4219837f0bc6287479d84390626116c3d0805f06f2075c3ee92b9018a157c5608071057e1d8c79185c70aee13d43728abc88b710cc396805f086605c43d0902108710fd623486010c2219320b8c2df06fe178c50e843902e221445b48a1a82e305c421c837f0bc6287441c841b0bbd05c616f837f0bc6287402f84391426215454f8a0902e2286c1fa882b24ba16720b8c37f0bc628745098855153e282416f892f00be101c08988111036207457888371afa143c30c81710c6a109c2b986690ce211d430586210eee16f40d884d102ca2f7436f8064888f33742f842df899a10cc1bf85e3143a017c203843906f20c4c16f92b9142621541d1834d14350e8e18992b91426178c50e8d930be239c450442df86fe178c50e843905be284c42a844714362cec1fa8a09084220ec334866d0a6a166c1d18d12888f13341bf82df1426178c50e885506990df641b8b390d490b7e266837f125e178c50e84070872177c0eb841b051e286c428881b05ce207430c850f0c720b6c0aa8cd1141220ec68983b50d422bc45bc81a305be01ca02fc407086610e41bc87690626174c02f837f0bc6287450d885106fa284c81792b886fb017c219837f0bc6287421c84070ba6286c428892f06fa134426f87690226095c24388191036254483186190c6a133423481c5091a12442238d8f0362314c15a852905a6002443c911c888f03cc2d541c58dea1bf436982b50a51017e1be84d100be1da4830405f86f210cc203837d08720c4c24683fd038a075c95c85db08b6031402f8fdb00e107161be8433080e10e41fe848d0ba607140208fa50ba203442b98446838b12cc0e2840706fa0ff402f848d0b8d07161bc84390866101c18984f908ba071420d8d8f129a06c22e9c3130cbd13e6189809f0cbe0f12223c3cd0ba6168a203cd6d080e06421bec77f088e0df41bf85e31a09111e1be837f088e0df41bf85e3143a0de421c8d6d083610845048b9703a20fcc22f44478bc628743c88af114350df63c88289087210cc223819106fa2e5c0c781d109f20554324445b861a0b3495f44478ed210cc21c837906261cb43c88b970f261dfc223845b0d0206441bd837d1866063a340c43308720c4c1bc8d6d06fe30cc509445b896606c40b7843308720c4c34e83a908b60dfc1c28a1b125e3cec0ec881b0bfe3b0c6be82ad0c15116e34e83a906f206441be818f03a2253420d842108b6425c202444786f2178c1bf8447031119f6038815f0b7919ee29285590ceb13c42c384568ccb242c07985e88cc70fc41f9890a890f19b430f8696881313ac22b428f967610241fa8b91090e15848c490d716060a3a0d5c10d03962e840d58599037d197e3cb8b911676071232ec15f000d0e2619b838908f90a2e0aa83d2840b022448082050516242a32bc51911d1195630c8fbf0af919360b385bc864f3ff420241dd864e0772323c06f00d6173a31ec4c1173a048c2d4823120a514962bd858100e1144e18582f90fb9120e185929a876f15ec2c090d3076d0f86024838104c10ede6ab87e102aa0c1216dc55f0b0e1b12148c2a308bd052e0c8843306fa1cb4189818f1aae055484e4147828e052c1448ffd0521053621384748297052c1ff814d0c790a0e3968313039e2e4c33c414d81be1cb40a5814705221da4061831317261f0484b89a10caa0754747414b8406051e16d81ad066a07e40a38d2301a1051e19a814d05121dc43b981f9080a0d541ff8421028e052c40a83e5153e335c5bc86210f5619dc23a4147828e0cd40fc8b10850342cc2b08c4c828f0a4416d81ad0b06159420283ff0842053414483e1018607e419a83550ed2120c14087eb0a4a115c2de81470a260edc0b786210e3e0a0c1de43b7880a329c1db45138ac2144c6268711031e1cb427d8396876f10841db85450b860e5c2ea854792ee) (ReplayFast.packedGroup 6 0x13e400882ab0792287c03081968b3718b406144f98c821e042cd86410f0201b484882930ab2188c2d28b7b053613e48b345a5a1220f5414a85a51055188e3c0806d2122188c225829509e646da29cc53912fd166e2cd84eb0ca226b42ac46238c4616f42d2c5a500e11a2e1ed81628c5b290c15583c9000218b421c85ef0d1649246688a35147228ec5058a1f0d9a0dbc7038d7b170a1fe2345c00105560f2431684390bde190451a8a391476282c18c868b084e10a434cc6cd170a3ffc3f4873b0a0d1a5e33486730b7a3c6c30c85908d171e0441c883b0f4219a420682fd009a16942cd8071057e424414a84f88c5b190415583c9000218b451a9249126e28e451d8a1f0d9a0c84147883b0fd219c433985690ad61fe41388385012d19ae3f38925007118b63c0806d07f641245e985a50b36499a00dc62d003519362b3864c8cb72d5451c46419486190415583c9147219663368f108c97479450046419486192c3c882ab079246bc32092488c97192c521464d8b2205447b0464b8c960aac1e48f108c970aac1e480010c9619c43398e29126e28d451e87a322c646bc1b3c7f906cd167661a859c8c970aac51c46238b361022015c02d005200ac812892e8bdf12bc4974107820e11d22f5c0011469177e24b848f03ba0aba19ec31f0a620cf437c45ab842a159c3678be3063a0c7c3c586f90b2a14c22cec78b055d16562b3862722d10dae3b48b910dee1bd40b78742859303644d942ab8b2a0b341b5915f0f023ff436f8b1510460aac62582c918c90dae166915f000228d451d87bd14150aae70882ab06d516561668ffd000228d451e8a1f0a77159c05042cd8afa14d42c182cc85930b2447d8765237213d2290c62301a90e4e52d86cf14b10bc60b285950b790bbe36880d4858b1fa419e8b008283159c91b412f8ace389a060c7e506320c8c610817a814f14d422b408b8352218a026c5590c99000605380010b560302000c0a70b56427c0008393211a312c6c485630ffa15cc026882319ee24e416482c503021f743dd85210032212c32f808b0ba225ac19490e0809b196c66a804d025e1d02053c001079217ac4d24001818616ac053800101831e443fe85731eca2c6c6c48cf70cb20b24162856302461f7426087bb0a420bba053c5ab1486029c51c80c10cda36e2060c0a7143e16ac521909f141610e4558831b000216743c8872d10560f6c1a182071f824372053ca330b5600043c88a391486427c0a0925d16aa39f43d0841b147a376405386df212212ac06041418b56000451c87911486427c50589370872167423482f1105628f48d79091170a2ffc64889b905c206a425584ed097205020b5c4ed01023a9c1d140cf819e040c08f41418282009e18e8026825f301c2f7400194760004020909f0b5610e400085e3211a33448418a1f0d9a1fa40688945147224dc51e816b1d862fdc1ed853b0cd61e9426c876d025d14ee2b7853b10b511c600584710f9d0bc62ce87811056194484840018ae6290c17880010b5625d46dc42f1a13e00042ce868b00cf19a46dc400194860bc43258697106e14142d5909f08721a6451c81130b0a28f45058a3b14661ea436784af0f16396c00085df11ba019c30c848d1f661bd427687950e6d177e0798b910bbd1a6634b909f0b56192c51c8439023620dc41d8505147a282c51d8a330f52396c3c589dd235610a403946978b5625d4325ca43213e167434585990bf61a5c2ce829b0c961e0427590928d2f427c2ce868b0cd23c42345c68b0b7a115c2e88ef91e461d0234ac6e509d21d7a328c4eb000e01b6036816517b917ae328882719aa3aa22d5d28d0ca23d944118f3f19aa17ac2d58565189116ae51d876920b616aa348c5730ffa1734342865e8d1f3c8c60387648d1b160c345c4691e4a115a344c1e70a511a0e0038ded0b791a063f68070809b15cc026467b9b4a41ec1b0465f998a3064671464b97ba42022f0c1d70bb603122efc823211620922e3c1ad089208ea166c823104e0b3422b85bd15ca30ea2cfc4f108ad157671e8a748a8729646b086f689a307542289190896715ec29290b306221e140a2846488670cbc8518088880f1fcc37386e5219105c6275876482970d6c3f987f50e2e46f40db409b80ca2a82036c15f081a371c0b3405f8872027c21984390626026c0c8805f080e0de40a58055051201b45e481710fba1584325427184fa13b46f08893021105c62ea909d17920c4c5ee87b515d21a1c217813f0b863134886911b12d61f24138406d81360de421c8433080e017c0a58055051212cc0c8835506f60f140b8806d0e5a13445c289511b0a0a3c6be85071f160b2a206c4f30dca1d7a19fcb8f1a8e12dc25c8511015213cc54b85e0851f109c76341cb85120d546c1866d12a22e144328d7d0a0a01ca0d8c777042e1bda036c31300da1f6a074c72d01d105c602a83c506f60a243d08bdd0f6a000c0e5810d080a05540b881bf02ca19b42064171878a19a4206406d80aa0a2418981911bf63d44036806f0aba1924189815502e240045ee41718ec637140fd86df1d0e09c20a5c09b0322052c20280030136017c203843308720a240d881d702e20a3c84e41b18136101404d837b08720a240d884b300be17c433688e08297026c21c843306260de40a58d930511052e25984330872))) (q (q (ReplayFast.packedGroup 6 0x474030809f140d04760158001013e29fa030c02b00c20c6408e8a5b0ace312208ec5ab060a2982030c5e3143900ae008802b13fe28044f8928313f100ae02f80310056285453c880514b201847fe8a28820f055400c81cf08bd01864a58a4b15fa1b7436d84210882165474584971712025c71a82d3055e09140838518805700c47fe805f19a200ac52d8a17145608542b38fff1c0e04bc74582ef068d00ae6688031000200ac0eb805f002201842d58a23042a17541a38e3500a23382015c031023a3ff4015411d94b615fc50b402b80621a7403085ab00562782030ca0f0ed62822015c01100c23804015811d141e28342b38c350936012429582c90b25047670086cf042a16ac08e86f9148a08fc24c821e823b380436788110b56085437c8a450dee43146e8849909220b541808023004e22f2018c11d006104e620f841d10b221a4131853e80ab083412e403180620004930819a806300c40008055073200c6182800103364984000819b006204e420a814114fe2984542876b146105061a781ff10aa19b45aa8cd70282353c49983c683ff295c538876b144d00c600081390061066e08e819b000201540cd81910632190c20a419b80022da40cd879104ca00441b581ff060a0dac183819a86d7066c1b5879104ca334420a8a571a4629c2220c567223a39ac2c9858f1d1614820cdc00116d2066a1a7c5eb14fd066e0cd8414859b215433887a9106d0aae714834e8337066c18282cd03360c14000801110aa065c22087811aa60aaa220c4410036296a220c05f0bde004440883c7141e29644fc839306324a0427b8b76878f215433688370f52141430d85671c7a3d842f98fb3223a02b426d891e83370c14000801114de27f45098a570b5629c43c08d53033507fe2f181ff14390c1e1b5879104ca1054008830686d700040088b151c2211dc59d4307860e2a1470b8d2314c10c1e85b81eb19b90b8e36a8b110ade15b4793872122020e1c29f888705c6268a132cd530001087e1758049117e3cf20ffca0910aa065a0cdc19b14fe29dc5038a311c2e298430d85671f12311466985951d6a3a2c298419b8e6a07fc513819b032d07fe85b801b1445066e18d838910aa29bc4fe8a57042a09947c487e9068e3a2c74c8f830da214c460a80d4828329c4515885519ad04765b48000802300041898305023a00443c8872d1fea05043c88f510a363d920a0c0010e5a0f1c3c8821f16c904762968000802300045b48011060a066c714811d14ee29fc5298a6118ce2a1450e895b06321e2c5808c35041e2174318859d0e3e1fa208ec0010282174c0cd8011023a0c1c0ff844714ad07fe00880010282174c183819b000204742f88cdd03fd0c1e1cc819b828200441828307033629dc166ca7f14a63034530419b80220504183800100aa1cd418282cd03350c1e00085d30be10b3600d81ff83fe29ba00dc855003507fe3de8a1283b729bc8a28855153d0506182800102820ffc50e8a7f14c2319c4f79237191e0e2c06d86cd0ad61864183414180220c1400082cd02820e640ed8a57022e296c6a788551299076e71480111772076c5098a0d1e7621544988d7d06fd076e02f8bb900220dac5378a7913ce20148a2885503b607fc7a28ec3153e116a1b5ce29000217c4498836a82830b340088305000205041ccce29031608ec0d6814717f50b3600087810be2000402a8011060a05060cd856702821fa440291d114263034506414197ce1b342cd4011800205045b48010828300040eb85d30736175468f8f6721b1004600083050c46004471482cd143a29fc5308c6713de050491b838b01b615f42b5830786d611044164305813e0002166c30707fd004600086231c520b345dc83990ace0c143f48769002220121ccc05f105e045c52d8d4f13c2288c6688e6b06de2e2412c43058002159c3f4880519a2162c30c86550b1e126c1cc421f80020c4c10f87c11fea0bec2b08b3b060a43620a0ca1d14c2319c0a089ee8c4736a400045eb94de28a42d7c8551ce1105600085f10f322e4420a8bda8b4b05542304307800206440688bf3060e1a440c58335250606b22cdca6f14b238fc4f3454987163d5222dc2b501b63e7c408845b180a3ad46f585970fc615a423a84ed089e230447f851911c60fb40f28fe900b21df43a544cd8dbe133427885ae89f313b43ca886284e30c8436689590fd224c42b4827088fb14d42fd816488d7159c30d8b7487f718642de43c989e6112a0b2c59f0b7a059400c43b19452288c5fd8a208557289c5148a23181a28820f4c53508ae16f449091ec8337295c08b8d4f16a901867ef847c80231f9418c86f51c12283a000c01100c2178c0688001008228d451e83191a450546337819b0d4d04a64a281e90fd1028606a825f068d018600880410022018406885eb0ace28f41d880a1143d038e2b3858f092a1644587812f0fd20c84335889b11be054407140618022428430c80d1000228d42b38d2e806342841fd832b16962e448e681850251006e30d866d0ace3ecc00d858f0be614147b8846b0d810046521806100220aac1e48001126e28d451c80311416159c3368eb50632335c7d987e90c9a1b6436b854880c3030c521801105560f240008061146a28e40188a1f0ace0fec1958b7480c300441558e970cb5004600086410b36) (ReplayFast.packedGroup 6 0x1434856800112ae113c2768907004e01b205bc0010e6a1b344ab820f215a0d2427680c9113a1e5402c849918421fa470380b70a061bd2064c001042e083c3668957089e13b448387950ef61fa42c4802680db420c3bd402380022a2c01a8957233620dc41c81a909da218c18c8d470609004601180c900222144503821518fe2054651401181920044011803b00da290c503821518fe1da458f84c9000628c47c58bb9067a360c16588bb1e7a294c2628daa867b11a42bb82f1048f0604094406d804603240088bb90076091c7c58003143e01b4193d0ad0e05091e7c58bb90d3a16143668035012a091c0c081290ed2363c40c8aff103605bc309820f06720c1416942478b9a3e2c0ca81cf0d0e22cc3618d830aed04a65ee87d70fb2157c09440c9802200ec0648a090ae6091c505431d8aee1a32123c03b0b9a2f9c0c0860923be12dc3d08693212e094466587eb122640ec1e789b081933b4450e401180461a7401d85850192091c4288010860f3674905831904922b2461781a50686097463187a510d1091e06f8e2916ee24ac43f8a008193037c50e8a1713e23cec4289047106e0324123824320c225c440d8aef10720ebc27f40238002286c4c2830700020c74502895718fe2c7c2868022863b000439a8a050002255c63f8b1f1d1630dc28683df10e90c1e0008985143600041838a83140a255c63f876d00450c1e0008a83140a255c18d86cd1c0e31fc58f8e01186e0d1c236876d07be02c41698e750a31008e18c8022860b1e543f443018e1a1f5a177c003143d0b5e2d9847c824f049c361418789e61d9a00bc00114fa206c1f388190c6a18cc4a582cd002e0a5c0c380fc85ab01248b542c99a9a187c3b4837c817b02f400c42c59b860062128d27f228109060ea811c83ff19b467f40a1809202820f1c29b08f9066e0be86f718420ad4309412986160062050c2cb05a6228444590b50155012e2b381288077017c01d81ad031608ec1808001009600ec1bd81ad04760a24317819103161124565856905de0004144837b0c5e0f1440e83e71f72062c68382d48077000401d8a0f14be000c51182c9000200ec5078a5f14b2012c52b8857148a07fc0208a61146a000452f8857141e3e2c6c2893f12a20b2c45d82d30006288c08b89f925023cf416b89490092182c0138fb30686205c63f403b80be0004025803b129629f4271912d14de28545258fb90832207440c873500820f9c47b8a7f092e412c7d98deb0b2e036c12886028077012c01d80010bc6286c4978a13143a28341e2862f189e126c5658fb30eee1dd440e87e70b2e37ac0bc82cb1b7e141a01dc03b01a201040f1403b80020f140508f8b03362dac01d8fff0481066e3f287e70335028600083c512ae2a2c53a86cd1ffe099418c86990fd2420c339819d1f661c7c77d8631055d00ee3f186d30da200ec05040c787a217f43f780c71a89012e025818b035a064411d83fd00be0b12180c041028e1122162c0010d9a0a241aa82c50ad615a41808b01041e1464182821705aa18dc16943058c72165a180c00105120b142b4844905df1ddc3ba8fff01a90b1636682c485ab15ac298859684cb1ebc895419b9ffe1fa47c58fb90679012e0258a0f14b235841328a610082000452f80df14b22ddc4fc800303350b2621c811707110996000869d127e283c52f88510006288c43f8a5b006a3e2c11f806d82de360c1f48d8f0b0614d440e806d07f5098e02e82af11d614442ad84910972132a11fd0ad116505061f48d751039012e02580410282178a0f1c567063231220a0ce2923a20342025c0010d3a08fc025894b14fa29fc4288003145205044f384a10baa160c1a990ad147600540eb8c4d04ca106c36185610556160429290971b1e0a541888ce7059d05060008a7d10a2292c0018a291f72252c34e80db0bba160c29a826f0282301413186191c5216f40f0c15f1b1e01b20a0c00101b60e2c53e885112961f9c9328c8907ce0abc38f81e103c62ffc53c88f7103218640a0426f8c6e125c647426387163ee47d78c05246e1fa4247831d063e009c28882d307ce09bc40d404b847e012c366826310a2294c63382c5239e2fec58085690eee204c10780d50b2d098e11f804b0d9a2ee4120805f1ffd012e000869d12ae294492086cd160208541078217058a1f9c476871f00b221ac472885d0a5605f45f0804a84833e2c7dc91cf055e1c7c19e87e8847f000450d892f142a28745f38851141a126c11f90610ed2098c08985d50942160c1208a0b04cb075c16186c307b63c12120c00100be044c50d885113e218248ef8241096e1e8450485c305fa10340854263800228345f38a1b2156285424d90610ed22c0415b892f13b2017c131825701821f9c7a288b30c72036475640c195961fa47e480c084c727645068be713e2477c0c08e311c65091637c9061056e1a2211fc001142a286c4288b53012a2f9c49780df1e76106457f881b107220dc3908639056a1cf210fc5ef094107fe0008a5f01be29641c98b7713f23af40cdcc3f1445050622b84f3009904761f985a480630004520401180022a2c53f8a0722b62a12000c03100022fcc018915f0021018667d8a60802300045b48001006236a4008402b828a1182008c011081e10540d681910ace00c470383268023105400880010056)) (q (ReplayFast.packedGroup 6 0xaf600083a4851300044ab428580022a0a132c0010511098e0008a1a849b00044f6423f8002297a10ac00114e9083e0008a8a8397000452841738002199a09dc0010f3d047e0008a7c822b000450240fd800228ba059c0010ae60f141ff837b051202cc0a38335002630ac3668b050c323244334845709a61d12059c191002e010c000837b07fe0f140e540438ae6010c0f081550aea04ea00bc0010322192414440118022005c51d40ad800229f453784e31a99005e04f8011002e28ea02cc4690aee115a00bc00100b2004453e8a7f002e33b47148a7901be01f642888371032179c3a240178002016400b801114fa29fc4288a15129600ec0018d8314523dc4525807d0cee20141a989450a0e13b445480e10ade1fa479780fd0c520af440c80ad01660d1c38e906f09c9038613e83a3106a0dba03ec0011496085c53e8851106e20ec3d0841b06d60bfc1858313062245044ff903b07ba092420989e680b3005c064803a802f004400b8a3a808708e40f090970bfa0f4c14a833300e213cc2d98006804719b41644017802229bc000801114fa29fc4288a151296361400b8d4d10ca39f447b850918a1005e000801114fe29f44288b85142a000c514803b0ae6252c00b823903c2425c149880500460d4c4cc86cb0dae1b64283853f015208fc02c4017800229f453f885119da29e406f88370ce6005a011c001002229f44288a1500761614402802307ce206c15b8e7e8047000453e87e910a22e141a9899906923b3428388a91112361407e86330dfe1424011821b173202c4070857108e61a9482581150e41008e02186a48023008c03e80110002027c1d5407d8002008c02085e301a2004401d8585177201f4520809f004501f606f8d4d10fe29c2011c02300222ee45218a0b00020f14520807d1b0a28e203ec6cd093a0c9a011c00100220f1401d8023023e085453b8bb9063201f40b4cd7f049a0fe203ec0010d9a1fa424e8d8522ca017447182eb121e232c45b82d311a60abc001858500fa36dc5428db30dee3534236849f041e0e1c82b407d8d9a1fa42b98a310e6a01f420d815506de05a4293824b016a1ec46b3851880fb01f4215836f02d2092c05a87950a32078411c846702e501f639a88d70d9a065403e8bdd0f6237643908d4708e612f43ca8511067e02a46c784f30b66197210acbb9042908e62db87830ca10856366849d06320504193411f8002008c3668011078a12745dc803b0b0a2874509803516a608542b287e7023e3cd431a8a09083220741ed81ff03c20a4c4cc8507069208e44548ecd04ae086437c846d0ae202a428e823f89e619a422542398fce27c4304824906e611cc05a8570842b00040088a13143a0f145dc86cd004600ec3f483170ae6047c79a86351412106440e83db16ea06c60f083d302c605542fd813b89e2112a08fc001143a1b341e2849d142635f43814059906e464c3d080a909e61d9c225829b0bf5008e0008011078a00ec2c28a1b14ea2a2c366803504ca15cc6f187e72106047c1d6802313320d2422780811d9a238c45b828502761cd40f0805920c211b42b880b1016a0d140b483db08360a4c1ea80a9053613cc0d4c5fb0895016600086cd006a09943f38999089e241c1a48ecd118a223484189570ef60164610850907da0d140588411001e11cc82586a5171e045608a883502d104ee0008a8b1506466c11c8473181d008e00082650d9a00d453a8e7d1afa008a08fc0011bc61f9c84182650d9a00d453a8a2f1af60d24040889d116e480c04b8e35129a2d54036c24b0381008e2b681a8802300ec3488001004600ec00883a51772290c34e858500da11a42bb8a0b000621fc50f8a3d05e207842de80070cd2161c279883b00320ccc09d406d8d9a00d424e823f1415004601d80c900da287400880230076256c3668003146202dc2b985cd14a62a4c10a81b1023d085616389ee823f1b3434e82d3023e3e243f4831f004e098c24884b909ae11e208fc7e7042901b60368011004600ec5dc80c90d9a214424e8035023e08fe6c1823e86d71f744ce85610536425c5d1411f867a21443668035141202dc2b989d9023e0d3c459411f842e17340b7862b103a0f6c0bc817704a2047c08085c50b861fac49091fb13610d3e33b842910750cf6428831d06730f948f7431d90a2239c366803511660c162108954842f17346c7865303aa0fcc12886c2842b1e541078c9280db00ec064803b004601b44288a85143a037c714801112b61a740018a31016e27bc5298aff041e13643c58a9303da0c7c19c82630c56207a0f6cb111af217da05bc2c30bc2425a036c02301be00ec2b985cd1032186482e4023800200445458023074a01b401d80c921e2000452886cd21561cd450d8215016e07b210ac0010076294436690ab0b9a1cd450d883103da0c647a2816913da04041618d5b217d07b60d48319128906a600086cd12ae113c2768907004e1fa48418795041e138457f406d80022a0c545919b00460e9450d803b04720324761806c819317342bb858307ba07a2036c001208e02dc036838714a102de33b8429107d01b6000878b0d9a255c276850714a212e401387e90f2a341c60881ed0eda05e416540238002286c01d80010d3a1b345458265004600042e68a51063a1cd4366803504ca02dc57f86f91292) (ReplayFast.packedGroup 6 0x10141bd8043066a0dec132819106aa003a021c011008619b43bf86df106e04ec41d401f81860ffc1c5837b06aa099400f8335001f3614074400b801e290c0078a390716002c0cb800f143e00442b9838b00e600c41c58f110bde28f40ec86d50f4625343908a0b22c6361447782e10e7901ce1b687a10f6e20dc41c86690cda106c0b2823903c2401c1e481c2809b16cc038400f8716002c0cb800f143a284c5048073142e3cec36a91de801f0e2c0058585002201341078a7712b6281c1938a531b0a039454286d5070e44049058307063230f41058151162212e405a800e8213187c2fa8d4c81cb083c6c2895b0dd61cd40218d4d10ca23dc90585090a1a39640808e33099619a44f784b70ba2170a026c38b0016065c02683a9042a045403980b399f60a12039c14d0085013607281090962013425787691b0a206c40c8b8507ce18cc6be835300e5013600880e502121bac6c284af170a35f41a9847511fe02cc0268d4d10ca314473e85090ef102ce23a83330bca048c1f3820710d20abc0178bbd140101365c283531afa13b418c80110b0a013436586e10dc61fa40b380a910f211cc0598c3d140103a647781d9052e0aba026c0111b0a2e1418c8d7d06a611d402680210246264c20d91e5129a2802026c319002215cc3fb815b0e2e12ac0748f0b1b96094c2fd82a912c601341578167200e00bc20d864a82b7081c4bc8e7f07b60f9c15783d709fa059c0af8226821300443bf804308a6053452489fd22c20c6410891e5084e10a414f837310d20d2412e83e1112a081c0848085024602a20a6c0110cda1dfc36f8b55106e04ee8c9841b0f42244c03282330246372c19983f307a503964998a2713e636145c28a21049235f41a982110a0e0b2c43485570c660f840f840c7878e032a036c72d0efe031c30083328017002c505800b0062002c521801100160e2c177806d147212ac25480e50ae604ec3b48b971a9a03a209dc4ab095203942b9872d1ea20c3c038865901d1039619985730e5a1b7c3bf83010a8a18445ee815b01da253a036c5730e5a3c1c51c8f110cd219b40368b9702be16cc2de406d8c22180438c8333040e08b409d400b8016284c1318a1d06260044396838b141a008c5c283531afa02042278349116e238c44e806d075a010c50b8f3b0daa2ffc4dc802f0972137460787450ee63e5a036c263141233448ed8421012e38d439a86a100d902c6125828680770a9401782ca801700ec10a820f05120c4c008872d07160c6407284210852109c0e5801f050a0e9436a82cd19ba1c8c3f4837f0102113c00580b1116e238c6078345055a3e5a072c94d10720a143d086df0efe0582063c72d0efe2ecc30880ee8077004401d83130e5a0e2c2b9801f018e12ac25480e5095e053453b8a8514a6361418c8ec3070e05440748b971ea105466a6861f02a2263a0a6c38b095e12ac01d83130e5a07443b48b971032206c1f380e90046053431489e514e2002419281ec81d3057c07441d18626088a0a6c38b00461ba472e8a71149219dc36a837e81d316cc34140e587160e6c2e880e5017f1cb45cb85450c2202fa072c0f303a2237407486191cad031e008803b003e1cb41c584af01ca29dc5428a531b0a0c647618387005e031c3f986e10dc61554103822d0e0e39fc09d83e70c3e054403940c78e221c543b48b97040e35342d980c681cb0e2c008872d095e00ec00f831301ca1b2c3f986e10dc615540548207045a1c1c09d80230dd23974524867706fd04ee0b3813b0b6616dc038413b8e820fd406685fb0d160d2a072c0110e221c543b4820710321864063c741019a2e62059c7a30c2901d62b985d100ea35cc6a4403b8006007c18c838b1266289c5188a2b03d620dc5c28141005e19cc20a88ef055d007e36f877f0c89004600880c3013e007c21c402b922610d200fc0110322062c132802b066a007c8ad8396803f00441ff802b00260cd40a3818b0d9a0394059819104ca0d5401d83f1080a0c6400f861920760aa426c85ff0e8a207c26a83e9055e22bc7cb836f0852053200fc03b016617345e58155016600ec2e680b7002215cc18983350316099406391410d0e1154364828d03aa116c00f82090275007e16084c3003e0f5222dc45b007511562b08916851b173405b80c722821b242418513051a110200fc01f06650a36189845521c2081c62940c797961b0c35f81d5039e158400c909700e20a34063445b879a425a220c3d51df23ea21f8c01107e100ae00880b3032200ec22085cd08b6101410b81810252073c343842f00561b0a22dc3970316320c1324441862602cc01d85cd0882085c223815506d62f743e6802b1219111e04987b513391106008801687e318ec13240e580760324059402ba0760c441f8802a8167004407280b308730044061441588de11d42138838852f35f414b8837107219c40a640b38022062c059803a80030004323440f80021572051c00101450fee000854c87f300042e743ed8002153a19dc001067509de000827687bf00046e443dd80021c6a1e7c00124790f1e0008c40878b000492043b3800249a20c4c00103110ebe00083b28757000483542e980020ba21d4c0010bb10e96000919a871700041e243898002455a19fc00123490c9e000854a863f000490142c980020eaa163c0010751)))) (q (q (q (ReplayFast.packedGroup 6 0x28ac36a88c300f902f61349097058500de151845c803f00dc0618119006e0ffc0c8801f0016004405e8013017a051c19a81ad0b0614d40af818f01b61b542ff874504f6134c22b86190b0214942c88b9715c21f9c09d41218daa018e40c87450c32181a01bc01f0232002c0088037143a290c05e8063140e02f4542895b14c21a740af8a5313de036c024899122020e1c7a381210332218428384ed09721cec0138b10806f007c0058011006e282c05e8a1700c63da201bc12700620464093815b146a0af47888fb9126e28f401b91ae82b7002c008801f024e1dfc0f086df057a160c29a85bd0896160429284f3057e0a5419987a120a20f6205ec6df0efe07841868155017a200c5ee855905e215ec2668524824f007c08c800b0d3a00440ad812702be018c1c488511f72046c0878319068a0f9c0b2927713ee280436a90ad12620dfa0b2c85119f629344f4826f1e8e0b2c45090b480c709a43968063212e16045cb83b682bf160c0eb8c4d0baa1b0c2b0855f0a4a425c0aa8f6282b7045c4fc8cfb14b6049e36f877f0095007e00f80e5943a008e5188003041d007e00b801f1416039400fc00b0d3a007c01182631412283479d8a1710a21b5439084bb024d008e008800b003e0464011823f01fa0e9414286d506361c8c11e83890b061cb4189815b03ae17541cd86c31a9614920adc04f049a09cc09dc2071911049e41b883912b210944314023803e0464011811d800643d2011c85100160044189811d0ed22e5c0ea8022823b0c4c008872d001640843e082fb05f242740278273040e010c0018cd11912276a00fc11900220474504801f1da104760088119023a214407e801f00fd04760088119023a03f403f877f0e5a40843d0831f10710476008800b0efe1cd4375839f0e5a010c0018fb9163228844f9811d0c32149440e881905520c441ed88f7028a11847d7841b0fce479208ec72d0efe1b7c29a85830cea115c2de91bd0e2e25e43b087b70f9205fa08cc00b0aee11a42e68fa90b06046422b8921024e170a08cc5770b9a160c0f440e9941603961778030800b00142f68f3080ff493408a4073800628c2031c31304d2425c17a8b9703aa0b6c08e40239d7a07ac0ef400f8efe04a2005c38b0022002c0118197001e0ffc06181ad06f609940ad84050efe1b7c1bd82650c5e012c2b3866d106e1e843af84d30be5012e29a81e100960fcc84b82bf09d61edc0d4404b8a6a01fc072830b0bf5003e0258a43009628e41c5800b0046012c51a81970062003c50f404b8046002c1c580110dd6012c530820f14ee256c1d98a1d140e0c9c7dc8819103a0ae41ed822500e62a140178b1122021884165871f0cc222ec7ad404b8716008c0cb800b0022012c0318a13042a251c51384b10dbe1dfc0598353215a04ea059c6250ace301425040638716002c011804b002203a41d48263022a02cc5c282890e6a1b7c3bf801b03c20c6412491e5215a36fc657841b08ea141c2278349017a200c45c88d9112a1e842ac8f2b1e4e20dc39380630e76131491b869681d30e2c005802300960044375862f165620741ed811901d227c428e8cfb0cd219b450b853501c903a637580e8821f036c087814d99f6275a08cc38b0c5e207462782b91bd63ecc595819713e6282467d8d8511ee1434825858f0b2e1f8c06d83411b3a180a025ca0f047e24fc52b89f91b0a2e147d58353215a08446578475055e21a444f863304c220648258119038d008e005838b00460ffc06181ad06f609940c88011009605340adc14720c50536189837b04ca1cb43bf8319029a19b4317837c829b1dfc36f853500fe0f6c84b83430ca2081c28f871880ff14d40f080e5052615d42fd825502aa1edc616404b86f6099431783c28047002c1c580110dd6008c530820f14ee256c1d98a1d13923ad45188a431f720f7440e82b907b608940398a850daa188443b8b11118e236c38f804b0ad2092c1b78caf034a10ac03f87a704fd01ce39a88f70a121434352858f0cd215942b380e48047008c51c800b004601cc1c58a350062003e00886eb189e282c317881d07b60ae45958fb9029a003c51e414d8e6a006c47b81e10a6a142428682930d4a165c33480cd01b6112c4ee84f30666460a039c0731416010c018862f077d010e11f80031445008e1c580430016045c011814d14e21ba44a38215142639745788fb9006f00dc47782af06320d4c588873d0e3e092c394414d822e008c4a382151426004436f877f06320d4c856813b0c4a159c10f8f711d6a208209dc53503c2005420d80bd0f6e17ec23e815b01c902f60f088030ec21d7c15f840d053613c41f980bc80470c4c008872d0dd6008c1448b85029a0a1436a8c91129a19cc09d414d8e6a1b7c3bf801b0a6a07840a6866901ca16f40adc44b0a2a425a0a6c83706fa1e8430c81e30ec1008e189802320c618bc59585350ed23ecc40e8deb06fa0f6c33480e501d2285c36a894d02770d9c5ff40e9a0c618bc40e82b91bd63ecc5958fb9001e2cac31788f70a1a412c1a9859701b6180a072c1e1089613cc27883330515010e0218073942608540018a2680870e2c021807323b62822039c38b00e6000c142831f129901ce1c580fd1266003c51540438016004400fc77f0dbe1cb480c400b8016030c005838b0022064400f819707fe) (ReplayFast.packedGroup 6 0xa419a81470026001430c86532076042c5cb831105521b5440f85ff0e8a0fa413d84d509b60b3c1698027040e1c3c7248346800b17342b98663001e3ea45e585a300320554255830b026a090440084408007000c52180031416001400182bd003e00c449b8036800b000c505800b002e173400182bd003e001401882ed1ee201440ca8a3313ea0844124835310d232bc1f08101039a2772002c00b00060af4000801f0d3a004400280250061005e0018a430006282c00b80030002007c005801100620af40328043240e00a62e685730efe2f7401482fd0bd2242c1e580ec80cb0af4089806500db28d449b84a080cb17542b98665240e00a636f8bdd1225005e00182bd0002007c0058031002e00a4021c11b006f02cc51a4029802e1a74012c57300221cb449b89dd14660c640a089451ee20d4c85684ed069222943ab80cf074609f407087a1195e0dbc78881f50202106c36f877f00da019430087ef018d005e0088113000a087c51a40058baa1cb42b9800500ea193c32984a9017d000e0018a1d041e000400f800b002e10bc007802314c226ec4f7401780060044005801f0002294c50e820f002e29843128567180a27bc0eb80bd0bae16547d78eb50b1e281c4d0848f06320f6c0128342802f15cc2e6801700e6198c50386532076010c5cb8311150a023c36a813b0d7630c47ae40038002007c001826310a224bc1d6800b141a00dc217800f004600a201bc26300162834428892f075a00dc0488029941e27642b382e718de36347e488088007000400f800b0d3a00443758003032a0a0c2178687001e008c014824d0512072c08a823f01b6159c60292370c4e123c4c880b71e8d00a60088283039e1bac4288d83023602cc136873501aa00a462f40d5948a27e44f0881d10320f9c47b850d0a1238ca014c42f039e158484b829080471a1c0e785d5021a313436181bf0ac206141fc400f8d0e073c2e680c50d8644bc33c40038002007c005869d00221bac00182890396008c11f85670b2a00a412680db246e123c00781151e8e01244c88549033202de0e480d5004e228a007c72d001e42541424029817a175c1c48093016d008e34e85730676005c33180230711000e000801f0016214401b809110a2046c0088029000602dc3bf844701660bfc52289f91f560f844f040b797ba00640aa830b04822e5c1b540038006043c03440918baa075c2eb830b13422b9c1ed8b448053045c31285670b2200a44e14037801600442b985cd0cc6005c039865320762e5c188808f02761aec3ee87a115e2106c01b408f83ae4ae44d084610032450466440738ae617343318bcb1e8200640aa830b026a00da011c5cd0dbe1dfc128800f00862f745af86bf0faa267200bc5730b9a198c39680b702162f2c7698f4102aa0ccc77c83d28007045c1364001802e03a40728023003e002c00886eb000224bc1318a0910a2000c5078625141a363440c807d103a0f8c1f288f68007098c42881cf00221a1c2e680c50d86476c32986df249a15144f840018046002c0e781950122007c34e80110dd601cc18d808f00060a2411f856703962bf436586d90daa1a1c14285950efe035412685d5021a1b0c2e18001124200fc26040d581b648dc6448345092e0ad416582eb114222b40e48f470435023e0e7808f0d3a000c19d8687018a1b0c329903b062201fc5cb872d0a8a1b7c3e0407381fa214409380fd10a2073c04880110d0e15cc2e686c30c32194c81d881d172e0c441ed811917a218f42e140238046005a021c653172e40ec36f8bdd1eba157c90e80188047007c005801100461864039820f04c603f40e5831b00860af40ad823f0ace2bf436b86d90daa0a142c785910efe2f7424b8b6501aa3a2c08a415b8022002c00f802300e6083c1318043057a042c396811d822a03f4926820e8217173481d83110ca62e5c00787e10fb2355c3e0810b0d762ff417d804f08c6339c13982a2808700c407e831b0c320474021856715fa301436c8132823b03f4329903b172e04741ed8165001e0a9c1c4411d8ca62e5c2e6857306360d1461b80cd040e16a40ad8701084220e41da87a1214a0e92039c0230c320044039892f143a2824428881900fa1da45058a1717ba2d947684073823a01ca085d03b00ea2bec30087e11aae042c3568b9d0b8504760118619003e002c1d380030239056e2b9865320762be42d48b9706221fac3f08d570d5a240a08ec8510c320044093864f0ca640ec40e8b9706220f6c08c811d0dbe05142a2813b8546119208ec2a7023904660eb92bf08c227cc20d8cd123c901f64288819103a0f944ac88c28047008c50580230062008c15e801f02762a8c0058fa9019a33441a24023803e002c00886eb004624bc50e826314122834428895900fa283c6c68c6f05ce0f8c1f288c311ed01f62b985cd0b463b4c5e584ab09ea04648ed40238046007c005801100fa03f418d815b047e2bf436a8285001e0596396807e82b7072c18d82890ae617347d485a31da62f2c06684ab09ea006408c830b074a0a140ad804f05c604541a38bff0e5a3e820adc573000a33ec08a407d8016007c428807d0277000c093c9330166288a03ec0110ae617347d485a31da62f2c06684ab003213d416881191f0221446c1807c8233006436f877f244d01f6499885103d6)) (q (ReplayFast.packedGroup 6 0x206440d863910e1030603282e703de01a204ec00100ca037c3b486cd0d3a288424d8b0100ba276c027807313e6030418981af18aa0eea039c20d1282195c634405d8002160c0eb83910baa12cc361402780ca015402e8a7f14de28a44a58c9f14b244b44ac8d7d170a0c8404b8e350f46207416f87f9004d017602a807314c229dc4ad8a310d9a419c79a91650642127402e82af02d21fa4488809d0e3d01ce02a86cd165e2d4c24e803500e60cf400292a30642033e4cc8862816b1b348e788190c4a01d2059c7691a62037a03ac6cd093a206440d906107ca04c424a82af19de0772039c0650716288c513833f14522d4c8318b85103a2c141968fb308e9015603a811d000201d40398055057a214403d8517146227bc1908a7f0d9a281c4ad89450fd23bcc2b78dab185e2b241728537083e04e428384ed009214fc02cc8d7029d015603a8bb900b228c453f8a071b560c8436682491de62b240b48373185e1fa420f853708e602d443484ed00aa146202cc073019e02cc6dc86690ae617342bb80590b45033e03a8bb900e6032405f8001019227cc51480cf0a2e2d4c7b882491de606544ed886907c22882059c0b3143d033e00085730b9a24044f98cfb1456363c1234075800201cc2b985cd1202031c03a820f019e047c36680fd05121a744ac80350642335c04b89990fd2092c27c4075800201cc2e685731202031c03a80cf857a0e3c28b8313017a462487082f70a6645044b580d2818f0004115822120761a0205ec0010626145c1c785cd0ae63bac05d8bab0ac2193c1e687c3039e2f2c3ee8bfd21c102ce49b833d147501d62b980730b9a01d453f8a430166000203acbb90ae601cc2e680bd00ea02fe182833d1ee2327c1908421012e0b644a28258817b00045188a2910a2287c059c517062602cc2d186192076206420c84010ed205145d440b380020c4c1c786cd091a418437c876901be081c8708f23047a07ec13a904680eb01d4039407b81920af203ac5730b9a15dc2d1858300b33c8c02c4073871600f40398bb900f601d451889f3144e28a47b88ef31afa07fc459407b87162ee403d80b314ee0cc45038dab0d9a0c848b28f351de630bc56482cb017314dc42c40b3977202cc92689fe81670e2c054c8e7000a49344fe407b80020e2c5dc8a3113e6289c514901f051e092477991651afa2e1482388b308ea1e840b7863511ca363c40e840d07b605dc0bc832f143e453c4ed8541029100f61c5828901fa083c08f8215063e1b34190828f16aa20e45bc894d1af6025c71a808106920b6412c88b7113a3b0401e8f590df101ce2b980b300e601ec03ac07514fe16bc537407587162ee403a83e307ca0cf453b86cd0642459463881690fd20b4c1758795121e027203dc001071e095c2b9800901521fac3f7808d00de16dc27580910022001c91385b101fd00265dc838b01be38a420c800903b629fa004c0650716206c1f183e50b0a01ec37a86f718420c5c7608529055e1fa4004888281530004032838b17720e3c12b85850e6a02f453b83310d9a0c848b28f35093a1fa418a82d305d60abc76688ab116e086457f86f90ed23b04054888307b602e489240bd8e6a0e2c5dc80bd14de25645c28d7b0642025c71a84210a0e092c35088991162070205ec0010716161405e83db07ca101c3fb831711ce266438140bd8716239c40e881b0a1e001430981751a2502de00080f521d616cc2db84ee81670e2c50f89331462289c51486cd093a00d46be88b302de18d440e841907b6363c0ff80a980020e3c20380a90fde233404684eb16b102a6000838f080e0c4c3fb8da7065e09542798b5913164382048c5b70bf60042047c065071629fc53780838c3e183a03dc0010716410c5428a71093a001203ac38b103a187c315894714ee0c745374073871624dc51d8a1f148628e4473800480cb0cdc000405f8a6a160c29280110cf9011e18191408087067460b40379a9a20643128a5680532cac49f402782062082012c2950a49008e17886750031005e761838702a1004629a84088003017c00040059e6a35ec3814001800a030c00280310002004410180050bc6005c0118a35143e27444ee40238d22000200bc0010022080c00286850ffa175421d8b87008e197c6568b0b0b8600842604011800a00c400280010bc603440088016803f187c52b4011800a00042f1804101a216140088a3d0bde0c6416484371b0618843b8877300463b0c0f6824b1a8e0dcc3d2825a8023007c00280110002010419485730ffa0b242f180d10e5a013c51e85ef00f610dc6c1876910ee0c640418601061202a41038a3313ba1b544a28519049607cc1b783730e720b740828364803f001401880050002178c0688017003e044c00280010bc601040688585147a008e16484371b060c6458b88771622222c3ca8411132227d200fc0050062001400085e301a2007c00bc2c9146a159c00b401f80221cb400087fd000a01042b985d100ea12ac25480bf00d603cc56088dd0c3206141df83330106116200bc625180a087a005c0490211001604f80008007214440e40018006030c005800303220994000801f002200140d680171376063a00bc1ad0ace0c6421e87e9066a1b2c3bf8b5f0bae10bc01140058022002c00f800100060ffc0c8835504ca15cc2e6800f0cc6) (ReplayFast.packedGroup 6 0x1fcc37280e7232d046629a84f3124204b2087c44b08ae06146e241038dca300c09640938a6a024c2ba84f10896167c17481851b1e42e2004c0010a6a026412b807f071600141bc80b706a2002408187ef1b4e38ac084410b8ce21542084c001065e13cc3f983131b82061c3af82f30f060622081c001011a16dc5b1801081ff2d5452b40f38002174404690270a3e439206dc0df07163cd420c881b076618bc8fe863307c635ec49f80da80ff0004032838b000a24cc5188a27096a02641c28a2913b61b345c2828f090e137c05b807f1afa288c19f83b10e6a03b623a832c81d7027c01840db84ce0aba06ac81d067e2a7c21083210f4242941da40d394761dac51a407f81be23c420c881b02fa28ac51486cf184201fa00fc625003d01b62068159241a0572013c001071e009c2de84571f1a056427584ee804f00042ac822111f1005e1648436800b00140698030800b000403680d301aa00143fe80170d0a009c2b985cd1996240421d8b970c7a242a013c00501a601b402080d1143e046c51e86d5146a0f3c51989dd0ace1644013858e802f01b406980050082046c00280d10592287c51c8f35147a005c519406d80da034c002804101b6287c00280d1147a14ec51a40e99f2a0002036c0d501a6000400280d10592044c051806c804f123c06c81dd0bbe188401340e589422782005c3872202002a00bc321002d038658784a081ab0354002804101a638a40688a1f064239ec3f440d5800a0104069869101a9036e00085db0ffa1a148728ccb08762e7206ac00501a20b2406f843681a7027c00240a58f7e000203fc065145200ee24e8870800b00ec52180010076492415e8005143e0c848f289f5175a46ba03ec0010efe1b7c206875f065e1fdc2ac91bd1901016e92e82148077000401d820f01fa001404c807e807b08fc107838b042a39f400d403b800200f451880050dd60264503805b0076281c124832112b6294c0288ac9014a107420f8101017227bc03e90c4817300040eb83911f8501f6209810300920ac443483650a6e14bc267403b94c20924190895b071629dc1ef91e5103a206420e841f07ca0f8c01d88f70a121434352858f0a7239b201dc03b090202e48b1405b800202640558a070642479420e841f140e29dc124805513de294c211841300920ac48268868807f0f8c15788f7084211bc578403d800200fc02d803d10a20014375809901a63ccc31282e718de159c1f184850b1e143403e88f681a7353c4c0407380021dfc859807104620c445ec9251254e2cfc8de84ad08f6450480d91bb0fde37042e58bd117b900fe428803d007e1a7403940cb8b7a13cc0ae409d800200841148919065e47347c685bc807f000402d8005007a026429a80d30236027436f80d50efe033c035803f190240d4279832f01d6057486880ca807f46f401f84ac81ab00040fb8b97019e42cc03881730462035204ec85112b23dd479a809c81ab49442fd81e881a7000402d8005007a0264089839101a61b7c3bf80cf016201ac07885c921820cbc279903481a721447ba8d7b08420b6454f40cf800201bc29a86df09d6489c81a85fb004232045f4845681630004859807102e608c4000814b06c502766bd8b850a0e2264458803b249a02c202dc00500b60274055c0010ae61734480890b00de10041188b970622048c167832f03f646ec102843f228216845e582c4813b00040028055007a214404c811b0106458404b408380ca020a02dc005007a000402a885102361614375809901a60274039806510a2256479a8d7b170a141c23a8899111222a44588d55007622e405880491e5602ac12180cf00b60f8c25186a31039033e032821d1e7902c67be819f0642108404b83bd0d4202c204ed24d13ed00f64998851007a288c04e80bf8c4a0b9c6378567057223cc060409d800a00f4000809d10a202644f98a2119f628ac02e89db00920d4c021c249008602d6795829f053102765118851144e0cfc62780031f6601940008851170a02644f98cfb065a0d4c23a403d800200142b9803d144e1734480890b000201bc200823101322e5c188901f02464a9c1978089237500f60008851170a01544ed8a21007a2bc441d87af0ce6026423a89f3117201d602482491e5500f602a803d13b5015600083910ba21cba01ec00110a22e1404c89f30092010c76f82491239009e1f1881e802b000423485b709d606dc0d0835e800b015400280fd00ca0c8408f86cd047e083c14487e9012e092c38f88a703960ebc5fd82b71e310016032800510a228c41908a7f0d9a256c02a8a610fd200546f2824b0e3e229c5298bfb16021ddc78c401594fe1b34530893112b6107c20e8a5318ce0dfc6d788cf02d5001601380151476009c00a8a43004e005450f8bb911ce02fc0028072804f015407e820f023e00f411f86cd0d3a0c843f4856700e50056013869d002a29fc514894b017e01ce210832100ea335a00ac0270d3a015400a8a6112b628c436680b50642037c3ba89310fd2159c2c1805d14a6319c4f7804f160202cc0398a0680eb36fc5bc80ce802b009c04a809d0d3a2ee404a833d00ea037c3b4858316a6017402780b3030204a40ca8421002902ce00080df071e0c4c0d784b31e9e02ca069c1330496025a04ec0650d9a12745dc802700aa288c49880c1013a))) (q (q (ReplayFast.packedGroup 6 0x290c037c06f000a0eb405b406f800a0074033c00103c2019a00ec001057a00140f0832b0ab200745e981631962106c5bd844315e2112c0dc87a100dd021e0008395000a0cac1d08fa707b6405411c80df103501be3ae84f30eaa024c15f4067853a0a4c37390150f0605c200ec001000a0f6c80a88d50aa61e0c30c865080330004002801d000200640029279047e0e4419583ef06ba033403380c5081d019e000800507de0cac0438ebf0032083c0048388803300041c8800506560fbc1ae80cd24f2044c00c80c500ce01a449f40198002021c00283ef06563afc1c8901706ba248c07384a700de0d6c09292790226156427387f7091612dc00485b9097e015c22b80190c320b440af8001000a002419583ef06ba0334375838b017a20742c887e301a630f450340d380ca12c47d98deb13720b7a05ec00513f2298467d800914b5021e000800524f20e441f78087017a045408f823f078a031400081cb047e00141f7821507da02c41428277186a081c1b180cd1d6e165c2b4856b0c621e3205ec001000a007493c839107de044c05e80c583ae268422f842f0bad02f600283ad016e02c45e38067871612840338a60816f01941c580df0832154c478912d1ce605f48fe86cf093a2a4c43840878002001493c839107de044c5e48117017a0e2c05b8289041e047c0e58215078a0fb46be8009050a0b346d68c3504ee1dbc20a8207055e0d8c3188086817b000418983ef16ae10c491940b7800a045c12b838b016e038405840b780ca0e2c2a980df0832313c89686390c6e2a740e240b1800a0026000853507de0cac0d84005800a02c4004816c806f185c0004017859200da004c0050162326400080170c1a00141bc822f057602c400480d10e5a2edc0188af90ed234241ed80b70c4a207a05bc0b11469005e00280b1193202c400480d1008228f400b80d3143d005e00080b10062037c00b80f50742176c86185a70f3618641ed881e802f02c40188009002e0342059c5670b1e00b425040b1813e0022054c9f9071a2782049cf910001019e25080338106295a006c115071a0932004c009057a49245218001000a00c40b68c9906f200cc2ea800d0e5a08bc15d91c704d60d8c57c83ab03a6498c88b400d800a00cc64c816d0062019c12b89370019019e00085d501f20e8487287ef065e11ec2e08669222d00ce018803300ce0004002803302da32641bc872d175a08bc15d87871522471c1358af906c62c2c51c818307562d543414067946a00141c28a1f126e28ec51c862f10763ecc338827080670004002816d193200cc2e890e50fde0cbc23d8067199500365198065143e28ec51a86cd1602124c4738f330e0605ec210800d03ca20ec0d183b8809f1d7c3b084eb09e2158c879403380660002004c0050012013c03fc3850499013e0008009041e03f40028379063e0e0c08a8099023e00fc089820f05120e2c10a8b8516aa20ec33980b704e208fa004c001001200141bc804f1baa15e42ea81d710a201440a1810d0bae0c2c23284632166106c20b8f6680c3281c1c689ee809f00240028379009e00fc1a88851004201842b386250b1e00b41c280e480c30e144f04021800200fc18985730b9a240406380bd21c2462472385330042073c0628152807f00042ea81d7213a2f2401f81bd088a42cc2b091eb1ecd013e0008099001200141bc8583007e032402780b306a20004004804f035e0264189800506f2214440c881b0c320f6c36280bb039e106c8c4844515e214cc17d90e109a2081c7148ce919da2c04680403f80020a045e44029800212cc33a4009871600140048dd5022615e401f8487005100fe1c189fc80530e2c00480051baa0de404a802900fe3cd404986eb1af6335c33480a900c2206401f877123fd01868fe862f00c227e201fc819007e2072035c0010b9201ac05840a9800200146ea83790efe1b7c06780b1216644e4078822916b216fc08c40938716002403f8bb9012629bc0548a768127000400480051baa0e2c5dc818106f2025429a811300fe3cd40938cd70cd2036c06a87a101261fac087906909d601c46c7831102c1035664f810b1071024e00085350126035401086e70982043c2e085cb09d6043409590b3241a0d8c3b4820720c6150a06ac5350232040c0874095800214d402880550ba2409c8729069035618642db8f23180e01c420c8bdd12f90026000807f0716001404c8095022600245dc8339094203540938d4f01fd0356000800506f215cc07985d1204e03d487287f30c3204fc791841910322f744be87690a0102561c58351012a0e144f24095870a35ec79a892713ce2e14100400980020194004809904ae01fc1c581131772035452b8a6f153a29dc52492a30d9a00d404a8f3304e209140bd8421034e092c1bb40d580020264004807f01b600041c5807f0012044c04c8f35024e335c3348535000a0de408e87eb025a088446683db0806363c06a412d80021fbc3f5812d08ae3a941748d8f206904b600084eb09e6039c59e412780ca2ee41c58a7f07be319c53086cd093a24c42cb91cf06e10476000809907162ee4004807f19ae19a4338811d024e1e8464f85511071049e00086e7004214d4049810f098213ac2e085cb216604ac5c0411d800214d41c581190896115c30c82e9030a20746c783db206a) (ReplayFast.packedGroup 6 0x23c30c8fa90b4600743738085053a2d7c04389b4815b0014026804f026e023e00b8003073a0af400280a7103220743b483db027e40244da905f01e101362b980a7047207840738163021e11f414a804c809f001400b804f0716019e10b8066809f005c0028bb90012013c40c881d0ed2019c0018dd5014200141d68819011e1dd40748177015a020c3558dab13de294c263916a815b279416a8a488143281c04189fc809f001400480031baa161430c861f0c5218ac02785cd149229bc4fe8a7713ca01c677980a080cf003c123404f8ae600142d18f4101a6363c00e8dc7053a04745ee401d826601c414a868e802f013c00e8067000a02b406880170ffa16ea056c0410039019e0028003014e028c01281191f1a02ca00ec01d015a0af402780f51469007605682bd009e0074011c02d1469007600280ad009e008c033801d148500b6312802d103102b602780ad01ee041e428823681ef00140278117015a03d671480df000a0eb440c86390c6e2ee440d80d581fa12741568a7f14f245142ff40ad804a001405180bd015a0e2c060c0d50626041c0ea8d8f088d02b6002804f022e02b463780b0817b10b414d8124815b00140278117016200b62b38625000a0eb440e858f057200b428680c0809f00141018005014e013c15e838b004a01e407080bc809f15cc02780ad01ee38a40858a3b1032043430f80f4821b206430c90590b45042e71480ad009e161412b8819177228ec40d817d0dee1274610810b062a3b340f387e881ef02b40278257000a052440d8a3b103218ac314861f0c3215cc0a2848d0b4603d62e68a38815b013c00280a701460094093808d00f203dc103813b017638a407a88190c3204cc2e686f7015903d6002810d014e023409380a30ae6000c06485b709ce03d4604845702630da42ba8154809f013c06f804101760af2027c0df0082013a07bc10d026102f62e680c6809f2ee406f814b0176001406f80f7000a037c2b98769014e290c51d8f710eee1b341a788b302de18ac038881d07b6020c51c85cd0bd2031c05e8005014e013c0a087eb07d60a7404484a509d21a5462e848a817715cc00280f7014e028c0128127011a04c409d84a50a16055405d414b81be11a40028003014e008c07b823903c2039c046807107a6034c2d98192829311a405380f704720784073807102c60b5a032c0650489028603280a0828b01940e24001856600020a1c4b30001050633d80008137026c000413f880e000209dc433000104e62fc8000808b01140004135975a0002099c7ed000102ee05d8000826308d4000412d99d60002095c5170001049e0dd8000824b25ec00040998132000203cc0790001047613c800082332d5c000408981120002089c32f000104464808000821f2f4c000408d811a0002086c24f0001042e032852882073a9400040ffa392000207ec06510e103e62df800081ef3c8400040f58b6a0002079d15d000103c61e0800081df43e400040eda1660002074c0651011039e80a800081c3375c00040db9b4e000206bccf9000103565d4800081a703dc00040c59542000205ec35b000102de1b0800081670d7400040a786560002052c3f70001028e1f78000810f0d64000404f86ae000201dc22f000100961c78000803f0e440004003800600661018004802f037c00b40038032000c0184007800214d419586df03c22d7c02783eb0bf61d6c2254003816e001c002800300320af4012801f0002175407a90e50ae61994255867e804b0004003800300320af40518019022602ca003c001000a0cac001800700320af4012803b10721e848d786df1226017a01dc0050836481c000832b03c23e6402f40258002006415e80050656000c0038025007620e43d091af0efe1b7c027403b946a019400283ad147227d467d8c4f0c5e3ecc6f5842701da2072012c001000a0cac003801901ea4394875840b0b662e5a003c001072a08bc15d80e880070064018803b00320af40018007003f007c00c80a6803f00641e7400780020014003801f1039001e00c8a3b0032001430c800701be009440d403b80020064001800501ea176c01d8001057a0cac30c903b08320fdc6e68b29052a4a9c4da83eb01ae1224614403b8002176c07a8019000a497c2d680ef091a3c8c23f8f6f135a4a3a012c03b1479007e20c83db03c2007c003c001065607840338006803f00945e9400380320af408980870166000400f808700320af407a8181000629fc5038a770c3e35343668c2f08321da43d088dd21ca0c0429e8c068007000400f81810032001419580a500060f6c7bc905f07a226d492591551d05021e00c808700de02de00c8a42810f00040028019057a03d404380010c3216cc2db841900e207842914087a1d6000201dc0650d9e20640be8005075a3f9c610803a803f0064018808700320af400f811301c20004002832b01f2006451a401f810e02dc00f8019057a029e08980a6816f00041ca8019000a0cac7d383db026e2352059c01f014f02cc51a4087803200c400c82bd010e0004002802301be0cac07c869d04ae006440d88f10832029c51d80650c6e206c0be81c519de210424a858d04be0ad408887e8814f23c452c83930335008e000832b1e4207840338525000f1564003802309d60632049c583014d021e00c82bd010e)) (q (ReplayFast.packedGroup 6 0x8ea006c001001604ac0c7840507fe07e4210800d12ee0e5a006c0250041002e000800707fe0e2c000837b000600140414007800e002c006800100360e62006c001000e0ffc202800d072e0004302800100ba388c0c7400d800200340a3800b03161b341fe86f4801b002c0038025028600fc29a8583012600a42de8011004e13cc34f917f01da03e47f0400b8192001e000800306f60e2c0058007035a18bc00484190005001e000800b07fe001c1cb804d0c09001e00584690146029c012812700f2023405985b7047204cc09d8057008a04c4003400b80020e2c1bd83ff080a002c0008003000a06b40c5823b08922e144a8834d051e1ddc1f282cb1afa141a005c00103f210141c583ff00160e5c27d818f0006007c04a400b871600041ff8405084218fc012846900161fbc08980db09e604245ee87b70b32024422580ed211206d41b4400b800200940c5808d0f060052002c00106a9000e132800180320004018800300020934005820f001a001405180d7022a0e24124877f017a002401e81cb08260bfc4ce844701f62f72005c00b000200c2005c001041e003400580ab058d002e000800d041e002c00783a50156016a007c00501ae045412480a30006029c3bf845301fe0fec1038037016d002e000800d000a035c107804d0711000600088510006003400282bd01ae0e2c0558a61140e028c4f780a7001601a406680b70492081c8628a52801700044288003001a001415e80d700c20e2c50389ef12b6006c54286d52202092461784810f4a294c02490c507c212e479582b1117a21a401c8ee912ed0006000800d0016000c0b6400b8006001406b8dd4800f16dc273845680030004005800d000e290c49b8a3d235e1b545ff803508520d9a003c003000a029c09a845301fe2c2c00382e707b63a4409c40078efe1b7c5af81e10036001c23e85fb089614540734001801e002c51a800b001a001400092071485000601d872d00020a845cb80d301e5003e00681350016000c0028a4313ea277451a804d008e28ca005c0050016003406b802f001e028c00180a700461a74705801d140e2a14211824922020e1c10381fd07c202dc43480cd020a431a00ec01d06a600cc024804280672804923894d070e022a011c02f001a001406b8f75001600bc00e8535004500be005800500120076001811b000a0eb405f400b801a001406b801d001e00cc001811b015600bc0508e0b1eea0124001811b010601dc0058a84805f15cc006800501ae3dd4011c00d000a035c705800f0006046c0118a07150a108c0248249220200bc0fe807703663caa011c005001a035c1d68b8506a635f423a8081089e22e445b88e300ea280492392770daa2ffc4dc866900c612e43b98928803b000c006811b00460074530800d000a035c4fc80091ee229140248fab06a60d3c48e401d801a02ac006877f0006046c00280d701460024050845301fe010400e8a49008f09241a9834f009202d2020c423040e048c01b80ee8047000c4f789e1003a02ac4f2401d8dbe1dfc00280830095003e00189ef029a27a2006c00f01d6003c00680308037017c052801c801b003c00d8285041e0e94006811f0006411c1c4823d004a0c4c870820704ed006e002800f023e1b34051820f001a08fc001824d0512006c00e856700fe1fa44988323004600b408a926b049230bc5c6883106ea041444381ca805b02f405180250181008e007800d000a08fc051801d0ace047c36687e90646000c126812f12621cd41448f71051e0d3c28380e30a7e189c24a80651282072a00ec0a703c204f402f401b8e6a003c107800d047e085400d80b0802f029c093808d0c9e04ca006c00f0062027c00b800f001a083c1d2801d07121a7400280a7004a01e4070833b018d00760078cdd0429005e0078031001e0344107801700f60b1a00bc00f001a034410783a5023e005c6438114802f0014051800f001a034410783a508d2029c0128127011a02cc2db808909ce115c3348836801b003c018800f0082083c00280bb001a019c163400d801e02ec08a80050492000c00680170082083c08f824d05120eb41478b8d053e0d3c276847511ae22e40338f2b042a01243368b55029e12f43ca8470802f0134002400f8032003c016801d002e000c019804f0c4a159c4288a0714fe256c4f78a851892314c0f3821300a602bc034400f803a008c016801d002e001405380a3009e21441c58a7f150a314c10380b71b6636ac24684b7000600142b985cd001e168c82a80470b85013e00e8e2901be00141d6881b17721064314862b01a900b600b801d005a00cc08380f4806709b4530402d803a00b4011c2bd004628ea016c01d002e0aac01180c90715008e5dc8e2901be00141d6881910361274610817d01f9007600e802d057a008c00281e10066017c0528295021d00ce0168a43003a01ba016c01d002e000c0028009005a21445308a0714fe256c4f785670d9a337c3f48ef3239e01a424d80d9015e14c402c82d2805b2ee40028017003a00240278819103a1da415c8017003a00cc0018181005a039409480a914c229644fc8a45032a3dc4024916b116500ce016893f00662982027c0050012000c312861f0c5218ac49f89e10152298452c89f900e2291200ec04f000a005c0538573015a17340888d8f08a6) (q (ReplayFast.packedGroup 4 0x4b4128800d17ba10bc0e787cd018a118436281570f9603741fc400d817a026c4ce815508a211342af802b02061b12005c001014606b405383ff06f60e2c23540038002030c0018001000e00241ff800b028e30ac055837a8017000400280070dbe1dfc00483ff01560dec1c5866d191a029c3af809b1bf605548a880e10055001600080c30002001c04c8397080a0ffc00281f900a2000412484210a8e02e40808de0800b0014001800107fe00241bd838b0105002600080c30002001c1ff8099072e002c0048604801700040038099072e0ffc00682c7001618142c185350efe017406780ed00e6160404e80cb012500360018001001614d41ff800d00120cd40a38013001e0dec2c18120801f0004001906303590036000800701320e5c1ff8605000210141ff8a9f0002001c3bf86df001602641cb853507fe1e8403e875f0fde13c4275800d0b060174039858100da16f2006c001080a10840fc8547003e01aa005c001000e14d406480550716063c00083ff0016002419a81470026000c64886690241002e000800701320e5c1c0824907fe025c20240078002030c003800f0002062c005800d00220ffc000839700ce1812008c001005a051c00880010b8d00462e68016801b001c006800f800600040d685670c4a062c00081ad1596) (ReplayFast.packedGroup 1 0x2030c04f8001018600041ff8003066a001c04c861c8007001c00480050006002c3bf86df0146026422980ff1616))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h52 h58 h59 h61 h91 h100 h107 h120 h122 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3086,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z4043,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,Z2306⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4159,Z1019,Z1019⟩,(R u65 Z1676 65),Z2412⟩,⟨⟨Z474,Z3811,Z474,Z474⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1914 6),Z2570⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1383 27),(R u121 Z2107 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z4078 u100 100),Z873,Z873⟩,(R u27 Z1547 27),Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1053 u69 69),Z1716,Z2439⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3900,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1950 70),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3980,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2161,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3255,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z900 27),(R Z4100 u32 32),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1584,Z2358⟩,⟨⟨(R u65 Z402 65),Z3598,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1093 70),(R (R Z1795 u100 100) u115 115),Z2483⟩,⟨⟨Z577,Z3918,Z577,Z577⟩,Z1286,(R u71 Z1993 71),Z2712⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,Z1457,(R u107 Z2217 107),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4122,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R Z1637 u128 128),Z2378⟩,⟨⟨Z443,Z3668,Z443,Z443⟩,(R u7 Z1127 7),(R Z1876 u5 5),(R u121 Z2522 121)⟩,⟨⟨Z618,Z3940,Z618,Z618⟩,(R Z1320 u122 122),(R u120 Z2051 120),(R Z2748 u125 125)⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,Z1488,(R Z2275 u100 100),(R (R u120 Z2911 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3100 u122 122) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z846,Z4049,Z846,Z846⟩,Z1523,Z2315⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4166,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨(R Z496 u43 43),Z3818,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u120 Z1196 120),(R u6 Z1921 6),Z2577⟩,⟨⟨(R u70 Z673 70),Z3964,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2124,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3208 u125 125) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z4083,Z880,Z880⟩,(R u27 Z1553 27),Z2337⟩,⟨⟨Z368,Z3489,Z368,Z368⟩,Z1057,Z1727,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z556,Z3904,Z556,Z556⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3984,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u91 91),(R Z2167 u122 122),Z2820⟩⟩,⟨⟨⟨Z161,(R (R Z3259 u125 125) u128 128),Z161,Z161⟩,⟨(R u51 (R u27 Z907 27) 51),(R Z4105 u100 100),(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1615,Z2362⟩,⟨⟨(R u65 Z411 65),Z3608,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),Z1812,(R Z2487 u128 128)⟩,⟨⟨Z586,Z3924,Z586,Z586⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z763 u32 32),Z4006,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1465,(R u107 Z2221 107),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3328,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z4137,Z990,Z990⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z451,Z3691,Z451,Z451⟩,(R u71 Z1139 71),Z1884,(R Z2537 u115 115)⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1334 27),(R u57 Z2072 57),Z2753⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2280,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z4054,Z856,Z856⟩,Z1529,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1035,Z1696,(R u107 Z2421 107)⟩,⟨⟨(R Z521 u91 91),Z3825,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 Z1204 120),(R u70 Z1935 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3970,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3220,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z4089,Z889,Z889⟩,Z1564,Z2342⟩,⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),(R Z1743 u100 100),Z2466⟩,⟨⟨Z563,Z3908,Z563,Z563⟩,(R u121 Z1260 121),(R u7 Z1973 7),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z721 71),(R Z3990 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R u107 Z2202 107),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3265,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z948 u91 91) u115 115),(R Z4111 u100 100),(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1621,Z2367⟩,⟨⟨Z425,Z3633,Z425,Z425⟩,Z1110,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3930,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1303,Z2005,Z2732⟩,⟨⟨Z777,Z4012,Z777,Z777⟩,(R Z1476 u125 125),(R u107 Z2253 107),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4142,Z999,Z999⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z459,Z3703,Z459,Z459⟩,(R u71 Z1148 71),Z1892,Z2551⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R Z2086 u43 43),Z2761⟩,⟨⟨(R u1 Z811 1),Z4032,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2294,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3179 u58 58) u61 61) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z4060,Z866,Z866⟩,Z1533,Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1043,Z1705,(R u107 Z2427 107)⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3976,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2144,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3233 u59 59) u61 61) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,(R Z4094 u32 32),Z896,Z896⟩,Z1576,Z2348⟩,⟨⟨(R u1 Z386 1),Z3545,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1077 6),(R u51 Z1749 51),Z2474⟩,⟨⟨Z569,(R Z3914 u32 32),Z569,Z569⟩,Z1274,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1452 u61 61) u157 157),(R u107 Z2213 107),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z4116,Z954,Z954⟩,Z1630,Z2372⟩,⟨⟨Z434,Z3651,Z434,Z434⟩,(R u7 Z1120 7),Z1866,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z610,Z3936,Z610,Z610⟩,Z1312,(R Z2034 u56 56),Z2739⟩,⟨⟨Z786,Z4016,Z786,Z786⟩,(R Z1480 u125 125),Z2261,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3380,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,(R Z1661 u161 161),(R Z2404 u43 43)⟩,⟨⟨Z468,Z3755,Z468,Z468⟩,(R u71 Z1155 71),(R Z1902 u69 69),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),(R Z3954 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u121 Z2100 121),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z828 65),Z4037,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R (R Z2301 u61 61) u173 173),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3087,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z837 65),Z4045,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,Z2307⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4160,Z1022,Z1022⟩,(R u65 Z1679 65),(R u107 Z2413 107)⟩,⟨⟨(R u27 Z477 27),Z3813,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1191,(R u6 Z1915 6),Z2571⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1384 27),(R u121 Z2109 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4079,Z875,Z875⟩,Z1549,Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3471,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1054 u69 69),Z1718,Z2450⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3901,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1951 70),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3981,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1422 u91 91),(R Z2164 u122 122),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3256,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z902 51),(R Z4101 u32 32),(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1585 u91 91),Z2359⟩,⟨⟨(R u65 Z403 65),Z3599,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1095 70),Z1800,(R Z2484 u128 128)⟩,⟨⟨Z578,Z3921,Z578,Z578⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),Z2713⟩,⟨⟨Z746,Z4001,Z746,Z746⟩,Z1459,(R u107 Z2218 107),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4132,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1638 u128 128),Z2379⟩,⟨⟨Z446,Z3670,Z446,Z446⟩,(R u7 Z1129 7),Z1880,(R u121 Z2523 121)⟩,⟨⟨Z619,Z3941,Z619,Z619⟩,(R Z1321 u122 122),(R Z2059 u100 100),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2276,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3101 u122 122) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,(R Z4050 u32 32),Z847,Z847⟩,Z1525,Z2317⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z4167,Z1031,Z1031⟩,Z1687,Z2418⟩,⟨⟨(R u107 Z504 107),Z3821,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u120 Z1198 120),(R u6 Z1923 6),Z2579⟩,⟨⟨(R u70 Z674 70),Z3965,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2126,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z4085,Z882,Z882⟩,(R Z1558 u32 32),Z2339⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),Z1736,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z557,Z3905,Z557,Z557⟩,(R u121 Z1249 121),(R u7 Z1965 7),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z714 71),Z3987,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u91 91),(R Z2168 u122 122),Z2821⟩⟩,⟨⟨⟨Z162,(R (R Z3260 u125 125) u128 128),Z162,Z162⟩,⟨(R u51 (R u27 Z913 27) 51),(R Z4106 u100 100),(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1616,Z2363⟩,⟨⟨Z417,Z3611,Z417,Z417⟩,(R u70 Z1102 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2488⟩,⟨⟨Z590,Z3925,Z590,Z590⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z771,Z4009,Z771,Z771⟩,Z1466,(R u107 Z2222 107),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3351,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4138,Z992,Z992⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨Z453,Z3696,Z453,Z453⟩,(R u71 Z1142 71),Z1886,Z2541⟩,⟨⟨(R Z628 u69 69),Z3945,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1336 27),(R u57 Z2074 57),Z2758⟩,⟨⟨(R u1 Z804 1),Z4029,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2281,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z4055,Z858,Z858⟩,Z1530,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1037,Z1698,Z2422⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,(R u120 Z1207 120),(R u70 Z1938 70),(R Z2589 u122 122)⟩,⟨⟨Z682,Z3973,Z682,Z682⟩,Z1414,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3221,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,(R (R Z4090 u32 32) u100 100),Z892,Z892⟩,Z1569,Z2343⟩,⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),Z1744,Z2468⟩,⟨⟨Z564,Z3911,Z564,Z564⟩,(R u121 Z1261 121),(R u7 Z1974 7),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u71 Z723 71),(R Z3991 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R u107 Z2203 107),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3267,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4112 u100 100),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1624,Z2368⟩,⟨⟨Z428,Z3635,Z428,Z428⟩,(R u7 Z1113 7),Z1852,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3933,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,Z2011,Z2733⟩,⟨⟨Z778,Z4013,Z778,Z778⟩,(R Z1477 u125 125),(R u107 Z2255 107),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4144,Z1000,Z1000⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z460,Z3706,Z460,Z460⟩,(R u71 Z1150 71),Z1895,Z2560⟩,⟨⟨(R u6 Z641 6),Z3951,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u121 (R u107 Z2093 107) 121),Z2762⟩,⟨⟨(R Z814 u145 145),Z4034,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1510,(R (R Z2297 u61 61) u173 173),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3180 u58 58) u61 61) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z4061,Z868,Z868⟩,Z1534,Z2330⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1045,Z1707,Z2432⟩,⟨⟨Z533,Z3897,Z533,Z533⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R u51 Z2607 51)⟩,⟨⟨(R u7 Z694 7),Z3977,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,Z2154,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4095 u32 32),Z897,Z897⟩,(R Z1581 u91 91),Z2351⟩,⟨⟨(R Z391 u137 137),Z3546,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1086 70),(R u51 Z1752 51),Z2476⟩,⟨⟨Z574,(R Z3915 u100 100),Z574,Z574⟩,Z1275,(R Z1979 u167 167),Z2706⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2214 107),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z972 u148 148),Z4118,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1634,Z2374⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,(R u7 Z1122 7),Z1869,(R u57 Z2505 57)⟩,⟨⟨Z612,Z3937,Z612,Z612⟩,(R Z1317 u122 122),(R Z2035 u56 56),Z2742⟩,⟨⟨Z787,Z4018,Z787,Z787⟩,Z1481,Z2262,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4150,Z1004,Z1004⟩,(R u65 Z1670 65),(R u107 Z2409 107)⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,(R u71 Z1156 71),(R Z1904 u69 69),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),(R Z3955 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1377 27),(R u121 (R u107 Z2102 107) 121),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z830 65),Z4039,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R (R Z2302 u61 61) u173 173),(R u121 (R u107 Z3028 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z840,Z4046,Z840,Z840⟩,Z1520,Z2311⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4161,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),(R u107 Z2414 107)⟩,⟨⟨(R u27 Z480 27),Z3816,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u120 Z1193 120),(R u6 Z1918 6),Z2573⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1385 27),Z2117,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3206 u122 122) u125 125) u128 128),Z35,Z35⟩,⟨Z876,Z4081,Z876,Z876⟩,Z1550,Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3472,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1055 u69 69),Z1724,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3902,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z1952,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3982,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u91 91),Z2165,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z903 27),(R Z4102 u100 100),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1586 u91 91),Z2360⟩,⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1097 70),Z1803,(R Z2485 u128 128)⟩,⟨⟨Z579,Z3922,Z579,Z579⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z752,Z4002,Z752,Z752⟩,Z1460,(R u107 Z2219 107),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3325,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4133,Z986,Z986⟩,(R Z1639 u128 128),Z2380⟩,⟨⟨Z448,Z3689,Z448,Z448⟩,(R u7 Z1130 7),Z1881,(R u121 Z2531 121)⟩,⟨⟨Z622,Z3942,Z622,Z622⟩,(R u27 Z1327 27),Z2064,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4024,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2277,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3102 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,(R Z4051 u100 100),Z849,Z849⟩,Z1526,Z2320⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1032,Z1693,(R u107 Z2419 107)⟩,⟨⟨(R u107 Z507 107),Z3823,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1200,(R u6 Z1924 6),Z2580⟩,⟨⟨(R u70 Z676 70),Z3966,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2135,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3210 u122 122) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z4087,Z884,Z884⟩,Z1562,Z2340⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1065 6),(R Z1741 u100 100),Z2463⟩,⟨⟨Z559,Z3906,Z559,Z559⟩,(R u121 Z1251 121),(R u7 Z1967 7),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z717 71),Z3988,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R Z2169 u122 122),(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z163,(R (R Z3261 u125 125) u128 128),Z163,Z163⟩,⟨(R u51 (R u27 Z916 27) 51),(R Z4108 u100 100),(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1618,Z2365⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,(R u70 Z1103 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z596,Z3926,Z596,Z596⟩,Z1297,(R u71 Z2003 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z772,Z4010,Z772,Z772⟩,Z1468,(R u107 Z2250 107),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3352,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4139,Z995,Z995⟩,(R u1 Z1649 1),Z2385⟩,⟨⟨Z454,Z3697,Z454,Z454⟩,(R u71 Z1144 71),Z1889,Z2547⟩,⟨⟨(R Z632 u69 69),Z3946,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1339 27),(R u57 Z2081 57),Z2759⟩,⟨⟨(R u1 Z806 1),Z4030,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2283,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3173,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z4056,Z860,Z860⟩,Z1531,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1039,Z1701,Z2424⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,Z1210,(R u70 Z1940 70),(R Z2591 u122 122)⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,Z1415,(R (R Z2142 u58 58) u170 170),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3231,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,(R Z4091 u32 32),Z894,Z894⟩,Z1570,Z2345⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),(R Z1745 u100 100),Z2470⟩,⟨⟨Z565,Z3912,Z565,Z565⟩,(R Z1263 u91 91),(R u7 Z1976 7),Z2700⟩,⟨⟨(R u71 Z726 71),(R Z3992 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2204 107),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3270,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4114,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1625,Z2369⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,(R u7 Z1116 7),Z1860,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z604 u5 5),Z3934,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1307,Z2016,Z2736⟩,⟨⟨Z781,Z4014,Z781,Z781⟩,(R Z1478 u125 125),(R u107 Z2256 107),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4145,Z1001,Z1001⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨Z463,Z3742,Z463,Z463⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3952,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u121 Z2096 121),Z2770⟩,⟨⟨(R u65 Z821 65),(R Z4035 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R (R Z2299 u61 61) u173 173),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z4062,Z870,Z870⟩,(R u27 Z1545 27),Z2331⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1048,Z1710,Z2435⟩,⟨⟨Z538,Z3898,Z538,Z538⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R u51 Z2610 51)⟩,⟨⟨(R u7 Z695 7),Z3978,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,Z2156,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3236 u59 59) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,(R Z4097 u32 32),Z898,Z898⟩,(R Z1582 u91 91),Z2356⟩,⟨⟨(R u65 Z396 65),Z3547,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1089 70),(R Z1768 u43 43),Z2479⟩,⟨⟨Z575,(R Z3916 u100 100),Z575,Z575⟩,Z1277,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2215 107),Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4120,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R Z1635 u128 128),Z2376⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,(R u7 Z1124 7),(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z613,Z3938,Z613,Z613⟩,(R Z1318 u122 122),(R u120 Z2040 120),Z2745⟩,⟨⟨Z789,(R Z4019 u32 32),Z789,Z789⟩,Z1486,Z2265,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4151,Z1013,Z1013⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,Z1158,Z1905,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),(R Z3956 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1378 27),(R u121 (R u107 Z2104 107) 121),(R Z2779 u56 56)⟩,⟨⟨(R u65 Z832 65),Z4040,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2303,(R u121 (R u107 Z3037 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3099 u122 122) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z4047,Z845,Z845⟩,Z1522,Z2313⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4165,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),(R u107 Z2415 107)⟩,⟨⟨(R u27 Z486 27),Z3817,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1194,(R u6 Z1920 6),Z2574⟩,⟨⟨(R u70 Z670 70),Z3963,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2122,Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z4082,Z878,Z878⟩,(R u27 Z1552 27),Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1056 u69 69),Z1725,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z554,Z3903,Z554,Z554⟩,(R u57 Z1234 57),Z1958,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3983,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u91 91),(R Z2166 u122 122),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3258 u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z905 51),(R Z4104 u100 100),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1614,Z2361⟩,⟨⟨(R u65 Z408 65),Z3606,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1099 70),Z1806,(R Z2486 u128 128)⟩,⟨⟨Z580,Z3923,Z580,Z580⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z760 u32 32),Z4005,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R u107 Z2220 107),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3327,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z4135,Z988,Z988⟩,Z1640,Z2381⟩,⟨⟨Z450,Z3690,Z450,Z450⟩,(R Z1132 u151 151),Z1883,(R u121 Z2532 121)⟩,⟨⟨Z625,Z3943,Z625,Z625⟩,(R u27 Z1333 27),(R u57 Z2070 57),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z800 1),Z4025,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2278,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3104 u122 122) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z4052,Z854,Z854⟩,Z1528,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1034,Z1695,(R u107 Z2420 107)⟩,⟨⟨(R u107 Z513 107),Z3824,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u120 Z1202 120),(R u6 Z1925 6),Z2583⟩,⟨⟨(R u70 Z677 70),Z3969,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1412,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z4088,Z886,Z886⟩,Z1563,Z2341⟩,⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),(R Z1742 u100 100),Z2465⟩,⟨⟨Z560,Z3907,Z560,Z560⟩,(R u121 Z1252 121),(R u7 Z1968 7),Z2688⟩,⟨⟨(R u71 Z720 71),(R Z3989 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R u107 Z2201 107),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3263 u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z925,(R Z4110 u100 100),Z925,Z925⟩,Z1619,Z2366⟩,⟨⟨Z424,Z3632,Z424,Z424⟩,Z1105,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3929,Z599,Z599⟩,Z1300,(R u71 Z2004 71),Z2730⟩,⟨⟨Z775,Z4011,Z775,Z775⟩,Z1471,(R u107 Z2252 107),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4140,Z998,Z998⟩,(R u1 Z1650 1),Z2386⟩,⟨⟨Z457,Z3701,Z457,Z457⟩,(R u71 Z1146 71),Z1890,Z2548⟩,⟨⟨Z633,Z3947,Z633,Z633⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u57 Z2083 57),Z2760⟩,⟨⟨(R u1 Z808 1),Z4031,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2287,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4058,Z863,Z863⟩,Z1532,(R Z2328 u125 125)⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,Z1041,Z1704,(R u107 Z2425 107)⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,Z1216,(R u70 Z1941 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3975,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z3232 u59 59) u61 61) u191 191),Z88,Z88⟩,⟨Z895,(R Z4093 u32 32),Z895,Z895⟩,Z1575,Z2346⟩,⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1076 6),Z1746,Z2472⟩,⟨⟨Z566,(R Z3913 u32 32),Z566,Z566⟩,Z1269,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u71 Z727 71),Z3993,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2206 107),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3276,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4115,Z951,Z951⟩,Z1627,Z2371⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,(R u7 Z1118 7),Z1863,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z609,Z3935,Z609,Z609⟩,Z1309,Z2022,Z2738⟩,⟨⟨Z784,Z4015,Z784,Z784⟩,(R Z1479 u125 125),(R u107 Z2259 107),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4146,Z1002,Z1002⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z466,Z3746,Z466,Z466⟩,(R u71 Z1153 71),(R Z1901 u69 69),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),(R Z3953 u32 32),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u121 Z2098 121),Z2771⟩,⟨⟨(R u65 Z824 65),(R Z4036 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R (R Z2300 u61 61) u173 173),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,(R Z4077 u32 32),Z872,Z872⟩,(R u27 Z1546 27),Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1051 u69 69),Z1715,Z2437⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3899,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R u51 Z2613 51)⟩,⟨⟨(R u7 Z697 7),Z3979,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,Z2158,Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z4099 u32 32),Z899,Z899⟩,(R Z1583 u91 91),Z2357⟩,⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1091 70),(R u107 Z1783 107),(R Z2482 u128 128)⟩,⟨⟨Z576,Z3917,Z576,Z576⟩,Z1280,(R u71 Z1991 71),Z2710⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,Z1456,(R u107 Z2216 107),Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4121,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R Z1636 u128 128),Z2377⟩,⟨⟨Z442,Z3665,Z442,Z442⟩,(R u7 Z1126 7),(R Z1875 u5 5),(R u121 Z2519 121)⟩,⟨⟨Z616,Z3939,Z616,Z616⟩,(R Z1319 u122 122),(R u120 Z2045 120),(R Z2747 u125 125)⟩,⟨⟨Z790,(R Z4020 u100 100),Z790,Z790⟩,Z1487,Z2268,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,Z4152,Z1017,Z1017⟩,(R u65 Z1675 65),Z2411⟩,⟨⟨Z473,Z3810,Z473,Z473⟩,Z1163,(R u6 Z1912 6),Z2568⟩,⟨⟨(R u70 Z661 70),Z3957,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1379 27),(R u121 (R u107 Z2106 107) 121),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z834 65),Z4041,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2304,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
