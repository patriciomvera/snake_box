import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057856689) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 3506545) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 122060489179290)) (node (node (lf 647175) (lf 2089209) (lf 647175) (lf 647175)) (node (lf 128105521160357) (lf 16107217008) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 7181492323)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 15436226662) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 9076870067985174806694)) (node (node (lf 6241361941) (lf 3375433) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 139650460008506) (lf 846776247694688404) (lf 846776247694688404)) (lf 16174948557) (lf 139104127639757))) (node (node (node (lf 1597603) (lf 16712130791) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 3187075) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 16980353237)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 1876069)) (node (node (lf 118208171532435) (lf 3424553) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914660876304) (lf 116558433779736) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5167996997) (lf 1117024664621449384)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (node (lf 3825639449) (lf 15435874376) (lf 3825639449) (lf 3825639449)) (lf 121510599237829) (lf 62129856929871))) (node (node (node (lf 1122439) (lf 16712016057) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 1105925) (lf 6912598055) (lf 6912598055)) (lf 8523341883) (lf 17114587351)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 15436144742) (lf 4094009387) (lf 4094009387)) (lf 1026932878448541828) (lf 128108474179749)) (node (node (lf 119307280490633) (lf 3391797) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 14631108648) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 3342687) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184553) (lf 125358687682646) (lf 136902151184553) (lf 136902151184553)) (lf 1540282755446358038) (lf 140203907735787))) (node (node (node (lf 368669) (lf 210015244632126) (lf 368669) (lf 368669)) (node (lf 31339370061861) (lf 1572997) (lf 31339370061861) (lf 31339370061861)) (lf 1144019871287591070) (lf 1827025)) (node (node (lf 46732801155093) (lf 3424531) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 12080783412) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 128108608643271)) (node (node (lf 102814874558611) (lf 3195197) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 128654940913716) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 68726792478765)) (node (node (lf 6644080675) (lf 3391851) (lf 6644080675) (lf 6644080675)) (node (lf 103916399648939) (lf 131956697071716) (lf 103916399648939) (lf 103916399648939)) (lf 16711885015) (lf 9372026984762366017710)))) (node (node (node (node (lf 286739) (lf 16175145137) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 3424627) (lf 55528357437477) (lf 55528357437477)) (lf 11658617006051033448476) (lf 1567303803253391388)) (node (node (lf 9961593105864873607174) (lf 2089153) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 16912523388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 7181459491)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 16107315312) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3490121) (lf 12684861595) (lf 12684861595)) (node (lf 3825524759) (lf 1786048) (lf 3825524759) (lf 3825524759)) (lf 5704933395) (lf 132507057823917))) (node (node (node (lf 172037) (lf 16577781975) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 3416479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 139103053717709)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 1572999) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 963857191810515078) (lf 3162411) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751783081) (lf 126454038577176) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 59930565173291)) (node (node (lf 4228112407) (lf 3424599) (lf 4228112407) (lf 4228112407)) (node (lf 8120639513) (lf 16912449608) (lf 8120639513) (lf 8120639513)) (lf 120960776315076) (lf 69826572574799))) (node (node (node (lf 1122313) (lf 2072701) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 1187845) (lf 127005338443943) (lf 127005338443943)) (lf 8523341855) (lf 122610245099679)) (node (node (lf 12013723795) (lf 3195149) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 16107233392) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 7969822190145161576596) (lf 3522869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 106113677910169) (lf 3375461) (lf 106113677910169) (lf 106113677910169)) (node (lf 1116998273120764056) (lf 136353804124246) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 122610110881991) (lf 132507192058063))) (node (node (node (lf 1286289) (lf 17114783983) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 14228168788) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691389105) (lf 14832836769)) (node (node (lf 83418980840616371454885892) (lf 3227925) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719403) (lf 1573009) (lf 3288719403) (lf 3288719403)) (lf 1035941177349128326) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 3277119) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 139650057355316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 68727060930637)) (node (node (lf 87650737709102135901454371) (lf 3244397) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911276699) (lf 128658296356966) (lf 105015911276699) (lf 105015911276699)) (lf 14564368537) (lf 1974385)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187757) (lf 16980353243)) (node (node (lf 1302663) (lf 2072817) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 1187847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 15369789635)) (node (node (lf 47830836387863) (lf 3195173) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 16912621692) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3293515) (lf 14832378013) (lf 14832378013)) (node (lf 4228177943) (lf 16107700336) (lf 4228177943) (lf 4228177943)) (lf 51132995625029) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 25233924152) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 3539325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 69825364418591)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 1603340847750348836)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 138548666662936) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 10805829783) (lf 3178845) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 125358553464916) (lf 66524279021593) (lf 66524279021593)) (lf 120960574849172) (lf 61030076833839))) (node (node (node (lf 79791760605864921497911300) (lf 208915598639164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583082487942) (lf 10201636888) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200686117051) (lf 140202699579551)) (node (node (lf 15944596496403) (lf 3326221) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879686315) (lf 16912539772) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 1269787) (lf 3473719) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 62129722712165)) (node (node (lf 10805813401) (lf 3506533) (lf 10805813401) (lf 10805813401)) (node (lf 33539064487979) (lf 15436824678) (lf 33539064487979) (lf 33539064487979)) (lf 1108007568621101254) (lf 140203773485287))) (node (node (node (lf 1679493) (lf 17114718399) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 1785989) (lf 97318121824421) (lf 97318121824421)) (lf 12953559225) (lf 1777873)) (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 135805726941383)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 110016382146554406048989228)) (node (node (lf 15235063971) (lf 3285391) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844221082) (lf 139653412798566) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610379350219) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335431) (lf 2023603) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 3449251) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 121510733455517)) (node (node (lf 1695903) (lf 16712081601) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 10201653272) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 15504007331)) (node (node (lf 5838725143) (lf 3227943) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 98966247473176) (lf 62125695688745) (lf 62125695688745)) (lf 981897982156300482) (lf 9150666052579048063144)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149973103722518) (lf 14227767368) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1531274456545771588) (lf 9298240007367613317292))) (node (node (node (lf 73735) (lf 16712130793) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 3441023) (lf 3154452519) (lf 3154452519)) (lf 9298023808193998979228) (lf 14967070927)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 1785991) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 130307497681093)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 12886278184) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906480331) (lf 131407546245291)) (node (node (lf 14966579355) (lf 3162463) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 136353669906516) (lf 101716973658265) (lf 101716973658265)) (lf 52232641470487) (lf 69826438291503))) (node (node (node (lf 368657) (lf 139104060407996) (lf 368657) (lf 368657)) (node (lf 31338833174565) (lf 12080685108) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866527) (lf 14967087265)) (node (node (lf 46731190509587) (lf 3260687) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 10201735192) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 1612345298024710182)) (node (node (lf 1270031589472165906) (lf 3391803) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (lf 7449731143) (lf 68726792478821)) (node (node (lf 1335331) (lf 3424615) (lf 1335331) (lf 1335331)) (node (lf 11584825526706189451290) (lf 16913219708) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1108007568553853078) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 1148553160883421374) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 15436128358) (lf 128105521160359) (lf 128105521160359)) (lf 12953460897) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 1786001) (lf 7449468967) (lf 7449468967)) (lf 1477220814650114056) (lf 9076870068535266394278)) (node (node (lf 2214830101) (lf 3162439) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 128655343566906) (lf 103915996881045) (lf 103915996881045)) (lf 12396576851988690042896) (lf 132507057873069)) (node (node (lf 12013887651) (lf 3408241) (lf 12013887651) (lf 12013887651)) (node (lf 1548349) (lf 139653681234026) (lf 1548349) (lf 1548349)) (lf 122060556427466) (lf 16175194349))))) (node (node (node (node (node (lf 286725) (lf 16175177937) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 3539313) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860061) (lf 139654620758136) (lf 68723570860061) (lf 68723570860061)) (lf 1810525)) (node (node (lf 385055) (lf 17114800321) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 16643981317) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 6913024067)) (node (node (lf 7822230218758660702340) (lf 3277083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 15704342545) (lf 12819243183) (lf 12819243183)) (lf 1486246156383649867) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3408201) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 1572936) (lf 846777897163456660) (lf 846777897163456660)) (lf 1080978823360118928) (lf 139104127639725))) (node (node (node (lf 873787397950718084) (lf 16712130775) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 14832803997)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 59930162520133)) (node (node (lf 711652314142883974) (lf 3457321) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97318524526761) (lf 117657945423896) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 1925227)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (node (lf 8120639541) (lf 15704342600) (lf 8120639541) (lf 8120639541)) (lf 121510599237781) (lf 69826572574823))) (node (node (node (lf 1237127) (lf 16711884985) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1089543) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705583) (lf 14967038111)) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 15704342535) (lf 7315234859) (lf 7315234859)) (lf 1026937276495052932) (lf 130307497435301)) (node (node (lf 119309428007061) (lf 3424565) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 125355600674856) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 129207851638955)) (node (node (lf 1297054836638056464) (lf 3514795) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 136902151184537) (lf 126458199326806) (lf 136902151184537) (lf 136902151184537)) (lf 1540278906820018198) (lf 132507192090831))) (node (node (node (lf 630813) (lf 210015244501054) (lf 630813) (lf 630813)) (node (lf 26940786647049) (lf 589829) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196232862) (lf 1826977)) (node (node (lf 46732801187861) (lf 3490067) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 12482723857) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 128108608643239)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 131953475846196) (lf 33538930286629) (lf 33538930286629)) (lf 16040730831) (lf 68727060930661)) (node (node (lf 2886000675) (lf 3441003) (lf 2886000675) (lf 2886000675)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (lf 14564384921) (lf 8855513644349823500462)))) (node (node (node (node (lf 548883) (lf 132506789224625) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 3473779) (lf 55528894308389) (lf 55528894308389)) (lf 11658900734477227884572) (lf 1567320846287601692)) (node (node (lf 1302673) (lf 16980582641) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 17046683653) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 106993846205060452603936802)) (node (node (lf 1677910035) (lf 3359011) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 16643981329) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 4228276263) (lf 15302393956) (lf 4228276263) (lf 4228276263)) (lf 5839151171) (lf 139104127590605))) (node (node (node (lf 303109) (lf 1144050661371723990) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 3441021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 139103053717661)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 589831) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 1603340847750594628)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 128653061865496) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 61030076801067)) (node (node (lf 6375596055) (lf 3473751) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 17046683720) (lf 31339638497305) (lf 31339638497305)) (lf 990910679573102740) (lf 69826572574767))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 1089553) (lf 127005338427555) (lf 127005338427555)) (lf 11732696719070832476190) (lf 140202699612367)) (node (node (lf 12013756563) (lf 3244301) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 16643981319) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 1062975421309026468)) (node (node (lf 7969822186296669536392) (lf 3359031) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417811) (lf 136350717116456) (lf 417811) (lf 417811)) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 10805829785) (lf 3391845) (lf 10805829785) (lf 10805829785)) (node (lf 1116998273120665752) (lf 138552827412566) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 135804653084887) (lf 132507192058031))) (node (node (node (lf 1417361) (lf 17114783967) (lf 1417361) (lf 1417361)) (node (lf 10920724715757726105608) (lf 14362001413) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953575609) (lf 1810641)) (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 589841) (lf 3288719399) (lf 3288719399)) (lf 1035945575865442438) (lf 135805324288199)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 12886425658) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 68727060930605)) (node (node (lf 11208532131) (lf 3309933) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 136903762026649) (lf 62129856946257)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 3375481) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557187741) (lf 14832853149)) (node (node (lf 1433735) (lf 16980517057) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 15369789603)) (node (node (lf 5838675991) (lf 3227941) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 17046683665) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820838) (lf 16644571256) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 51132995624981) (lf 8855504637150434525356))) (node (node (node (lf 1351813) (lf 25233924152) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 1576312102153994270)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 14362001415) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 130307766132963)) (node (node (lf 10330428900450345582600) (lf 3359023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607917) (lf 139648178307096) (lf 132504104607917) (lf 132504104607917)) (lf 14027432139) (lf 13355929156955920744490)) (node (node (lf 12819112095) (lf 3195229) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 126458065109076) (lf 106115288703145) (lf 106115288703145)) (lf 990910679573102740) (lf 69826438324303))) (node (node (node (lf 684626317392527492) (lf 1711436585126035516) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 11274616837) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200686117039) (lf 9371950412022486253726)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 17046683655) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 32437539397651) (lf 3506487) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170915) (lf 12886376500) (lf 12148170915) (lf 12148170915)) (lf 6375989323) (lf 68727060930667)) (node (node (lf 12953329821) (lf 3539301) (lf 12953329821) (lf 12953329821)) (node (lf 11584834534455804051498) (lf 15705260138) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 999917878962077846) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 140204310388927) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 15301640197) (lf 128104447402149) (lf 128104447402149)) (lf 12953559217) (lf 1777825)) (node (node (lf 117108525670547) (lf 3375385) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 14362001425) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154308) (lf 131407143297191)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (node (lf 103915996995733) (lf 14631256122) (lf 103915996995733) (lf 103915996995733)) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 11476983971) (lf 3309935) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610379350171) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597575) (lf 1859763) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 3473785) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 139103053766861)) (node (node (lf 1695919) (lf 2040001) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 11274616839) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1017924579749298371) (lf 15772442819)) (node (node (lf 84023517438318590189256710) (lf 3309863) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 102264782405656) (lf 62125695672361) (lf 62125695672361)) (lf 1053955576194228418) (lf 1080992019110461608)) (node (node (lf 1302559) (lf 3375445) (lf 1302559) (lf 1302559)) (node (lf 1396149972701069334) (lf 14362001480) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1531274456545771540) (lf 1957999))) (node (node (node (lf 188423) (lf 136905775456473) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3473791) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 17114587355)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 15301640199) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 125909316706469)) (node (node (lf 101715631349911) (lf 3244337) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827363070096) (lf 11274879016) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14027432133) (lf 130307900137643)) (node (node (lf 12819095703) (lf 3211615) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 47834326425623) (lf 110620845065368920025317422))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299262110) (lf 14967054545)) (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 11274616849) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 1612349146650951718)) (node (node (lf 1270046982769180699) (lf 3440955) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 837768498751226002) (lf 14631206964) (lf 837768498751226002) (lf 837768498751226002)) (lf 7449862223) (lf 59930565189709)) (node (node (lf 2617548835) (lf 3457383) (lf 2617548835) (lf 2617548835)) (node (lf 11584834533905444192282) (lf 17047437438) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14564384981) (lf 140203773452495))) (node (node (node (lf 253969) (lf 17114833137) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 15704342533) (lf 128104447402121) (lf 128104447402121)) (lf 7121298999747529801888) (lf 7181475939)) (node (node (lf 117110136316053) (lf 3522841) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154248) (lf 8781695141208057757862)) (node (node (lf 4093911069) (lf 3211591) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571364) (lf 131953878499386) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396716465226540220432) (lf 139104127639781)) (node (node (lf 8338730055520019054755) (lf 3441009) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (lf 122060556427418) (lf 16175194345))))) (node (node (node (node (node (lf 548869) (lf 16175177905) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 3359091) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (lf 68725718556749)) (node (node (lf 647199) (lf 2089201) (lf 647199) (lf 647199)) (node (lf 128104984289417) (lf 16644087928) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 15704662122) (lf 16040468655) (lf 16040468655)) (lf 113813212455107) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3424585) (lf 10805813403) (lf 10805813403)) (node (lf 4228325415) (lf 14228652116) (lf 4228325415) (lf 4228325415)) (lf 5839167571) (lf 139104396091621))) (node (node (node (lf 1089541) (lf 17114783975) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 16980353229)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 59930162520101)) (node (node (lf 963853893275631750) (lf 3506473) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751783085) (lf 14630977560) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 61030211084387)) (node (node (lf 4228112411) (lf 3359063) (lf 4228112411) (lf 4228112411)) (node (lf 3825541145) (lf 16107044936) (lf 3825541145) (lf 3825541145)) (lf 119311307415701) (lf 62129856897103))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 1106053) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 122610245099727)) (node (node (lf 12013707411) (lf 3227913) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 15704580202) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 6789122479188201341064) (lf 3473717) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 126455112319016) (lf 3557187603) (lf 3557187603)) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 106113677910173) (lf 3195235) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755446259734) (lf 132507192090799))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 31338833158153) (lf 1089608) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421881) (lf 14832836817)) (node (node (lf 83417800140907063963435012) (lf 3522835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 12483436602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 135805726957799)) (node (node (lf 120409073885339) (lf 3309885) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (lf 13893198023) (lf 62129722662989)) (node (node (lf 6644097059) (lf 3457387) (lf 6644097059) (lf 6644097059)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 136903762043033) (lf 9372026984762365821102)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 3506547) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 14832853205)) (node (node (lf 1433745) (lf 2072825) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 17046741118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570650179) (lf 15504023779)) (node (node (lf 47830433718291) (lf 3522851) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 16644186232) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 4228276247) (lf 15436611686) (lf 4228276247) (lf 4228276247)) (lf 5839151123) (lf 139104127590573))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 3473789) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 1826911)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 1105992) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 1603340847750594596)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607919) (lf 131951596797976) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 6375858207) (lf 3490135) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 117661971955796) (lf 66524279119913) (lf 66524279119913)) (lf 120960776315028) (lf 69826438324327))) (node (node (node (lf 79790579942186610048679940) (lf 208915598770268) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 783718705347707014) (lf 1187973) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405487) (lf 140202699612319)) (node (node (lf 801725406134829203) (lf 3260685) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234853) (lf 16644104312) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3408183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 138549740404776) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 12953329823) (lf 3424613) (lf 12953329823) (lf 12953329823)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 119311441649815) (lf 140203907735759))) (node (node (node (lf 1679505) (lf 17114783935) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145800) (lf 14362386518) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12953575601) (lf 14832771233)) (node (node (lf 99516071190675) (lf 3211543) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 1187912) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 135805324288167)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 12482838586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 68726792429645)) (node (node (lf 11476967587) (lf 3342701) (lf 11476967587) (lf 11476967587)) (node (lf 102816351084699) (lf 136354877866086) (lf 102816351084699) (lf 102816351084699)) (lf 16711884953) (lf 1657386792662171728)))) (node (node (node (node (lf 1597573) (lf 203416228479026) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 3408249) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 121510733455565)) (node (node (lf 1695879) (lf 2072769) (lf 1695879) (lf 1695879)) (node (lf 32438747488291) (lf 1187975) (lf 32438747488291) (lf 32438747488291)) (lf 15235326147) (lf 15772475619)) (node (node (lf 2080563219) (lf 3309861) (lf 2080563219) (lf 2080563219)) (node (lf 1450033) (lf 17046839422) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 1396149973103820822) (lf 16913006716) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 46734814781461) (lf 9298240007368015970476))) (node (node (node (lf 1613957) (lf 25233924152) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 3383707) (lf 2751782947) (lf 2751782947)) (lf 9298023808194401632412) (lf 1576329145188204574)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 14362402902) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 128108474425541)) (node (node (lf 88520954929301) (lf 3522863) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 98967321215016) (lf 132504104607913) (lf 132504104607913)) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703129) (lf 128657088397396) (lf 106115288703129) (lf 106115288703129)) (lf 1761367) (lf 69826438324271))) (node (node (node (lf 756683911430455428) (lf 16980484285) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 11275378728) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 14967087313)) (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 17046757502) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 1612349146651181126)) (node (node (lf 32437673615379) (lf 3522871) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148170899) (lf 12080185396) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 62129722712141)) (node (node (lf 12953329817) (lf 3359079) (lf 12953329817) (lf 12953329817)) (node (lf 11584834534455804051482) (lf 16107913328) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1108007568621101206) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 140204310257855) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 15301910628) (lf 97318121824393) (lf 97318121824393)) (lf 12953559201) (lf 999920078052524192)) (node (node (lf 117110136283283) (lf 3408153) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 14362484822) (lf 7449468971) (lf 7449468971)) (lf 12101424440460528091144) (lf 135805189808295)) (node (node (lf 4093878299) (lf 3293509) (lf 4093878299) (lf 4093878299)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (lf 62127843434569) (lf 132507057873125)) (node (node (lf 12013854883) (lf 3342703) (lf 12013854883) (lf 12013854883)) (node (lf 846779546229620890) (lf 136355146301546) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510733373595) (lf 1657386792661942320)))) (node (node (node (node (lf 1335443) (lf 16510632114) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 3506553) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 1974465) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 11275395112) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 15772442787)) (node (node (lf 118207768879251) (lf 3375401) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 12886147096) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1679437) (lf 1117020816129425576)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 1785928) (lf 1515577) (lf 1515577)) (lf 1531270608053633044) (lf 62129856929895))) (node (node (node (lf 319495) (lf 136905775456441) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 3539327) (lf 6912548903) (lf 6912548903)) (lf 4228341807) (lf 14967070879)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 15301927012) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 88520954912905) (lf 3309873) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (lf 15906513101) (lf 131407411962059)) (node (node (lf 14966579351) (lf 3277151) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 52232641372183) (lf 110621361574202983892762670))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 31339370061863) (lf 12483338298) (lf 31339370061863) (lf 31339370061863)) (lf 1144019871287689390) (lf 1827033)) (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 11275477032) (lf 15906250925) (lf 15906250925)) (lf 98531217821735768159698950) (lf 13208364209366475784230)) (node (node (lf 102815008792731) (lf 3522875) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 59930565189677)) (node (node (lf 2885984291) (lf 3539303) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559987) (lf 126459138850916) (lf 105016045559987) (lf 105016045559987)) (lf 136903762043093) (lf 140203773452463))) (node (node (node (lf 385041) (lf 2089213) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 15704563818) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169894) (lf 15302008932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142137864) (lf 9076843046387410583718)) (node (node (lf 6241394717) (lf 3227975) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 136351925076026) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448525) (lf 130307900350669)) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (lf 999920078253801626) (lf 132507192074417))))) (node (node (node (node (node (lf 286727) (lf 16175145169) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 68725718556701)) (node (node (lf 647215) (lf 17114734785) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 3211553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 16107044881) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3457353) (lf 10537361557) (lf 10537361557)) (node (lf 4228325399) (lf 14362869846) (lf 4228325399) (lf 4228325399)) (lf 5704933443) (lf 132507057823949))) (node (node (node (lf 73733) (lf 17114783959) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 16980353181)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 1572871) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 55531981545509)) (node (node (lf 963857191877664902) (lf 3522857) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030849709) (lf 125354526933016) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 61030211084331)) (node (node (lf 6375596059) (lf 3408215) (lf 6375596059) (lf 6375596059)) (node (lf 8120639529) (lf 16643981384) (lf 8120639529) (lf 8120639529)) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 1630343) (lf 1121531562716496056) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 139269) (lf 127004935774371) (lf 127004935774371)) (lf 8523341871) (lf 140202699612375)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 16107044871) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839556) (lf 1062977070778040484)) (node (node (lf 7969714099905612644488) (lf 3506485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483379) (lf 128654135607336) (lf 483379) (lf 483379)) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 10805829789) (lf 3228003) (lf 10805829789) (lf 10805829789)) (node (lf 1116998273120764072) (lf 131955757547606) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 12617996332616565440534) (lf 140203907735783))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145828) (lf 14227767301) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12953575613) (lf 1810649)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 1572881) (lf 1433647) (lf 1433647)) (lf 963883583311200390) (lf 131407277777095)) (node (node (lf 102815008776339) (lf 3162431) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 138550545711156) (lf 33538661720085) (lf 33538661720085)) (lf 14966972619) (lf 62129722662957)) (node (node (lf 6644129827) (lf 3178861) (lf 6644129827) (lf 6644129827)) (node (lf 105015911276715) (lf 139653278580836) (lf 105015911276715) (lf 105015911276715)) (lf 16711885013) (lf 9372026984762097385646)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 3539315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187765) (lf 14832853197)) (node (node (lf 1695889) (lf 16980582593) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 139271) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 15772459235)) (node (node (lf 2080579607) (lf 3178789) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 16912449553) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (node (lf 3422871575) (lf 15705047146) (lf 3422871575) (lf 3422871575)) (lf 1744981) (lf 9298240007368016167116))) (node (node (node (lf 1122437) (lf 3080313) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 3506557) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 69825364418639)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 14227767303) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 1603336999258325028)) (node (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766697) (lf 136349643374616) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 10805829787) (lf 3539287) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 14631469140) (lf 66524279119897) (lf 66524279119897)) (lf 118761551593620) (lf 61030076833871))) (node (node (node (lf 79791760533807327459983364) (lf 208915598770236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 10200743941) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691405471) (lf 140202699579599)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 16912449543) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 1892455)) (node (node (lf 7969822190145161560200) (lf 3424567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 139649252048936) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 1941613)) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638710399019) (lf 15302606948) (lf 34638710399019) (lf 34638710399019)) (lf 122609976533143) (lf 140203907735727))) (node (node (node (lf 1417349) (lf 17114718431) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218129416) (lf 1785861) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12953575585) (lf 1810593)) (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 3457347) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 68726792429613)) (node (node (lf 12013838499) (lf 3162479) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221098) (lf 138553901154406) (lf 855787295844221098) (lf 855787295844221098)) (lf 1117012018962530456) (lf 1657386792662171696)))) (node (node (node (node (lf 1204359) (lf 2023651) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 3424633) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 139103053766869)) (node (node (lf 1433759) (lf 2040049) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 10200743943) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 15504007363)) (node (node (lf 5838659603) (lf 3162407) (lf 5838659603) (lf 5838659603)) (node (lf 62125695688749) (lf 92369177608216) (lf 62125695688749) (lf 62125695688749)) (lf 129207314768067) (lf 1117024664621465828)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 1396146674166186006) (lf 17047224446) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 51132995510293) (lf 9298226494919463764140))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3408255) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 14967070935)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 1785863) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 84122774184073) (lf 3178801) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 102265856147496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3342685) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (lf 52232641470535) (lf 69826438291535))) (node (node (node (lf 237585) (lf 16980353213) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 12080021509) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 1827037)) (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 10200743953) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 1612349146651181094)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 116560312827956) (lf 12550824099) (lf 12550824099)) (lf 6375989319) (lf 62129722712109)) (node (node (lf 7084274890716363292816) (lf 3408231) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455803985946) (lf 16644784248) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1108004270018969750) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 140203773386943) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 15435874309) (lf 128104984289447) (lf 128104984289447)) (lf 12953526433) (lf 1859683)) (node (node (lf 99516339658901) (lf 3424537) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 1785873) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 9076870068535266394310)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 15235080355) (lf 3375473) (lf 15235080355) (lf 15235080355)) (node (lf 855786745484361882) (lf 138554169589866) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610245001371) (lf 1657386792527724592)))) (node (node (node (node (lf 1597587) (lf 17114800375) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 3539321) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 14832804045)) (node (node (lf 1187857) (lf 1144052860462170304) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 42336097181763) (lf 8634112179769926238370)) (node (node (lf 118208171548823) (lf 3408169) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795126800) (lf 10201137176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448843) (lf 1117024664621465768)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 15301640264) (lf 3825639465) (lf 3825639465)) (lf 1531274456545656852) (lf 69826572574827))) (node (node (node (lf 581639) (lf 16712016089) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 57349) (lf 6912532515) (lf 6912532515)) (lf 4228341791) (lf 14967038159)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 15435874311) (lf 3020251173) (lf 3020251173)) (lf 954875284410613892) (lf 130307766132901)) (node (node (lf 101715631349909) (lf 3375413) (lf 101715631349909) (lf 101715631349909)) (node (lf 434227) (lf 117659019165736) (lf 434227) (lf 434227)) (lf 14832738501) (lf 131407411962027)) (node (node (lf 14966841503) (lf 3318163) (lf 14966841503) (lf 14966841503)) (node (lf 106115288604825) (lf 14631485526) (lf 106115288604825) (lf 106115288604825)) (lf 1540282755446358086) (lf 132507192090855))) (node (node (node (lf 630789) (lf 210015244632158) (lf 630789) (lf 630789)) (node (lf 26940786663433) (lf 1572869) (lf 26940786663433) (lf 26940786663433)) (lf 1144019871287689374) (lf 14967054497)) (node (node (lf 46731190542357) (lf 3358995) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 131407277777123)) (node (node (lf 120407194837147) (lf 3178813) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 126455917625396) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 68726792478797)) (node (node (lf 3422855203) (lf 3359083) (lf 3422855203) (lf 3422855203)) (node (lf 105016045559963) (lf 128658162139236) (lf 105016045559963) (lf 105016045559963)) (lf 119311441764505) (lf 9372026984762366017742))) (node (node (node (lf 647185) (lf 17114833089) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3195163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 15435874321) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 9076870068535266164902)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 138550948364346) (lf 828761849185206420) (lf 828761849185206420)) (lf 16174948559) (lf 130307900350637)) (node (node (lf 24741763391523) (lf 3482023) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723570860085) (lf 139654083887216) (lf 68723570860085) (lf 68723570860085)) (lf 120960977551514) (lf 16175177961))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa46b64dc798ee20ba6b8c3a31ae136fe6df8a669b8b0cbc1484dc3848a0a326dfcdbf1a2936ce02e8a4f0bc636440848db30bad37062ce8dbf933a36f645a8dbb942a20ba6d9ca63099236ca6dcc8631b6f28e46dacd2d105d36ce01680271171261e4ff89869b630e8c52b4daf99ba20ba45cc4f9130e22e450d882e9b5b1f2437b41919b2206446d5cd7114ad36a63a786c49b4f1e6c69f4da5892216a26d1c2330e013686331814c9b3f132438041918322364402e8a4f1b3e20cc50a88b5133a34542f48a669b3f017452785e314d536764198d1519cb33a450a41919b3a364402e8a4f0212292452080251066285445a899d144e339468a8a6701f6052c0a480550b5e16b4301853f032201e4110838307f210ac4288a8699cb04246728a6a9b3b017452783b514bd366e674859e9b3322fc4d285be9b2f0c1c1294d95909a364e66c8a249b2335bc5414d8f916a25046544d8d9452247a6c5ccaf0b7d26a650c89a89b1328d44d24d87994a27224b4c8d913e225a26c2c8171b07089438886c692c3288c4b04d818d0235fe26986d49afb1a3c40e4d71805600a419f8cee9a9f0894388868f0eea1b1a6a2c54d1a8926e651089b89a930d4462a405d94be01744448a8a947f0d44207837a80bb009c0148d7115060ea44198a1d117623e40998a1b1172261c50988bf1466297c087805d148e00b451f81c3113a241453f88a311a63524430885f088e02242ab854d1a9d35265238a3f1a9123761d9833508f522ce04488b311b922b646c88ad137a18ca6b8c1131ae135ee1ff83d49af3206c3a34d7782da18026baca771abe29ca6b8ca6b0bc235c26b9c8130b3935c65358109104633926b7c89b14bd35b619f836c9ad7106c42c4d6982da0fda493c78700f122f645e89269acf1edc42f4921943224826b2ccd91391358e4e78ca29ac310941bd4d5f805a00ac6644d5d9822250a6adc7a31ab319e436a4d578cf21b626aacd1514cd354e33c87a30dad354669d891e9a9f13d45314d4d9a8223d26a5c30d013935263d487ab0111314e6298a329a8f23e445d8a1d106535162a7885e9a87257c2054d419452250269fccbf10bd34f631b85d49a7728a44e54d39826634de50e8d35938623e264dc823193532b665688609a670fe41f84d31867a0fc2697c7ad0db934b645b8a1691fb288447e4d2b916e285c4184d29837e1182693c8630ab62182692c35107e123fe51188fe9a471d8c6504d219066347e66d88629a3b16fc2ac885e9a371ea442f4d19917e28cc4314d1786f21b2a68ac02d0052343a689ca1b18de1b5a688c4bd00f1343e2c2859c924722e44914d0d8c8a342e28a86009a1312dc2d44d078f1a01e2320c8270c81341650a8d039452289a48ec94b117e2472680c8b513ad33fe31685d48c83176c32085d499fb32dc1354cc5998a248a48ec91d04d533ee32485d899f332ac1b44cf78c1a17ea4a4c8bd129133ce679899c99eb22fc519886099e722d4678ca151065109e213807899df20d450a8a2912820db2676c8bb1345273e2ce89a1939e27fc4d04ceb9346251e4e1894699d328a44ce4ce78776211a4a2cc5f128933962ea863714dd338e31085a899c31e8c66fc83719bb218466dca1319b328d45194cd78ec629ca66ac6d519a732945094cd198ee20d2667ca17143227ea666c6470bb1332e26886d4999319e43574cc7930e33164ff8a1a997f32fc5194cc394222462660c3d312af22fc4ab4cb7996e248a65fc8bf197b284c41a4cbb868232e6015802906d932c60448cb111a9262645d8988996f22e465aca1b106d32ce26b85bf0ab61b52658c8a711fe0562657c9a9195b286451c497d942225f2655c83518eb31d44a0492f93e224ba654c34107fe0da2653c6830b162052652ca3513a9328e25786ae994319e43564c9f8ed21dac0334c9d897a16941c08423084201e264dc5dd0ba932661748298992f1b2436385410f1201e264ac6c90d8e150425f4c858ada3212649c7dd0ada0272648c2af0e99323e33d87510e5d3236123870d0df9322e3df874c9913208440e4c878cf61d6439649df946a277a642c3110139320e0b2816d02d6320c01182a3055201e4283809c990705940b5850b0a2201e414f809c990314e416b807898ff14e42ff4c7d87c617ea63dc699103931e6349881c98ef272c63aca29142931ce08c811718d931c64a88c6f93fe276a636c23f0482306660c800e98d70da4634c1fd0d95319e41384590ca221e2632c3f1037e17ea631c16d0bf5318650d86ab18bf22e44e74c5d82260e5262dc23d072531662a1874498af209462ac6951039314e45f899a98a31b2c3628713045130e6007820d1871186e30d8078989f107c6124c4d86ae0d640114c4b8e8e1d34171853900f1312618681fa988f2354622c0671887229c4644c418f3a1b5a61fc8a1001d30f634d85170e9530ee0078c3980ce228461bca21118d30d641a83931867284c618ca351295309e61388d2985f2694616c8bf1857284c4174c299316309e5108994984b1e0c3c0807898471454610c64b0bf1307e1a8840f07e1307622088609837144424d4c198112229451188d4982f229c60ac8d50111304e4268c11916e28aa607ca05146a284a606c49509261d12605c2250d9130266038c09074e089459c4c09873a0dec603c3a316a5) (ReplayFast.packedGroup 6 0x226c5864c1182262b624cec23d0dad22ee12b87ee915f30444e645a39b7a168a453c4d30db1228e3d686d68b472c1433d89cb144e229c56e820b15c2267465685a307f20ddc574842516221d643558e3d10a5168e4538add195a082c57085a31c7e2b622d1ce27161a168c4538add195a0e7441a8a1d117623e450988bf129626742c7820b15c2080c50381fd160a19ec5488a491c760e0419e88af0b1616340898397001e383c12d88a10262228c0bc8e189c77389c58685a3114e2b74656839d106a287445d88f9019e044c7074e35895a1aaa716c4a3099613e2715c58b187d383e1ce812f00962bb2656c99d1c4e2c342d185b5114e2b741058ae103fa383c56c83b1106a284c50e88bf1176252c47c8cad06f60e0c19e80cf02260e5c12d812e995b0fe44538add04162b845138e351959383e05580a901162a5407d837f028a0d540944cad9c562c124cec5a3114e2b741058ae1140e272c0fe8b050cf62bc42c288af133a38ec1bd499d960a267450388a715ba0824101820b15c2168c4e58af10cf6161445781fd011e01b40348a4d1c1e2c446568ad91c5a180c72083810202007c061851b0bfe2be2716c75b1c5a166c2548e049c832c144e588a715ba082c5708e3b9c1e38d45884e0f95e219ec7074cad828632b41c045a3914e2b741058ae115ea168c71d8e3f876a2ba271dc9cb160a19ec71f8af11c762c44707c7591c1d38ee4e58e27114e2b74105820904062bd42d18e3f15e22b844ce8ad9160a1a8457684af1c5a180c71d806d00d621641e588930f2538fe2ed8af49c7b180c24e85b09c7710941e54e39847a1b622d1c9cb160a19ec2d18b110eb2176c5768e0b15e1168e2d185e315b138de2c385891875387641a8c330729168e4538add04162b840fe86a11c6e38d4036806b0706168c42c8e1d0f2538de095820b15c207f47178e35884a2ba2719c35306aa008a3adc67b0eb612c43554e3184c604ca717c069149a0dec1c18355020138b633d86ab0b3e16643ad8e2e9c4f272c582867b1c4e38b2717c5871c0923ce4a58a3511e538b635587590ea22c444458b089c572c4470dc759109d38165488a49013e035406f8c3a995b106c5728347102922be19e8814914f07f405680a9114e2c044578b0d0e1a0a441e08ae8988f0e4c656894e915f22bc5828ae9139630dc584867b0d561d644498b10986f19ec45bc7510d5522be4538b051c3622bc58448a594462292458cc47011122be4178a1d117623e450b88b713f6284c45f89a512961aa412a89e1139619ec5488a4915da382c25684a315e217a42ed8ad915ea0ea408988af072e204c19f85c31c0a13b416287f6915f044c5488a49013e076c45785c309da13bc3fb87ed025e04c416282ef02f2090c0338c37122d22be5488a49102616341ca800f05ee22bc12188b11235386e0fe88a7160202b4054870b05160a44119839d106e284c45f894b1c3638a62578aec9c47044c2e14e1d91262ba2702c1df068e0d2c107890f11462284494800f09021cb470287329c372bc41ce85e90bb62b6457a8113072e0cfc70e4e1991ce03a24bac113072d229e582867b1c362c243a8879d04aa272c0fe8a91149202b4054809f0d56389c586882f1426285c50e88bf116e22ec4ea89fb11f21b5c36a87ed0fde08cc0ed847f0a4e13b42a582c5050e388c1ce8ae1041e0ee44878911122a2b6445188a71162386445088c312ea003c02884b301aa04ba713caed095e179c5784e2384aa26744a08a91149202b4054809f105e284c50b88bf116e27544fd86d70daa1fb43f7823308fe149c2768287073a388c45388a5119225c4007806709660d1406c858906d6060c2cd4e2385d6027c49c831c9c430cfc1ca4e1b83fa2c1433d8e2310862c344178a13117e27545198e1b15c208141068e21162a1eb44f08a91013e1b5c36a8aed099a134442f886105ee06b404488d5114e24ac4c684410532389639a872f0a4a140270dcb051c36388e33d80ad01520a1c1488233107e2c344178a13117e275436b87ad162a38864438ae89c3f03741b54d0f81c2343a616cc2d13a938765708e1b87662ba270cca911492027c085810f18d9385e3088af89c2b18b42fd4e13918e019a708c3a31065383e7058aec9c1b37d44284c139826285a705c4af0d5538262578dc70d55305e60b88c89c0f0ebc4194e0585ea0a62701c9cf0d55380631d8af8987f228c61f4dff8c6e2be26fec4d30b7d37ee609899e9bf320bc0708df7943a33b42cd4df59a5628aa6f9c0e106d537c63558def982627326f6c7531bd721346f4cdbd144d379e04487bb11b626fc4f94c29985214024c5ca21131510ce2498535098910c62198073086137964288de3944a378645f8a331839377e0648122884f10a42134ddd8a7a14ec3624ddb8f96092c37c4dad89ca36b26ecc53f097d375e2f08bc09bab14fc2624dd38d1a1b226e8c3ab1b9f012c099461b8c3a186a6d9c4df093535561df81d5029906466c88d5514a60e9c0c84db1884a0df26c6cd8d128136ae2ef85d69aab35546c88db11b6629ac6d58a5e9b9b03ec2f481489b57364402e8a4f105e285445a899d1a2a299c2f48dcc9aab36446d58d911b6629ac02e8a4f14be367453385e91b2220dc50a88b5133a35546e6c05d149e0ee408480fb1b9707540a44dc98056)) (q (ReplayFast.packedGroup 6 0xd6440e4f978ea22ed27c9c79b10ba3e4a7cac0c3030e04127c9c5c509921bea7c8c54f0fed3e3e0fa81f307dd3e3615983ee9f173a7c3f74f899b26213a7c3ca29144e213a7c2c2d307dd3e0e3e888789f03198c23d4f71874620c450d89ff13b61e8c7bf8a17143228e44fe8a151452250419f88610892111c7b84f7f847e1a1436b49698f4a1e9c044896908953df63d6885e9ef7143c2fc4c27984e02227bbcb21075220c450d89ff13b627f450a8a2913962ec433c8af114d21e8c6a982331ef60c5419784730fde1d3c3b18f7717753dee5d8828903fa1ab43b18f79912a2eea7bbc8590c362eba7bac2af07dd3dce1a883ee9ee31e8c3f787f50ed6351404488d5144623244888c9f042203741b64f6f83fa0da27b6c823108d3bc61128a3e836306c423a8ef09907320c2fc4eef86b23bba7b5c64710f13da63018ec09ecf3d9c36a4e9d87f2213a4eace9d13a93d9e40785c29ecb28e442f4f638fde3d864278d0313f13d7e1fb83ef0312312a7aec39d07462d5c207847a9eb71d3c3fb492793aa252c36b86db102216f41cb47918f12249a3c7c78f00ee1e424bcca2112f13d6635686b10cfa12ca7abc34708820f5222fc07500e61e4a22ec45f012e11727aac4d3105e39742e24f5388923d4631888629e9f3a8460e4f4d90223c344304f4b89ce157c2b6880c8c4f18ac31480788c4b189431380789e93152c2df4f4780ea01dc2174f458ea61fb27a1c83119a61b627a0c37f06f6064c0804c95992a00d43644f3f940e205279ec2190d8d31c611e8c710da9352e0228d4a9e772ae404e4f398bba16b279bc1bb0bb13cd633c867b17d13cce51088d29e63124c28d4d878daa361c3554e65902a39942df4f2f806200d42d84f2d9e362c3457e8e1715f2180c3068af10b0a38a24f7ca2113dd38a67148ce49e570d041b44c7198e20e4a794c75910993ade33c8eb69e4f08f436d4f238ec63c8a4cfca19133d3c961f6881c9e4712bc6fdcdfb0b3122d63f688b513f13c862de84fa9e3f28644e648f7943223da786cf0d1475385e70b8f1d961a3c6e44d8ae8917f1d8c45f8d5a9e3328ac4c2ca191309385e70b8af49e2f1a043d6899c9e2b253c1ca4e179c2e3c4e5848f11913a2ba2787c0f506f925564b689549e1b31bc36a4e19803e031c70c47438e860fda785c7a30f3e2c0434a8b049e1308941434f07811601a4782c0cb02dd3c0e070859e9c2f199c70b4efd9052007c27181230bb13be633c87631c153bd63cd87469c2f385c58886570c063be477a8b01105e20a42e884e3142a284c5148a35144e252c7608b050d2a3bf41d18e3315c13c06257859e9dfb3b045828695105204245268a9510a20fe47198ae11d660cfc5728395189a10ec1f78ef3055e04740114e33949a2a54719881c9deb3be470b8b110cae180c77a85d11dfa3bfe75e8b149dfb132405680ab0f4620bc50a8a1b142e28a44ff8a19144e276c51c88510db6218460e83f9047a10ec5728add1de62ba477dc3bf08f53bd63678e1716221fa4046808f102e20644138b150fce1e8c77a882e9df3385c58887e90cae02ac054808d011e175440b88191052209c58087e7162a1e8c77a8ef79062398e1ce83a91cc53bd657c8603142a285c5148a19144e28e4760884d10a2218460e8b050e9e0fe421d8ae50e8a17d41f84ef381162a54778c1231bbe3bbe06383f09d6b3ad41b64eed8b7e1b544d5cc6f1355336e66d885e9dd70d6c40e4ee996021eb45824ee79cde217a772c14715b13b8e12386f89dc30d446be4edf8e0a1be276ece5d106d3b6e4ff89fc99cb20bc67285989db3209c2e84ed786aa20724d1c68d044a1c1c36449479346251c1b54ed589a63562769c7511c753b463d184d31d9f362c42f4ecd87221b6a765c39518e60e4a764c8d701113b1e26985c299ab33544174ec58e061b12761c71115b93b063a9884c9d7f007c0b68e1898130e7423d8c089d7b22245744ebb82120e5275cc6c50dce126a75bc7630d553ad61058adc9d670ffc4284eb18212033245ac8b5144e2132757c74f1d2122fe4ea88bf144a2132756c23d072d3aae1ce8df49d53183457c4ea78f46217a609c8310ec6304a752ce6f0db53a8e6528a249d431fb474fca331d3b28d44fb4e9b8fce1d1274cc0fb029d3a5e6c988509d2b2134749cd9310bd3a4660988309d1f1e8c746cdb710bd3a2e1f0881c9d131e74743c6810da93a1607a83809d07089438f4e81878e03ec1e54e7f8416328239fc73f07ed39f638287e69cf71d3c3554e79994a266a73bcc4d103939d6070836c9a0308f440a86d71a02281a739c3931ce328e44a7ca19129d39be51c8e6d94322762735c20b06d225146514e6981c237de6fb88349ccf1a543a24953935a270c4a94a05917e281440a4e65934e28a45034e63829a2b62730c83319ca391272fc3f910a139766c48a129cb722fc4d285c09cab39541b54e5989a62bb272bc5850b3139566c4893e9ca71e7c42f4e518f36217a727c6170bf1393645f89a51c97044c2e04e499b8e328a723c37107f22162722c5850b35390e33d8e419b8e1ab271fc83718ee1ab271ec585181f205460788349c7719ec3564e278a3617e270cc51b0c0133364138ccc8d3f007400f869f1039383e51988bf13921ab26dec7ad0da9168e2d18ae8995b22bc70d45a38b46) (ReplayFast.packedGroup 6 0x2abc0d8839d077e0ecc5908b57067e381c50a8a1b142e284c50e8a2913fe286451a89c31396289c4a089fd1472252c4d288f908f2231c5d68113072a0e5c2238449046622545dd88d51192217c621862f182e327a464c449088e044c12a8aef155e1e8c3d4879f176602245da86951f26236438389f1176224243b181c31f71231e23c889b17722e640d883bf16420ecc5ab8e07142e286451c8a1b13fe27f450a8a291282289c19f839d04aa2bbc5338aaf112a2eec4678861088e1124621876b11aa327c46388c91442288c469893901120c742ba87f491ab0374203836a919f2ac4534879b0f461e7c4678bb3176a09e441486951cee1c0223cc889177906c644d8bb904aa2bbc5338aaf11122ef423c8bad105e285450d8a17145227fc50c8a27128227f451c81b1112a2eec7a9886110be111c317808911aa234c5118a21119224dc7df8763193e2ec47788b57067e0e8c203892710a106c644d8bb9173211e45d6882f142e286451c8a1b13fe27f450a8a291282289c4448bbd03622bbc5338aaf15e229a43cd87ab0f461ea43cf8bb3176a1a5444a8bbb1ea6022446a8a23119226cc46b8315065e28cc3a78763193e1d145d881731de201e45ab8535067e0e8c2038f6f0d9928ce42787f7109a060c7dd48d795de1ea455787ab11362ee44178a17143228e47a9808911aa288c46487a3142628d44d2894b142a28a44a08a2714ce235c0ea847b1eba0fe4207884f10a22d5c64f833f124f06041b548d784aa2ac45778aaf15e229a4590805302260ea414788d70466392c409839688f33de44448bbd0362226c5dc825515de299c5578a69119e249c40b881910522ecc626831508f211cc1f889d90fde1d3c3b18bb11de21b1c5ab8f9504fa3dc459085e3029d27664fd89f7143228d44ec8a17146620c443083a3070a2d5c6a98ef1176131360d88889177a226c4678bb919060fe4207847516ae3d7419f8831142e285450c8a29145628e44a0884f189a217a641c92710522ecc40c889b11122ef40d88bb915622bc4534847b07de07540298291051e3ddc10c8d96924f06c44448bbd1136233c2da8bb917322ac45778aaf124e1d8c5d88ef116ae0cfc1d18831142a286c50b8a2913fe2864513894113fa28e4430885f088e11246268fb1062a1fd42ba88ad915a0222626c62d0ec62ec43a78af114d20fe4209841110a20da403c860303fa1b3429a85f9175d249e0d88889177a226c4678bb9124e0c547da49db83da0fba493cab11d163ec2467cab115e229a43cd87a30f3e2ecc5da88290d2a1bdc37c84e509c60924123809d0046190c0e68167024207020d8cf7911122ef444d8bb915622bc45348927103206c45d6882b0d9e1c1c4178bb1142a285c3b18a291432289c51c884f109a0fe430183f107de233c42f862d1905233e44d8bb90ec62e644178a151452289c427884d03060fe450b8a1914723d4c50e89c311f2284c51a89a51296286c4ff89fd139609545778a67155e1eac3d4808911aa236451189f1119224240e18fb91642075423d831504fe1fdc51f857716ae101403341b1924e206440b87e9113622245de8bb9173209545588aef14ce2bc44148bb30e2e1e8c3508ef116ae0cfc1d18831142a286c50b8a2913fe2864513894113fa276c51c8f7f10c2217c223862d18861d3c3a98bb5119e0fe40d8831508f20a1477748cf8ed621441b4836b0422060448a88cf193d06c623d83ef0ce607540e682ad036202742e9856d0aca1d12621c84f0fda3eac20384050aee310a503c067119f26fc4674927913622245de8bb9173209545778a67155e31345d6882f142a286c50b8a13145227fc50c8a35144e281c4fe89db147226947a98fbd10c2217c223862f0112234c51089371f7e1d8c5d88ef10e0e2d5c5d9833f0746134c653892718e63d9a7dfc84f0fde0b1c18e4fbd905e285c50c8a391ea628744e188f9142628d44d2894b143627fc4fe8a151452289c4e5825515de2abc3d587a30f522ecc044870711aa23645d88a2313e21d8c4d98909109e21341fc818303863ee459081d508f60c543fb8fbb8aee18227dcc113075204c446b85c50b8213bc7dbc80f0d553a2e1fc8475109e3d746fa4c4d913622245de8c4d17723a2c18a847908e60a14777870717621d8c7dac7ef1f6736d44fd4eef91362ee43f4825515de299c5578a6917661c5c3508ef116ae0e8c7b888311642286c50b85e313fe28646aa814f13fa28e477787f510be04142b9862d032a19d2745c89b11122ef46268bb904aa2ac45778a671f620fe4207847516ae3d7419f8831142a286c51489ff144e25044ed884f10a20da41b587630ed606045d88c9f0e0e232c5d98a111efe244c1084c4d95622bc4534879b0f461e7c5d98bb50d2a3a2c7d8832904ee1c0427284e3013a31347af83f1055e059c0114fb188f6198c33981d5036217527d7c753109d3eb67788b569f571fbc427840506393ea624e84f29d172bc453484131d16312a7d3c3511039273650c89cd13b21aac2768d5a9ec33d843f64fa59ca63e8e6c98ec09907320c5d74e7789c639da7d0c67917612296452800e9f3f180c2fc4f9d863a310e0338c43127135e66bc83ee92e728444b94f9b85da0bac1c9491987f20fba46bc63110ba02241cc839511ae0d245088919048525c651189709f33))) (q (q (ReplayFast.packedGroup 6 0x3eee22088629f7300cc018837e9f6b1a747d8c35310393eb634d881c9f5706f40944f958d2e1bda0f8c353103a07c41bd4f3f86fa0e0c1a9822a80ab02a402a4c8d8ea61d8c5ef4ad582de17fa568c11316492b3624984b715512a5600e835515292b26759884d0ec62d72562c7210df12b0601880350b552af66ae884e957301d40b74ab5806600c41c14ab1808e01143804aad92ba1b642ddc5bb072d2aa63a28a450f312a963a38aa18d9629060f68a40953b1a3c3a386c703f2290254cc20b19512a5607a8a9386fe0df416f822a9513145c28785f1098216a2526c517093529163a282d70e9929061698228946b082465040239502008a511ca6d144528865348a209433298450c4a1195122842507ca85141d28365468a0c941729f45054a0994ca28224ffca5913fd27c652889f0938f29e44e349c594ea27124e1ca55138526fe52e89be936729c44d94a299042323204eca4d013926b652689ac9323292c4c84041805e010201bca43006d25ae012896a80ab00bc02a4053805e014a027c0a1009d0136050804c80a30284028404f8072013a026c0390099014601c8050813b291404e401b8036027200cc0190139005e00b809c80472b240114a23956a008a510cab100452866554802294232b440114a0f959a008a506cad50045282e562802294132ab401149ff9542008a4f8ca990045271e5608022938b2af401149c3953a008a4dfcaa5004526ce55c8022935b2a5401149919526008a049c093004502460488022808f011c0114045808a008a020c041004500de01b802292d729040114095812a008a021c0430045019e4b58066811326fc044498d937e2642466c9f1119922ae4f888aa801f27c400748e39422238a454ca111151244e508891291df284447748e9942223a2462ca1111891a2e511868a92df288c4d9496d94462632495ca2312552446511891092cf28844b34929944224a248bca21122d242e50c890a817f286405f495d94523cfa4acca2912b1238651a88e091bf28d446f48d1946a234217ec96d05f907a64b681e891b725b446d493592da257247dc96d11f523664e188d89267270c4d6448f93fe123a40aca0f1029243650688149217282440a48e594162052345c9c50d15238e4e3868a891f25bc24742fd926a0bf2470c93305f907a648681e891bf242c0f440bf91c202fa46dc8e5017d236647180be91a3237c05f408991b60222466c8d90111019e46880669197232c03348ab919a019a007c8ab001d22a6454800e99231a746484c9d806a32724b4c7a312d1361e33c8d869d731a5c75c4c73807631ca636c03d18d93d2e0238f4a8d3f032c34f4efd80363bf2450c02b11413d0e33c8f4293fb1a3c4fe4f778f3a3602697c6811a5d376e34c8dda9927011c649411b8076046a18fc0a5063d322e34a8c8a8643029419041c38146070a073c02901cd03a601480e8863b029418e42138056084a107c02b041d08460158210848700f412144d9807e136226ec03f09b9136e01f84da896b00b425a44b3805a12ca2bcc0a70af1323634c8c8c809f009c027404d804e01322bdc0a70af50146013805081cb00a40724f31876e28fa778c3b31de1376601a8dd89bab00d46ea4ddf8086377a273c04709cd13ae02384ea89d3011c27444c3806a130a02ac04100a9160e057858281ff00c407f41038062040a080c031020104160188104867302b419c433b815a0cea0ebc0ab03ad014e020805299330af464c4c85808e3212091c0430245049e0218126824b010c0924251808a0942126c045049904a60218128897f00d425f41078062041a19bc0ad066d08c60198230849f01141274253808a094a262c0350989130601a84c0898f00d4263422f806608ba115c033045508b6019822c845300cc1144c4d80623e5250bc5351e6110ce01a8432939b1c4c42348a18cf21a0c342800f04222284510890e836322745db889b1772273440b81b108a22ef45588af1089a113c04e843b112a2eec7d68bb1189a20cc50b8a1914723eac430874f0ea61e6c7bb8bb49f5b1d8c4178d2d1f5728ac51c884d10c62184301862d0f3e2ebc7ae8bb49f0f10ec6d74f7989ca1c027bbcbaf0a2a1d127b7c4ed0fd9273644e81b108d6226c5dc89cd08a22ef421d8f6f0e0e1a347788c4d16ae0cfc66f879b0df23dc61198c349edf2edc0d8889b177211445de843b1b5e06c42288bbd11362ee45d8889517761d8c3cf8bb5105e285c50c81b108a22ef444a8bbb15622bc4226844f013a10ec5158a39109a218c301862d175e3d7628a85f89e6714a43f64eef8a2a1a543e9874493b303ac0cc49cd836211445de843b11362ee44e68bb1189a22745d98ce1176d273644e8bb30cf2226c5dc81b108d611445de843b176e1e8c5cc889517761d8c43089d9147227343f64e8b874231724f2c9ff13c9272e4e588329cef18b433a4dad888e21826cbc8291b59329e5098c9f99b2394a641c73b0bfd31361ce83a31f59250e50c8942988720a440e4c1784461b1a519ca1513c328a44f04a27853e0c4a4fec77d0e8a14d436249cb9f0e28524d2c1b907e1252e3bb877900f1250615383ee91f3060442848d79e660222469c2d70565233e2698f66919314fc36541b1836222745db48c7859a0da223cc2fb05f20e4a0d8c89b17722e6412a8aef14ce) (ReplayFast.packedGroup 6 0x404c3aa9072a29f0c743fb50d3868228944ab83d305ea0f545158943229202244668c151262240c86985892166056410090cca28b12fc36550ed940e435c49890ec9be70eac6f94d5d9aba0daa87ccca921f24512786c7b709a23c346b3514d8b1616fa8a5c31b0ed61fba8a4c02900560dba8a3c0a50fe9425e149879b0f560a6c4988a071606425c57f49819b1226028a2c3d904020a6a7b6c5e51ed9136e2c285be8917122c26d51438756387c1fd8c44a28302d41ed513f9e7244a42fd512ba25617e289ec7750d8944ee6828eb2a27329043a55137833a0e5289ac7030d1a1e14363509d8e9e4272899cbf50cf62f8a898d01118011d562bb87550fd944be34e881c9b3f08cc6cf512d809613e2895c1b90bfd44a60c380c301fd449e61284c1030e16c2892c441047a20c46198ff6a247185c79785a90b5a17ec2fc80cf030e030c0b784930a6a0dac04c808b07f2146c6128858a23f0d0488f4cb186820dac1ea83d301b6069c65851218ef6216288fc3fd124d447626484faa237132488cc4fb15d5445e14d83daa22b08041b651138ef61b2a70fc34107fa387a86ac3ad21a94446200884f05860f4a887c1a31ead40563d59014a21b11142218c14a21711041a383a518b944263b78a34a20f0e74814c347205144160798198986b08f461a510395c2005c00d801913fd2a7654e881ca20320cc5eb41a3834602e40ac50ff809604c2793c4d31e4d43f6176826ca1f706a40cf8130a1f3069486b50f786820ffc759884f0a62330487a817703020f541b5894312b536361a083ff1d66213c2988d8d21ea05f40c088d51a9a04ca87ac609115626d26c6c20707f60b246c6826ea1e70604878ccab06d526de2988609136e435403350ef8032270a876c083053543ae00c8a0e99830d0466050e9915e213a873c0b30b1a1702872c68f0d95438e06785aca1c31ca414d405d8052009c02e812ea1bf13f457550dd9e560fec86dc2011875436625d85a8a1af0d041fd836b115602d44818158a1ab32ac82950d3868228ac51289431216255c1ea83d303ce1cac14d8061040e056406d836ea1970d041ff90d11a4e28e451b89431a06256483c83fb1d660f5430290cb11fa384a868c34107fe233446b890321a23acc42786050c0e384c660c3fb0586330449f50d1868228ac512894312ae432c1ea50cf8e560a6a866c0e306dd432e1a0907906d6432606d8158a18f31bc4724d1d8c5e3472862c5590b7d362e3178d8b1acd430e1d6834107fe28545098d031a822564759884f20a63cac83c836b0a62080406d85931c26232c4548a0511fa24a4343815905360f62252c8d7094a3052860c8210e0142fe33d8b60a17b2d8c3d18b5ea1772d843cf8b62a17312bc27c44a59c26129445250b78cfe19f445250b583560e52007c55b0b0a18c4502867f0cfa003a859c5870b122292858c68f0d8d42be0f982b0a15b253451b839510c633fe0848cfea15716145e650a98142029413750a7895e16644078ca2a14b0bbc17c8266a14712144ae400f801e22a44818ec902b20bd41ed50a18b12036c6fb44a58b0e12942cc5009872a11e4804811aa13f166433b909d893a1b2a84dd083053542660a885faa12f1a543a35095895e1ac2849c4af1705424666c8fcea11f1e8c5c6508d971e394c5c8508b97c21e7c5ef5089971e421e3cf8b90a10b19ec5e250838b0e1a1c48550818d3a41fe1528746a0fb16142e0507b8b0a242a83cc34107fa038c1b550778036005c0225075809609b2292c72f0a4a1cd2839c8ff12560a6c1ec9071816a0562834c68d0eea41a2837c68f0efe1b2a836c04b09f941ae34690698e061b1a833d01f180141961058cab1e55418e10586b0a0c32ff43d18bee99630bd4658505f8ace285a51eca3d07a94176341905b8d0a306282cc7bf0ded415e3cf8c1c947b24d451e5055893a1672829c3ad07f70d041fd505186da165640785950d5d413e3d18c1ca09b25141b6504b8b0e162461f504997161c145c650478ee6019c4f6504595fe2afc4585043906237866f08a12a0831eb460e503f847608dc60c503d8bbe16a281dc7ad1a7d40e651c8d2d206f20bc5eb50358d921b141708228a0671e7c5ea43fb87f6081c1b4503198de28ec60e502f9316384a6cccd99142540b6340902b89a63bb2814c4410729409e34087ad12ba28dc42f50258ada139a811c68d0e0a208437b50218976126a80fc3ad203b20cc80dca13203333647dd50178d1a1b1280ac3190fe9404e2228443116140461d68830a01f003c475500d868e401a79dcaf91e75402e1a0895ca01323bc764500792ba28da802ca371f75400e2588598a00322a44c74fff96720eb45a94ffd947234b47fdc8311ff30e9c1d18b349fef0d1c1c94ff585421d227f9cfd50932175a7f8c2af1ebd3fbe6828e1a9fdb03f4211837c9fd7044c2e24fe987520e9c58b4fe7837205c27f2c3b1009609ba7f1c79100f212f43654fe186160c3c0fd4fdf84961c027eec2af12961d1a7edc94b0e893f663a68a4505613f5e2b5856709353f5602380430bad3f4e0de81269fa33eec58d48a38d02228a7e7cfbb16d53f167e28fcd97f21d645f34fcb97f22ffc5f88fc98f3a1cb27e3c1b902dd3f165fc8fbd17cd3f0e79a8fc18eb21aaa7dfca0b138a3ef633d86aa991b32345f9875917c1)) (q (ReplayFast.packedGroup 6 0x353644d8ae699eb250c1a083ff195208040bb914921d926de3b187f6893f0ffc1a08ac714fe2c1c2208863147228dc68189591d66213c88883d5073e05dc2988a0713d6232c4a183ff06822a64654836b0ee2080405a88a9210643d214ac00f07fe387c4db901115062b2c58590d11a9a127c1d58b2f0bc617a45d38bc9177218c43178295144a434c67a42958b0a0ffc1a08eb3109e461c30386050ec61d4c45588cb188a240c60a919b147228dc4d4890b12b20f4c1ea829502b2068c00585c309a6238a24fd0111a9a2c2c5658a8307fe0d046c68a2b144a250c4ab8cd9218632a41b583d52336349c5dc8201034e127c60a4d8da02235345858acb15060ffc1a08eb321ee181c30290c3127e37cc51e8b2f0c62178c5e44d4d96162b2c541885d1a9a0eac59785e30bd22e9c5e48bb90c5e471c5158a2d133e3b6c8a591531cae45547224d4d90ba2c2c5658a8307fe0d046a68a2b145a28944a18edb12ae32a41b583fb040236345dc8df320f22cbc2f18ba7179218bc8394d8d8bb63c643178bc89a9b11145858acb15060ffc1a08eb3109e461c3b48d8d238e181c31788ab179224242f181c3174e2cbc0708df31a9a37426c6cb0b15062ee42f48ba7165e012c6c650d1873e11044db901116162b2c54183ff06822f5c8688a2b144a250c861836b1772033c8db50d1936e40445858acb15060ffc1a08eb3109e43dc3b48607218624fc51e8f15834e06ac1ea8f1512b528f61ff83412196435c51e919aa1870ffc1a0895719b20f548cd8d2721a1425e3b187eca0230ffc1a083ad1062285450d8a131a0635044ac8edb19b23acc427918722920da48cd911f0e9e1da43a9820120220f4c43087a3212d404688f834107fe452442e914721f126de1ff834117f62b1c53f8b07075a419480890d5142a284c6818d4112b23364759884f223e14c450389eb0ee226dc393c3d30e4e21824dbca151a063acc1ff884f1a820eb488f84450886430c4db4f19888611145858acb221a127e7648b0b15962a0c1ff85e9174e2cbc069914311521da42bb849f109e3c648364e1f801e0ffc1a08e1f0882218c51c8a37128634b468189591d66213c8c383d307aa1da43a9839f02ee0d041ff9149195220c41008b0b21d9471e75991870c0e18148094d99906216146cc51c5926a28c28e1c36b019e46dc5ea51c18b3a33b6676890ca37f161459e51b5913646d28dec55d0b0546ee24884c0a37346c460a51b78c1a16b28d8d0b71409003e00791b1236b22345ca51b3892e159427351919cda26a48c851b19136003a8d7c5851c953b4e1058ed2a35b33ac2ce51ab90be394c3d18be8801f003c59c800f112a2d328d4cc37234f359472951a5819e16728d1c3cf10c1468662f88e4a33b03846e85147814e451a8cdc443232f1eac4304d078f16341a8cac4af186d458e854820b15f544c60ce81c2a24718842d6511790521742866c03f0076170a85ac79f10c1013e460804ea12309bc13582eb063d419e340895ca03f15e403389989e430d041fe90cc9c3f407c5fd42f9875a33c2007c2f9113e46548338b911c3e2e4c1a08831142a284c6748d4112b230c466c83fb0882349c4308ae7154e2e0c58e879f0f562e3c00790b51159003e5538ae7068232e431683cd0c6230545c486111e422e142c29079196231141fc84ab224216745c580db001d3c862f491229c3f2e448ca8b93068220c450a8a1b142628746a08edb130e336469a83fb1972387c8488d2710c21e8c3d58ae7154e2e0c5c68f21170e20a48b1919b170942465738aa71706012c8cc9196a0cf46541e68b9310621a2e8488a1285f30d0444a8acf161e30045fe913117520eb450a8a1b142628746a089591db6261c6188cd91a6a0fec833919d0d1611041ca8ff7183a08d469381ab05f21e7c0449009126202e488b468b9662075431683ad1a820fec4ac8ce91a762ff45d48a87161e2b3c1a086310c5e2f64220886119c21e7c3d58bf7119a305448191a11776161483c895d188a15dc2558ce509e6167429884cb01b6418c345815903ce0f6a8d0c5e90c1a17e433a8515233f143c2c1519d875a0fec5438b0f159e012c70f8f21179646648cb886119c21eac5f7882922c62eec8cdc0e11ba2068446689090385458e025862d0bb617442ea84c9021213ec09885770342458a8cccd450aae13ea790ce1f00960fec318862f232e21843d588cd182a24248a181c30aee3c84098519790ba404c2bb87ed0a5e41b28cac3ad1725464e7ff8830a323134c8c7c6d5101e16fa8c6c25f09f9462e2018850a3130c6c3fb5187880246163b5884e9177354c3b188bb1941460e24e8e56a3030bbc17c826ca2ff0b34427517d8802213a8bdc761109d45e62208ce0a2ef08f47fb51758d0a08dc36b51738b5245c6249916f8a6a13027acc971188a08247ac507f902e41fa8b6c5fb22d744a42d848c98d1e232434786cb0d8e1fec8b4cc0d097d4536265914ca2cf033c2d851658166046a8b1d143182945862ef85aca2bf185c2d6515d946e340c87b50d1834e43428adc90312621a3c61e874b0a1e45140fe836f01b6164c0ac890b010643860f390e0a2b3340c4ac8eb3109e44441ea876922af05dc87a515581c612ac80951538c0a181c8a59012a2a315e43f950f9940e24c41ff834121f141ce2218445221a) (ReplayFast.packedGroup 6 0x284c6188cd912b2482c011833d1496290c012844122223eec8cd8d27072a31140d58c14a3ab005400980112416008c40d80350066475255acab514b1483623c8c14a41722745305209888e11e44305207855a1d1a902cf2f1441480e69388ac94fb29d46818d3b002a004c0088a7d0eb219ec4268fbf0b222572900c39d1496290c00a8013004a00441d983bf13fe27c44b280e11c260db4102904b140a1a9c2ce51ffa0c6082c8fec59706d91a8e674895d0d4616628fdc015002600448f08833141d47e630689b2a3ef0054009801123c220bc50751f5841638fa8f9c1bf03720fca8f8d04b121e083a8f7c6f70dfa1f2c12651ed8cfa19fc61f51eb851a0a441808336a3d3082c8d6c4af19460db440791ac928f251c2cf51e7901e16728f2c83f0ce92af655e836aa3c7226c50c51e19136298272ac58501c2395472551df8c2e26ca8eec8831431476e3b18022a3b312c48ebc4a9187547563a787630d9629d28e9ca05144947462b385fea39f06dc22d51cd884a10541ad51cb8bb616b271dc20d1c7547263bf877d00f1471e11e8683072e045c45451c3877a468607d837c8f2f01d403987969303134c0258e23130213ea8aec4d509ae30628adc42b085a01e28acc955102945560b285fea2a728ac427514993ae1b5a8a1c81907e20fdc16a8438a1f30fc416a83f6a1ef0cfc33c8e7f047a27246528c310dae0e5c1c981a912d143b63f690df999e20c2178c2f103c60a6286ecd2507ea0c2446950d7844a1b1a7acc5791eb2265a86ac52921e9434e78f894321931ab4861c81106d12a268db860d225217ec54485fea0b346843554f6f844a1dfc3be837b06fe064c03c4c398cfe0d0c485497b840a30e24b8c69520b12596202876f109d22fe33f834312b922ee3b186790f4622ec43090c312e21b546c388bf13ae39b4016852d1a76340c4fd8ca1109e451c3f781830596281c49e8965063a39fc220840892e31e8c45d886110be19e43b1803f1ede155c86489fb13f23c7c7368d0319421aac6af8d53109a11fc4b8897b09b216dc86949718a5a076c4b888a509661624869c38b1215432e01f90caa1931e8c45d885f0aae3dbc01f8861218606b433c8763228e1fb446b899521921aac62f8a2d109a14a42bc50c98aae149c2bc48bb8f4619e43b18a39146e28ec78f8e6d1a063b6c65086ab1abe354c45d884d109e451c3f782cb0a5a0bac0c18f9c9edf1e8c33c87632192217c51c8a3b1e3e3b6c7b786aaa193134c26487a30c5a43248a38af313f63c7c6968ef915de20bc58590d1904617742e850c9a1a243246af8c5f143620bc6c850d1807e1e8c33c876313f627e44fb8f1f1a06336465086ab1abe21344278861059612b40c190c3219731147fe50c9807e1e8c33c87630fda1fbc2bb84ed0d56272462f8cd9145a2184426884f21863ff40c182c71889430e3d1876305ee0bb46a989d50fdd426e6188a05072a0e4c341810b021e31b2675c36b19d6166a839c3b5147d41960da8122a0231a5c34c8a0a9ffb155c7ecc1ad18293c861ca82f7072d132e2c584cb0b853c66069834506d534462d685af032e3442620c68118813c5635f86c10a893b7640d8fd89d9f006400d80429c3f07540a74df3875a41926c6c7bf0df135be29890f494e312f476246258c222be43124957814e028486f462594e2189224fc0c101fd020606790f0801f003c0038b4908822a6c56d83ff068202046b78b4b1be6218c8cd88611a4e1e6c3cf87a3168e2d1424f8a2b144a250c4ab83d307aa069c6c64df38b1e294c56d83ff068228e451b89431a062564759884f230e0f4c1ea86050c0e1d3c3b1875305262d044558a071686456c5a34d6f81022a6c56d83ff068233d46b78a2b144a250c4ab8cd907a60f548cd88611a4e069c3cf8d8d982a23fc4958a3d06de3c848644d6f9536294c56d83ff06823acc8c386050c0e31146da895b14720f548cd8d27034e305263ac0e11c0e31d41b54cf59ffa218a040c081153b2d2c44d8b38947b077415f829a893f208434a83ff109e1d3c3b18b430e0a2a72040ca5315b602046dd43fb8f52133c76742f586de43241ec429583c20842042c5851dba1702003c00f052a127c17a8441073e001a040c3ff06824562003cd4d19ea35bc1ff834101020fec67a8d6f000e24fc04240079d66181c8c38605140e24c41ff884f0ea60d044ab8cd921860f4c8cd80070535021667a8eb30c0e461c6b78605115626f41ff808106820dac2c98f1521ae28f431983d5007e00ec4ad89a90b8502060428081010e432a67acd6f1a9a0ffc1a08cf521ee0fee5158a251286253c4ab8cd919520fec1e983d52336218410081a70f3e0a6c498808900760e5267ad15d1a4d3306070812e85eb127c5638a7f160e110466085ed0bce2cb45db83ab05e933065838a7f158e33d41cf82f587fe0d046608a2b144a250c4ab8cd919520dac1fd83d307aa2184693820101b6069c17a8ec9011222a4498909a99830ffc1a08eb3109e18143038cc1140e31144f58d8d0ee22a6449f895719b20f4c1ea88611a4e069c17a8c149b1b0d04393894321060dac06d90dc8e4f256c51c872699eb0e7c5db83ff068233d45158943238533d65838a7f21ed127e1ff8341093e11044318a39146e340c4ac8eb3109e461c1e983d50ed21d4c6a6839f19e9)))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c8c2884d109e180c20392330f5211e460a8c450c0a4812470c3a31062284c6188cd9143631bc50a8d03067e292c01a8015002600940088033047a0e4c451844714161a3c365874f0eea21344278023080e10143d190ed10be1b6c29490ca805f00bc65841578aca1c02017c20b07460cfc1e68a4b004a20c450a8a1b1426287c69d8d031a82248c66c8c3112ca0db41b484070b2a311470988cb127223f44b986a3005e0384069815711c2203c8fa86af0ec6120c2598fe51f360c7a351c449072a06ac43145958eda418c04ec52d109900be105802f074620c450a8d03067e3504426836d1a7602742ca86a2813b294401a8031002a004c0088a210bd226cc30685aa805f29441d1820b067e20c450a8d4106d2101c1fc836d1a0625945098c311a7601c45258a43006200bc00a8013004a004442591f523fe418c33d867f0cfa28842968a0b187e311405983951e4210ec60a83ef07e2151c15681d50bd202740da814691c30cfc521802512ba22fc33e8c3f0216034c46d406fa45e180c7978889151a32c49178a5d15822a0453a83a31066284c6188a1513c235043018255067e20b40388a4b002a004c012801114d2181430389b300de27c42f7923718ea038431b83f9080a212c1b685f90bf6384c46584ff02d6244c10881db03c207741c98a050e6610ec4708a0b07de151c912406f94ba01c40378035006200bc009801100660efc0ea85e3028a29b40948fab0376161404b816b12ba0fdc2fe867705661cec3654a81874620cc5098c3119b2286c4c38a151a82340c6748d3b14ca095419f8a4b148600c4017802512ca2a0453486050c0e12bc9008c45235a230c528804d03aa178c27e814514da35140848f531e423052540ca65074620cc5098c31143631bc12a833f005e005400980110066176c2f48a6d13e2044c91c8397072a2a04119833505161c2c4e3867909a63d5442e86d49583299430183a3067e005400980111c3e27c44198a151a7633a46818d4111aa2b045408335241a29d44b2922b235b292c52180250c0a03848d684af1c260814825859ca41b0e8c4198a1318620cfc038806f005e004c019871124521dd4145874f0466272c1c983f908760fbc18382b295830cfc1d18833142630c491b8a151a82235466c8a1b1db6340c3018a4b148600948c28ac114d2181463a8c45109648cc3d4920ca30b10148c25239867e0e8c4198a13186248dc50a8d4111aa336450d8edb1a06292c52180250ec6259491987a908f2305446b8c45126e14a48a75237889248d60878394a467292c521802510be21843f681ad088e15d42bb88b09c3f0efc70f52319066397672e85c2a45f32c444e83a3006a005400980110066008c6098a75106228546818ec1109a282c3a790e4a45300d401987110d9923866188a4b1486009482588d703b607742238f9b08f22382907c40b1f7322ac4b14a5d94ba32c600a8013002222545084a5d94ba22246588a591f72483c5424fb9911232c452c8a8d1f7211041a38a4b148620cc50a8a131a5a340c4ac8cd9186221847dd8d27072a0e4c23c81ab011224c4914522d8c0a2132914c347088244440388031002a004c008803306fe0e041d983f91386213c1e982350e4e0a6a658ca8d002a004c0089229113632c4507522b95822882658c3ff08820d1c5258a43004a272c4198a151426340c6a0895919b23acc88888611f76349c88f8531196243d270fc031005e387a914c031005e0e741d083a314a22a14913c5ed1c3d11961bf8465070112062408500a44b0ab404e522392aa0e5a910c8ab12c6102290fc4e90bb1487632685f8a43705ac2fd520f80e200c4019920ea4332814509521787f2272a689c23d074e344c4185211884a0e027dcc071073a0e8c7dc8a58a41f0edc1bf4c2b940a30aa905c40f07dd47ee2fc89b29a031e743408d00a3f30ebc63a407180e200540098011112a28628f0c7a90c5e21928eac5270a52395a55ac18302fe391252ac819242101c600880150026284455a89bf06a227fc8f08a0f074647e4534920b004647ec5098cd9142a340c8ea8a4b14860094426884f1432060c3028405188a2224546807114aa18b442f88630f561ea453ec44918292956008801500262ad44df91e1141e482c8ea835113fe0e8c8fd8a151a0628648fc8a69109a26cc4448a8d1496213c2028025030618146228603142633642fd85f902d629540ea8515241d01c600a801300224784507920b14222ad44df835113fe0e8c8fd8a15067a206c037803500e200cc3ca86cb14f9483e5328015002600440118a4b148601c404e858305ce19d42f18a6d0b0a3d4c60a83fb8c5e0fea52ac011002a004c55a89bf06a227fc8f08a0f074647e453491d523f62854681884d1366180c2fd816b07da0fa42fc8a4b109e101401281830c0a31144838a19143a34d45098d891862206419e807113e24194070920f144617642b2851b013a295409791310265483e52580250b0a044c72583951e42432c2e14a55802a2994274804b14aa1f5412491f786520c4a55acab5002a004c0088a19241e22245464ab5a3aa0e748fb8a151a06213c1fc83ff156948561ff89caa42737a442751f9802a004c0088035006247e42d852118bc61752907c015002600448fd8a151a06475442686031e5e29a4302884f0306) (ReplayFast.packedGroup 6 0x213272dcea91cb54a8e3a7880c9cb713b472c8b010b6a4a9461785c10b8a13244178a1319b6336461888632546396c11985ba9cb71e6c7c986ff902e1bfa276ce5b09da2bc475485a889db396458092a70e062c243838add15da2a4404f808d011629240478585105e285450d8a1319d2340c76d8d890b82170c91c8631254a3cec301861119ca2c4425584ed10a221341678ab5188a405460a4e5b893a4aa49558af119ca20bc3018a13254a396a955d2a91d524a9461785c0a5530234045808f0b0a2bc479d92a90c1a4a92954ce59160220bc50e8d3514263364953858515e212ec045808d011e3cec35e870316121c1c3468aed19b6394c3cd8b050e8e46dc56e80cf25522b641d8804b025d4aa642d808d0116023c07d80ef2206003c4d682af15c94a9e5768e59160201b457e8f2d254a20bc66d8a1514261e6c69d8cd91b12132c2e285c120fa203c2c68af110c60bec9538add0e162c243cf8b050b5212742608e7b18194a9e4178a1319b23cb450a8d3b0b522bb42678afd1522027c524849d0d5e080c4528f5318294a9605780ab1ced4a8e05580a901160e741d48ad9253305340a780c102513bde2c280af015602a42df85c30c5a042433a86030b3233a450a8ef69d870ea456c4e599cb220bc50d8a1318de4a645768d8919b22a4405780ad013e29242698dfd0b8a463c407858d0b161e6c3d187ad0f6e218c36c8b09160a06a43ba903f1d86203272cc82f1426329466c808b011a023c79d80ab0c5a02bc33a860d15e216143088b110c0618bc3188a91013e29244178ce5142a33a46818e590b362134428817f0a5e0b3c6228c150f721b6c17b8860a5334a6457e52a18bf63cea94fc5f91e754a7607d85aca5371abc408836ca5332ba444a889d162222ec58452978efa12e43a2856d093549863839260885310a461252958ea21cb22ddc8130b7545be606916ea5272e0478b8b78a52306546ec928f803e0402946c2af0e954a161bf837b03264a12945c35106f64a2620b841900f14a1e1a9869306fe0dec36386c903261504942c2e300f14a0e45989f498931a7439b82e118923d7a940c457055a1f6443c88170e8d49fe15683ef06221d1a93ec3f50bee1d2a8cbc2ed232d49ee3868ce6a4f3213442887690806384a93bc81907e20fdc0cb82d500f1463e6528d89231d27b6209816503311dc6166836100ce384c4ae89ed0d4a07843b88687187d49d6250859706e20dac16681df068a30ea939c31108c602643f252718d261b2a937c543032e01e2936c18502e149ae2d886c3070149a6385926784921be271ac76d1c69499630691caa4c70d5434a881906a62ac41a88edd0a72124c24b86f70e0209344d192618e161e6292fc02d00561ac292eca8d069222a292dc06713da1dc292cc83118ee30da6d1c441183a0e4c3cd8da2a3a347442fd525795b2006400d801713e1477e0c980fea2b71e745b040118022456a767c0111d9d341e0088d06a39300448e44f6f80223dba688c0111a2141de00890769fc700447f14fdd80223f727f8c0111fe1024e00880929fb700447ed409180220242021c011008502560088094808b00440224fd580223f52023c011008d2ac60088ab09fe700447f946278022189a3c8c0110f213d7e0088f5e929700444a54f4180223d02213c011084d186e008861a990300446404c978022325a628c01118a101e60088078989700446254c2580223092627c011189d47360cb818b07e543de1cf90f6a24f30b47bb4653a39a194c4e2865d224d473632991df239a16a48fdc5410981194e8fd9257002202548e6877b0f16146c4d68d0723be20640488fd50b5a061c2ff887d0ca5495e32e91fb8022477c8e6878b012a1dec28d91faa24f00448ef91cd012a26b435089b30bf617e429c91270a35495626085b0a39b477c8e652538a6a14628e6c859239a2862928c18902dd493e15c82e4a49b36dc60e524b85a60ac2920c0112481492634a8c42a48f0e8c19f8cf89e130ecc7844fd98a9a3f62922c9930a01490e34a88250e0149063cd87a31562271a91fc8290e0148f60f1824292f712c4254897aa4771a543df86faa473170c2ab85c0a46708ec85286d6a45f08241018c3aa45708141a1836ca453044c09649cf81c2273a912c6950faa481a90bc04b20da2a1427c49cf895e273c8f4520d895e44b2902c40701ba0dc2901c62f1acd480645d8022a3d3082c8f48811194547fe3d68860a3cf128c33e86aea35b230402651498b0a170a889c5f921b715bc3a24fab8fae192c43c4f2f833e06844314e1f8ff621e24eac9d50fe932c60e6867495831a3c8894a8d869616244ae4a858a9615ea540d217070129e625791e71c15298620d8380802300445304a7588ae0fba536c0db11b529a62ef85ae94cb232c52ec913042129662ab86d494a3330c1214a4b86221182521c2ad08ae0fda470c119072901c610390da80df18bc26785be806722ac4da860a80631c34423402fa406218a012c23d22910046008889b1509004652e8071006200cc0088a59081e0e0200ac79f191d004e1268700802329744448a8d002a004c008806f138600bc53a8895004a284201ac7b311ad00961d1833f1496290c01a80150026009400880331062285450d8a131a063b6c66c8c310d46238453c8dd30d1a1c0c3658a650046)) (q (ReplayFast.packedGroup 6 0x20a4719910301c20ebc09643179522027c52486331376270462288b3062e1eac3f74ef38a2e17e2772ccbf1ca5014602881329cff02bc05586750c6e01bc57a4e299e5a19d2700c1d9135935ce15789ac98eb1d4472048f986fe03047a04771875e31d40708d72815302a458885a3912a2ba224cc49909d111fe4178c770d5d02a678d8b0d1bd211fc054868f160a180c7608f1288ff3c6c58680a91c2e11fc57886030b0a38a457e447f9d5202a2238c16d07e902a670080ab015e02a433a40ad8eb21ab2054ce01011a022c047806d01521a3c348851b253d02a67008f1b161a0234045808f15fa168c34a869d0d3626b441780b1142a340c6a080a9073a02b4881847115e21dc423f8af511f22b640708f3b18c62b941a083ff06d523e640b811d243d1dc6302876d109911fe78d8b0d105e28546748d411a06259447c80e30b0a2a4404f8a490ee225ec23f477181c634ec33b8a91013e292435586af0ec61dc247cc5851522027c524922b1c8a1674303860523ad11c6047808d0116168c34e84710d3626b47008ee488e301b472340ad8b461a6c34e89ad00da02b477b869b0d3a26b457e80ad01523804424881b011a022c0358069011e2bc447c822b07023cec6318471086923e60568e011092206c046808b00d601a404783b308fe07f41c0843518c63cea23fcf1b161a20bc50a8d3b0cee11fa054cafd1e362c344178a151a761a6c34e89ad103619dc05480ad06fe07f4357849d0b622bc423fcca315d902b6700808d0116023c06192a081532bf478d8b0d0d2a2c044178a1b18de248c50a8d411a76287c34d869d135a02c43918677011a022c035808f220608bc73f876d0ede02a456e83ad1532082c357923303d202b423f8e38815b292404f88cb152202b411b88a883d33504681840711f20dc2056ca91013e29244658e13115224a41a1829d03d102a605680a9011a3ba612982869cff3c6c5868695160220bc50d8c6f142a340c69d869b0d3a26b40588e010cee2a4405680a9013e02340458a49011e213472086ab1cfe0834102849d0a5a2b7414382330db211fc61f8e130c0e2bc4772cf3b0b62030c2fd45a395fa3c6c5868677160a168c3ac8e409c0319747728b0915da3c6c5868e01162a01bc57a862d102e19dc05780ad015202340479115142a284c69d8cd910be218c3cd843b22d216a45788ee915fa382c651874f0eb207f44068b050d2a1a7434d84e90e3a26b42eb811d04a63eec1438ae915ca11c47794ee98d1a1a3c7745169815e02b40368e470d6a1ae440651159e3620bc5864ee59e362c347008b150c5a36dc7724f2d8c6e3cea6f8c7631be137ee3a98dfa9e1716148154ef79c8e16c2772cf0b10bd3ad60b685fe9cb739b44ce4e59895e37c2723c4950981304669d89a690cb12548fd45bf868e431a276c343222901be72c8b010b7e01bc3818b090e0e2b74276810915da2a4405580a9013e29240898119022e0e9c56c8837029a051c50a8a13019e350466c8d891822391c8a68af910ca3062723c5bf1cb22c04037870715ba0e9c41b8a1519d213b408480a90156044c56c8147019e4a943018ea91c8a2bc2608c3a71821219622387ab10c93046046808b011e0d2457483b5222a440a57cccd91a350bf622387ab063208e417e406f89da042405580a9011a022c0478afd1e5a4a944178a151426350466c886300de204c1c3811315b22ba40a68147076a0efc0678eb5220501be57e882f1426336479692a515da13b46c4886310be0bec0d48a91013e01bc60a8a911492045c1c691b08b7f13b40848aed1cb22c0405780ad00da396c4198a15142634ec66c85bf0cee1a543468697160a2bf479684c1254a16a442f8e5315e21e6c58492a31c1516fe5768e59160213b40848e5b1066284c66c8a1519d216d404785bf15fa3cb49528af915e2217c3cd8c111b4b36942734c11821202ac054808d00da1bec2d484c10226008456c8ae9049a0efc0a64af9821202ac0548585095e4aa22dfcaed1cb22c0427681091cb620cc5098cd91b1228546818a91013e02345248e4716222be4952886310be10ec0d4879b05f630443a789cb109a0fe40c18ee515e21614302806f0b7e30542648c450df610142008ae115ca2ba47c78ef104993b9686c92a50b6a023c27386fb0b5a044c7dd8ad915ca03bc7c789ac98234a942da80af015a023c4068b091ca62c1477286c50d8e12ec27386fb03d626b42d680ef18213b9603691690d892be67238b1109da042472d88331426336450a8d0319d22a4405780ad013e2924301884d10a21d3c1678af910c6217c0d4879b05f6203458487a91d521da460a8af1156a311257cce47162213b40848e5b1066284c50a8d030c0621343a78af91b1216f43068af11dee398e24e86c49c8f13b40848e5b1066284c66c808d0116023c723877b0f0a2c145848e53254a184479d4e4789da042472d8833142a3504674808d0116023c36286c7093a07f495391031dca2bc473180cf0b4e391a772c0ab015216142ce80cf01c23b92953c6c70d8a127408480ab0152087c9538af10b0a4aa62ce80cf028e3042953c4bb135a03d4731d15f15f1396e05580a91cc513b672d8af109da3964417858516020234045808f142a284c6748d031b1217049528f3b0c063cb430885990d1a2c446d4c49d1b52) (ReplayFast.packedGroup 6 0x49d693a8a2a9bd7180c6f552759a5a381a911c3ff109d475e11291b187660dea8b4c8251039445616582c704cd43de0fa824ca1932c5412650c583d609324eed22313b93ee63828821108d3ede2c28f229e234254783c26309f93af60f6822a881b3ee42064ea987fe213c5158d2d1c213a760fe8e998b3e3a2e06783829c530abc3a34acd99d234ec5664e179a7635048644c758ec643da58ac1f510392c4619f8396961b043c09849178486245c49b831c961319fc0ed86ac960b4a0c3de4b018cf631d257ac7b910c20bdc2d14af1859622c2576c3f915d337a44284ae583fa390248ec91d072d2b7619f8e8a95b3007c07f4acd9f6e1662548ce9710c129262588ce4935b08ac1bd45a38cf21b5a18bc7590cf6386c35680ab87f207f41bd40a98ece384a04fc49709d1023e3d587f480d301a4576408d9f76464451c408b8226233a036c5e91d3101a6574889b161a222458a80ab00da2bc4046808b011e01a457a85db160101be25d8acc80d32ba444e8b0911122c5444d8b0d105e284c6c48c3119b201b45788a91013e01bc2f48ad900d218bc31880a910c21eac60a8a911492044c1d484cb072a0d241a588a4815301b4578808b011a023c5748889162a01a479d86310c5e226c586806f0bd22b6432e889d1612168c588882f1426362466c8a1b1db628546a08d0301562a4404f843b10ba02a457285f90bf6044c1d48e33099630544b78317160a37b43a98755109e060c304431782da2a44046808b1492023c28b9115135a076415788a507de0fe42078f19220502a62208b1480d71f9c3a3406995d2222458a889b161a01bc32e882f011a022c0478f3b11122c5444e8b090b462c445098cd91ca62c144318a151a0602ac2fd85f90a2e4454034874f1d3a2b72034ce53160a217c3cd80a9011a022c03580690e8e0c5c1588d73803a05ba18bc16d062d2b7621d8889162a1cec1f7844115c902be3a78e9c815701b47548af080db2b7403680af01560234045808f0b0a385a56ec06d1e0e17b4586882f142a33a475e8b1500da3c1c2f68b0d0bc62bd42d18b1115d22bb44178a131a3a336450a8d031c5235cc3038f111612431456e4afd90c62b860d485c095bb20bc5098d1d19b2286c4918edb142a340c69d8a91013e29247a98e33182a31148c2876b230e2b844278ae507f20b1c16583510fee425457e8ef106fa2b74067859d09e20e9c13750c59522027c046808b1492023c1da91031ea638cc8c288b09ae73af458a806d1e0e178c57a8ae9218a18bc3188d731d7a2c5403685ed161a178c57a8e290b462c44548809f149220bc50a8a131a0633644268851059e2ad47098e3311ad43162d18b1100da3c1c57685e315ea3af458a85ed161a38a4548809f14923c44584882f07f628545098d0319b23624426885110be218c2e082cf156a1eac0d488b09e0f2ba475e8b15011a022c047889b1e0e2c32714c5a316221814862884d1456267c03680af01560234045808f22d2385e57a8e170bc638a28b4c5a3162216147898aeca18b168c5888ae90ed235ca78ec60710a13c4e30284ab0b313c1e0378e1716013bfe2c28ce49d871b1436582810e3d3a9e2578ce480db3c740368ae89cff15e43fb4e338f5636b26d4c0e106e101b6416806d0b6a163c4448da9162938be3b5884f1c0b0b1c3f74e018ab6431268ecd8919b234726ffc21f070136a62f7806e9b0b1d8c6f5406d815e02ac046808b011e2bd470b806d161a178471441a1947228dc4cf8d031b521662036cad900da2bf46dd8d0319d234ec57485a316222bb40d087631ae722745844b019cfe3cea0d0c4af1c1629e4427884d0d6219f433f860505963812036cad90b1e36147178eff15d222745848aed011602340478af51bfe3af458a85a3162220cc50a8d411a0633a403691030342272c42887690c0e45a20d0ca151a06168c588918501c2284c66c8ce9011602340478f3b1c2e2a4404f8a49080e0ffc57285fb0bf205b418b81a110961d4c3b4859b160a384c82585171c01068650a8d030b462c4404f8a49109a0684302806713810c5e054885f1ca61e6c58287470a2e35ca0d0ca1319b2286c76d81a11dee18cc58281ad216901b62d18b111066284c66c8a1b1db62854681808b011a023c79d882d1c2e163c03689cb109a060c3028e3315ea20a47538b011dee33840d683169c6702a42fd881d06a23c1a6c2c3f91dfe2b644168e1715ea168c588858f01520234045806b00d2023c7618f131066285450d8ce91a06350449188511e76181c302863715da45a4570806d1612227421a8351103a17ec4148d8502da2c0456e83cb1e82012c11e81fd04d501b657a8e17015201b43f48753160a17e428b84bf1c661b1436588291d0545a6548809f149249d43b84f1387f23c4a77fceff07f23b0c3a78f138b46272c5884eff9e262b643a7806b00da168c3f487951dfe163c7178e1715ea02a4046808b011e20dc5098cd91e7618dc2fd85f90a2e445440e8ea79052209c5808ea7162944560658f0706ae26b278dc101070138be56c839d075e0ec45708add044a38ba77fc82f1dfe068657a8e170c5a286c76d8ef7142a340c2d18b11011a022c047884d0c0e181479d83171de6068277bc54d0ab61fb20d0ca1d1a6a284c66c80a9011a022c04781ad0356068443087a31602))) (q (q (ReplayFast.packedGroup 6 0x1c449a153c1869e28129dfc81d06a60d5402353bd90360dfa9cfc68d048e4e7a9ddc68d0dee1c04383824ca7731a3438393b7843232529dac49d13454ece1aa835327314ec62ef929ca75f08841c14a6981f629a29d6c7010df61a3439046518d1a1c1c37c464f8ca2193c7f953ab87fe488c8e283d4a7530ffc7d753a780a60a1a9d2c65d0cae16a29d1c329050d4e662718046a72b4e549cc53a1a0ee1bf29cfc7070df94e7634c87010f921f2c00c539b89c61c029ccc1bf0ade0c449cbc017003628329cac56f037e0c4400c53938faa1f4c76753919226232a9c7c51726554e3627184e5002e011a9c5c01b002e00645115389a6a24b1437085d8a133180c84c4a8589f22a1427e538780f212f42d4538580ea06349c1c5830ce94e0634c8697008534de1d8804b106e34dc0974cfd8762012c67e537f8bd24cbc2d6537d844e4a14365531f8c7a4c7a6e5c3bf1b954dee0fa81ef05154de61aa8353141939962c28e64806b1ed401a502d8f5a40b272ec5851cba20ba9bbc0f706f94dd640487ff05c94dce211842100f14dc62fd85f902ca143c03c4ecb929e242c3418eca98770ea458e42b585aa0ad21ebc3db07ae0d341a78403080230ea9b7c7ad1dce228a9b6c21706f5409637c90250df94dae51c8a3713c2242c1e8872ea6d30aac00c53678d02303a9b2c4e70e014d8e209841100f14d8642c935f883e4d7620e80789d030dec74083809bcf21846938de6a6b728dc4ac8f56a6b30a8c1f753578f861f1400b442988521a6c34e89c288531d143a5830b0f8643ba034c069085131260348c48a4df01a4937527780d249da942c06925094a2e034928aa50f01a4943401180d20042683c0691a0d472603491c89edf01a47b74d1180d234427f1c0691fc53f760348fdc9fe301a47f84fdb80d23f6a00cc0690031005e0348016803701a400d462780d2189a3c8c0690f213d7e0348f5e929701a44a5442780d2109a30dc0690c3532760348c9c992701a46494c8180d2320264bc069192d014e0348052990b01a4642407980d201e2625c069189530960348c24989f01a46275355859e48829a9c5870b1231b29a8c0691fe6005c00d8019008e1bea9a7c0690c32185403c40ad8cf602b2117c2df045d4d3634c8697141d4d2e3488693141d4d261708380a1d701a400d90eaa68f01a43138794a68b15042a185b0a68701a411290d70d9215049425341994a30c471c8811072d4a260349288a67f065c21a533d85c60b841c1533b81ee0ed479f533980d230943a350ef80d2006c87753378ad24cd63008ccd0bf24cce0c592d4a467115c1f7830b10f126960df89a49a8711045ca8f3116fd25261cf823d0cf2082c35789c913a6329461888bd1292168c36c8393072e48cc133836906da15640d482c702fe235c6a15331861e0932997c0690c3e188c03c532d8c2a17fa995c74b0e8a0c2c158532980d2006400b801b137d4c9e3a287490d3a4c9618482b080632084018532389a63ddc4d585c4a643008428982b2a63f01a428780790c26236e0af85fa82a7208438686f881b3311445280d902a6236a98ec35906ae27fa98dc7dd10f14b560da92d49007200c33a5319831a075a98bc75316c14c560df9306a6271c0c37c5311895e13ca987c67b1c361d6479486ad1c6a060c16590f4a61b05941fa530b854e1d1a984c7ad16c14c1e0db85faa60b08f411f820ea6071a04396530185e224a470952ffa4ba0e4c1ca895d0166079461f52fd8cf6303a97dc58525f30d1c90c52f78242024297ac1bb01994bce51b8c1ca5e311041a3839aa5df22ec5b152ed848e0a32975c5e10ba13a4e7498f28a5d30b7c1f752e78c62218c0d485c6a5cb134c971c7ad1b0d4b8603485170a1e05940b680791892024a7e0c67b1f814b7e2698d86a5bb0d1c5a852db8a6e146a8e9d1d310994b6630085f9031605ba96bcb7b0ec62dd296ac0c702dd4b4e5b18b5716be3be45aa4ecf80d2005c76752d18cf21aaa8adcb6322b62d7a967c11f0ba94b368638e88a59701a400c801b002e284294bc74f0e8a323283bc30f1fe701a483b4da3868e368a003c255000d003e42d800e8a0b1a6c2824e55867e39527e1c7231f8538ee3ae8e3a8fc3205c7f946ff80d2061c03c46fb8dfe1bea3efc7df01361f827acc0a71eb14976408925c9cb319e472c400790b6001a917c02b245d25ee015897aa2bb00fc8ae400f86ba003a464c775119140fe01e903e8a0b141494b51f5875a47d272ac3a11ca901be24a806ea08b29dc82252958cf64a52538c78714e136f63408dbca4d31f2c9344fd9814e3f627fec03f1ff93f7e34c8fdea51b1a7494652438fa2490a870c5db224542be16190e0a0431a448104865860e42ba04fc565013d1ae635c8864a49707b49255065818e4192808c69520214b260348019002e006c4e352c780d2006400b801b14314b160348017003600645584d4b80d2352a83bc01920ed4b0e3168fbaa583127436652bf8d02344a95ec347072d4aee2208ff69e83007410f8f40a5534aa442c52b986ae207295bc3a306d54ad6069836c811f465c04752b383fa491a958ca170bf14abe7d987eca55b0dd440e52ab901e166a954c3f9248d4a9e00f816ea54b31147ec4abd87fe2af2951c0e107420daa950c3a11ce934ce21d8d32a53f03ec941c3b906fd) (ReplayFast.packedGroup 6 0x218c51c8f1f0d562e2a4a4c949172e218ca3c8a391e3e510a94bc841107207c26bdc83f279a0f7c42c8c79142e17e498a801908ae113421d9297172a1274316942b172d346668c8d7b1809346661d947f28de284c68c8fc4a52f20fc63c9413262a006434c948708ae4f341ef8859142e17e4316844d0622008421d849d098201dc94b865d28994a5e0fe8b972916218c94b8a391e3e1ac45c5544d83fa18b421d870b046234862d680fb289a30046908c04a89b2b545cb8d7b9a3e51fa56acbe318062fd44318d65015920fe63c9413262a0064184831128d61a4c3608747289a285c9e685f915aa05440c48859107e35eaa49cba917ee2fbc5e58bfd26462cc26bdcd4b00320c2434981fb10320c4401085c91fbe0d4c19e8747087618ec22e862d0c6e17a444e9493105e35ec5098d191809524e5fd8bed174e2fd45e48b2f2647044c9914d7b905e2854509895919b2218c5c08d7b16d117262e484e6a9232ea45fb8bef1796449c5fe548f97ce2fe45ff948d87464962a26c01d291950be79a942f10c6513451c548d8b5a519c9e65481991a52045f2548b97ca2fdc8d48bfca8d751aca44c69d28e551ae04b8021003a4f340b780750981504e63c802128d6504c34986c1290e00640b581bf0bfa285c28784bea90f0d5c1869485855207eaa41c45708b20062a40cbf70ea22ff2a3fcc3b106151f66dc8b96a8f720bc5c9547996862f745ef91ff28ef39bc78b5475969e30145f88bf917fe3f1411e89c9194a3102a39c31106121d1aa38cb4f18062da41d68b4f17e230d4601543ba876300aa37c9c918be336450d88631062300aa36c34720b151ae01084bf00ea14d456acad528d306fc0db85fc95ab007456a5467830e05ba63cc09918f2026ca338462914f2f345f888a71755519e63c945f81360264a2f546397ca518c5fe5465868235eaa31cc3717ed51865af8b5916c23ddc5aa48b997f62fac5d28bc709a622e258ac825162a1c02a2fc88908b551760a5814d031a0412a2dc6810dad51665db8585178d515e5db8b631a1e2cb2a2ac42710b1514e5b8858516dd51466028bf726de2fbaa25c46710b14fde32585fc98f3026c1ab8c7923a20fac9fb86930d821c443819418a387470ca259449289f3cd4a26cf1f1cda1abca22544b97562d3c5fc8c0517ce2f345f88b3309a63f0c11e8113074a4d044e454499472218aa23c09b01321182a21cf35288551165ef8bc117ba2e7c2698dbca8871abc7e18b6104162d1aa20c82f287f2fd45f18fc1180150f61da91a09a433fa4690543b97ea2f8c5f68c0123fe35947e15439980630144178c771f8950de5ef87ad17b950d64178beca85b50b45b45433905e2f8aa18c09b283150be23f8be6a85b300c5a78be7041611faa15c86314723c7c696882f17ea3f0c5f15429813602641c0810120e6118263cc357013631e48e883eb283e4fdc34986c1284f1c4ca0c5425847a4dbaa11c3bb26d950861dd837aa5c732345ff8beb17e62f845e3941d25c525265f28acf161e2fbc5a68b67067e2522a0fc699191150765f584d317493cd679a8bdf0d022f72a0cc25103f531e663c835701324fdc34986c12832474425e83eb07be059440e81fb00f21bb49f482e528370cbc38f5419a7ee1b043498c7906ae5064322856728221a4c1ab881d0bfe1bb41f581faa83300842fc8507097d4fde01093f7282f18e42fc54159aca1aaaa09c02109852c065fb8b0117c95046415881ca81f0dec1c083b90201503633d847ea8171bb440e540997fa30145fb91a917c9501e5d88bbd176a46a45db53f997822f1c61b8bc498f30d5c9fc881f18f2192c9fc881f06ae17e440e85071c8d501621985f8a8070f7c42c53f986ae4fe434986c12806474425e83eb07be05948b4871f03f601e413b82e4a807192c01084bf0a6a17e2a00c33f09a64b329ffcb8717222e0c5c69127171d4ff65af8b5916ca2d8c5b0912716a94fee19f8c34a78f4f1c5b253f98c9617e401093f78a0e13029e3cb6316c22d746039258a48314ec25f4741a4821e8c3cf9011138d11d60498091012a43ac424885b0fd21f943cd860d105e284c66c886110be10ec31685f90e82227c67b860d236e061c9e3816f08ea07541f7835122514fd641485d6a7e71fbc3f6884f109a15dc0c193f1858e43d29f7c293132225ac04a809311a60acc50582bb00ee0b543cf851b10b217e4965862d0ea6217c51b8d0313c21cc4427884d0306148c87a509b82ca064c1fa505da1362814223905ca7db31b41c953eb854e0ab41578829102e01d428793eb1fb61d143be8543184a17fc0b5816d272e006c96492cb240348044e253eb8a1e0a9c32293eb18b24dc29f5c50f054e0abc68686450ada05b49b880950a7e126a7edc0790a1e3f6a986d28926194fa61868460a7cf06d40638128a7cb1d4433d9058a7c7134c2c284f3131224329f0c14f139a01529e2d3c50b454f7e21e843f18294f7611283b307054f6e4f089d6a7b30d4c1ab8b6927af0ffc5c053d58d1a175c2ea856b09314f4e11d87b10dad4e5e00c9396a59b1a0496653d18ec639029e7c3350e160a3a530c35114c14f368e88a170bfd4f2e30b8c0307460fe404084bd084e2e5a040c0810b614f263e187c51d9d4dde03c937326ed4bb610b92eca78f19d42d4853b0b054f166698834a787)) (q (ReplayFast.packedGroup 6 0x3ad42ff809307be059425c94d8a387005c2b38eb490db18ec22b94bd18c652dca5c4465a386512ca5e8465295a22dc23284bd097621b48e194bd0d8220fc21d93d708c6024c74293230c5a327ca678863146e340c41793a996fa2fd46008bfb27522d92a67cc03296620c2991c86d264552a65fc8bab17fe2fc48938bcca8f32e046028b4f16d253141d69214a7af22748e14e85a6e60d547425323a97a52a4231512d97462d1c5f48bc5225a2caa233d1ff16ee0d041ff87272445119643691c3297a22dc36086b5107e10ec231809b142e119c38787050e264c8c40c88230bfe0544a44846527ad4c8e4a493230c6e34066809478a64718b4a5e84630136285c21d849d076e53ac1fc93730972024c1aa8465019e03b431b932329263bb44318a39146e267c681859d109e51642c294d0a99b2fdc5f78f17169931c61cf8c70a8f32e045fc8bbd17fe2d3c5b48bf1179a0d04a3553d7a7ae3406680947916b1340619f800f16f2514c5bb8b371a022deaa3ccb6316a22d845ab8b3528f22d7a9ebcb81180a2da4a6293ab86824eaa67ac5d90ba21794832446790da52f4231809b142e470c45b86c10876119c40c85f90bfe18b4a44846519ea327c803870722b718dc41550079ff6539a64fca151426340c66c886317025374602446790da52f4231830d0622026c45b883f08764f5c316846719ea533c31b8c9e99eb18b438887030c6e456c67a900688cf20fc45b91c310da4f5ca5e84630136285c1868311299e119c181830d0d821c7c1d98f0929d6014c9b984b901260d54076846488cf21b4a5e84630136285c8e188b70d8210ec24e871108ce53ac1ce83b50c6e5332816c585205953ae1c194890bfd533e35a87010922172427385cf1a79406e80d882ea7af1ad44a4529396ee4a4c59b515b97020d1ca384c9fa99620bc8ad8a1317ee301464f8bfca2b720bca678a1329ca33648ad886327ad53a63f292c4a99f533c41754d5a9aa2dfa85dd0bb16d1539e5be8c03001e2d92a72ca151426340c66c8861170253765fc8bff27522da2436c86d116e1ad441f94dca9c717e4a70c535092612faa6fd3730701537631d8948a387470c22e54db96fa2d941a083d4a9b30b9403c54d796fe3014a6ac00f16cd534e5b8800f16b153463a98bc49ddb2fe45d58bff179a2fc426985850d021e7477654cf942a284c6818cd9109e218ca6254cd8c5a532c4188a1b1426261c66c886317562d3c5998bcd17e244b6269912ca997300c5fa8ba717922fb48ff84d3299339bc6de4a4f80ba293aa63cb790ea62deaa62cbf90ea62ffa8e1c63b23854c8e5da8bad17322ecc5909323176d530e41b8a1b18de52faa60d45316e2392c58d54bf971e2e1c5c18b8d1eee2e42a5ec099142e51a2a5dcb97200e5286a508830a00f2ee45be8bf517922fb45b283410b0a1a0480391fea943284c66c9440997732ec52d5441971e50be8ff8b8ca38717ec2fc81b7142e348604d845a929320742fd85f9019652da45bc83f087652849e6816d07be2164a5b85f9116e114444d862d288122de45b94a1107e4f340b694b70bf218b41ef885907d205941f583cd262a10ec24e94bb08c2292c9f483030126124425b849500f20b9431b8d212182470c38d82211291470e0fe8715238608b2690c1fd0c5a50bc690872104423464a1f4d218c5a19743858d20a85f50bca1d4d2183fa348411654bb88ae52e661092c68bbb17747ea5441893a5102a5bca1709260252a5aca3929633c7c73686ab288952bea5885fca6134c245af54a1916e4c54a508463295e52a2972cbe317ea30045d38bc917da1d6497254b387462da2a20d43910c628e478f8d2d288152b62f394aca96352242d654af8cba52b69e69489236d52aea4493cca953026c958543387660df41bf83f903fa3234a158a2b1e3e34b43589432a94f124427354a5943651eaa51cbf70f5a2fbaa50c63b2939527e1dc837ca93b45c42fc542d97ce2fe433d942ca93718e400d546f8e1a20840095405802e008a45bc8b7086651a4a028639289f006c2614ab9847a310245bcab9079a10cca34883f08760c44186844d08ae17fc2fc816d07be0fa40498859116d34666038b9298f3253c71048b7892a31e424e862d1a3218dc45b90c11f9a1c6c4a48863284228e40fe944e9f9b2fe45ff9413179a2fc45d589c9194a3dda45bcb97116e218c51c8d2d105e44ca68cc62d292a18dc32e866327ce50fc1ce946f0e163cd4a1d8d190292033c5c2862d1b722f9c6028bcd1f9a1614701546f873a015494c8d19172550fea37941310c628e46968831287d525641c881c95735254219946908c610cc61085ff0036005c55c84c4a933494442c48b7986e218c51c8f1f1a5a20bc5f18bf5116e2fea61bcc031b8e30daa4bc18925a930de5f38bf9186e2ffaa4ac0970866523e94b85fea917300ca478b68a913030ca335487926a2052a3cc34728d71614680544d818e4194a33814ea8872f945fb88b717f950ae646884ea82b22ec5fd54139f8a301294bc4c3098e007c55c4d7b80ea01dc21a4c798922130a41fcc79262a006441f9297291235ea94bc6930d82521a6bdc83f18f24c5400c8457279a0f7c42c8a170bf218b41ab83cd089a10ec24e8d7b283e4a5c4a4cf3512921c54a098be5180a2fdc5fe88630ea25052a09cc8d172e) (ReplayFast.packedGroup 6 0x130429f85f8a2df2df4220943a9a3f082c5b348778c2e3752435c01702dd1b8e3068dd48cb30f7432c91710982130c03a853f265a48742fc816f10d61a7a32cc8250f8e45c426084c310f201d403b932d10121934325816f1e0a007400b82b706261b8c40e4465841650321f3cb8b1e522e3a1eec43b08ca14fc8b783dd29ee007c2498491092a53747ae88770d821c3c38287131a3e1f7ca8883e7003611842088f310c7218042b883eb07d215cc172881d062a208ca14865893032fac5d28b49178e51644c08b2ca85331c44308e6f285131c663887a30f3e2fa2a14c86114763b6c3fa8beb174a2f1c6c08bf298e32fac3d68bf28cb331c45b443e780aa180c21d83032a820f9c1fc83df2512107440e86011076208c41e862d0cb204a40a6949310a228ac5128e6d19b251844318c70a83718e42b84d1faa8e207caa24c7197e22eac5ff8bcd17f22d3c34084d30f3a0cfc638487386a254ba234c70f09810f76232861129ee21dc25d86c122de53747ae84950922124c232853f0c061274aa5861300f221cca0d950d08d220ac40e83e907ba1804aa0949a88d3007c094861300f2180c21d870700aa347caa0801b08c218e4aa686010ae619941f583e905ca50a4234945d2a55553631c86010ae20fa4aa4554186120c0c1724d1f8c0610ec1ef92890c023fe47fd862d1a3e54f2a86cbb917ea2fec5e4950d180154ae7fc8ffb2a7a285450d8a1319d2261c66c88612a821e7ca2bd457178d506e31b860107d60f7c1f482e5103a0c0c414941b08c121ce309801f0c06115c2289547003618041f583df07d20b9440e916906720a144398827281e15c409481050cca19b40a3952d2a5651faaa5c8770d8245bca7b849308ca14fc30980790cae18041f583df26e9537624a84930e9651cc60683eb0c0206fca6e55498dca207273ecbe317ea19ec73e554788ae192c00d55458c020fa440e554387462d72aa0cb47174641b4595553f854e1d2aa9ecbbd19e62f32a9dc571003554e638884c0aa6f2fe45ff8c031bda30127aec1bf1eb954d6414881d06b20d5c7ea5085a10a2f02a99cbe927f62d1aa38cb69067e51c2a98d0650ba554be1ab822ca7933b3c9e485150e9154b65fa8ba717da2fec5e48c011d823a8c7bb552b942a286c6818c6f2a4253eaa94cbcb16ce2b745984ed98c8e3b62438c35110e1549ea3982a70e8e1d2ca92c5150fcd548e77f8a20aa432e3c7608b9087cf0f9c1ee82e4aa3f534c5e6551d8be21d142b787e6aa3716846ec551980820a1aa8bc60d1bb154565be8eb316c943de35a88251dde1c1c62b87d1294e43dc3805513874e30d22eec01f0a2e17728b7d16f0cae1192a88c61300f1542ea8594c71099543e5dd8585179545be232916f29ed54362c28dfaaa032ed4a808bbcaa173acca84cb631d822d82a83cd4b0e015416a73947929ea534c0078eff16ad540e5158a251a5a33644178861180554068ff8bb2a9ff06540cb8380a9ef119430694f6a9fb2dc40898b1aa8c351845b154fb97ee2ea45e58bef1eee2ff2a7cd37327b953de6ec8464a9eb2dbca298ce4a9e734b4a78d193172553be0fd8092a9db2dbc5de800f16ad33ce6798e56a9bb15bc00d54d99dae3ed404854bd87fe2d4aa5cc0cd0121513e7ff8b92a2ef253c696883116fa2d2c8bb8bec90ef11943068876a8974dcc1be4e438eb2390a98ac01b0032005c50589c50eb2371c7de516f803e124c2ee4b158a7e1302009cb1500253d7604c81b7142e180273ecbe3180237c45fd487788ca21b629f84c68bbb1774300483f97762f2c77f8c008bbb062c0db816e88cb10ec41f846510da177435a86c128e639f425d931510ea21dc8e1809515721c3c38287e70e8e0f9ca4a487790ea51cc63193710bf6025415383df07d21d1c1728d7d0ffa1b943f348759eba21dc43a874707ce20727aed3710bf60a9c1f4874710e635f273ed4e3037e21b423285dd0d6a51cc8b7883f087653847ae856f003639f455c54158f4636ba8b7c5dd0d6a21b4232916f10ee21d43a383e71af94e566318a1890e34a241c045dda89621c4436949d282a119441f9315238618b421d91711eba17fc3cd856f272a0fac00d874b14122ae433b88170d2a4b244338a391cda35fc2ee938aa8974c54436949d282a114432592c6a82b21b4232831122e23d728b7c83f08ca21b46318ef308a22862438c86d08ca20fc21994691d6a17e44388f5d0ade513a7aec74907d617fa438c311181a024a436c86d262a119435a947310e2118a55cc017264521c698a846510da1ad441f863b28e617ec55c816f00e64c943a3887108c539f63878e7c95733d7400b48b7a9c222dc25f486d90da4c542318465262a21b4611801b293a21dc8b78ab9098121b6232831122de21b2993cbe318063004a0a8bec9feb0ea45934ab980ee4c9a45bc077265521b61888ff5264d119641f88b708ca1ad421d886d09764f349eb816d07d2207443a93230e1e1c143898ab8a6472834316944a90db20fc45b86c108ca4c8ca5e843b10da1c3c382871329c23ad4a5c8ab9003618e49eb4ab9941a282c01189c3138e2ae4a68ce6f23fd52e622894b890db20fc45b86c108ca4c8ca5e843b10da4f5c31691c3293652b65078db91419512e4318db7141d4f5e63194b70bf121b6228886ca647026c1848303142e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261c6378cd91b1256a44ab95c7183a022aae3cc0527b23552ae2c0c5002e16b432f9156ab8703e49bf51138a2a444aae0cff91b4d56fe15095bd864a0b92addc3472aa70e9caa955b9937e567e2209322a9ef4da4a7750db8a2a436a847d08f1721455eac485f7033201e4150832305c922e68b784c50d6a567c45c87071dde1274acc858f097a4dcc54a900729ae539c50a8a1b14263fe46818d4112b2261c66c8c312b5253dc2fd862d22ae504aa7bc3f910a2213c2988a9502a2255c6aa818121e22da4a7b8b50ab33538489595989173567c8b784c50d6a127438f958b097a22e28abca9507f2033c0c9843705aa1d1c3cd901910be52ca80ccd3f21e22da245cd373282e55bc274949710562074ada85fb11720314a094d55909e214429890f50ed60b349238b62917356d42fd862d282e163c1fc835b2aa21e6c45c8a8316162df45d38c0118062fec42f84411bca28dc51d8d0312b23b6c8c393f329b614c48ab48b98c5a1974094858f07f216b40c980ff086e355415d8049105e22e45098b7f2032301245cc82f1172285450d8a131a06350476d8cd9109e21448a3885f0a622a2c5c08b69296656de88f90f4a92f18dc2ed9496ab17538425f88b70e8a1d2cac48075003a562c04c87e6ab6b062478255b18d6a2072acfd16f098a1b0435a8d7b0862567c77784bf2b622074372874705aa01e407e818906fe17ec1ce862d172620dc5098cd92b6556c640c835306aa5364ad8559f9af645bc26286c10d6a567c25f55b39f9e2e5aacfc4311af6505cab7959f06a60d54ad8c093258d567e40e959f105603d493254978bf6525c2e955af903a3ed41aa8a18aadf505c31e956f0bf5505e28a9416ab3f53bc9b482d52b3d53be3a3907729de1f9aad6c63d196145be43e916eab4b3ddc5b855758bf617fc3258a16a5630f4c0d2815885931fd416487eca43b0f641ea82f3053545be8b7864d256248742fd85351cce21a48b7864d0bf6057c90e853500f20aec1ee84c52aea4ac4733879b036a06bc7c180990d6a127440e94d9067a53842c784e90b06333444486750bd22e545c9882f142a286c5098a1d1a0635044c38c6f1b1234d44ab95a501172db45bb8b7101162c6aad2cc3b2b5252f44e5885117221da487a911f030205f45ac922916314ac63268099256155d63268099243a17ec29a8a170f82399a8b7c4c50d6a0f74ad284bd0c7617eca44926522de308cab688892ae955b600b81632ada01e28b7c63b110a327c412888922dd4ffea5e8b6aa2df4ffc5fa8ba717da2f245fd916f1eed56ae3a98b8eaaeb55d496355a99972295aad3ca1b18de38e2ad2c63b29c5568e07894deab4301cc0b1959f81260ac2acec0e11b81566e0e78146ab33538445b95890031565e9c8820eab2b37040c08ce4ab270d1c4ae4b15a58a3f7c5584877822e45722e5d1712a9513162e584c50e2d03060608042898b131458a8877293a130c34fc65d0d3d564672a8b2eab1f2ec492c8bb4ab1b0ecc1bf558b82de4da42b785fcaa9b562428795510e8e0a84aa655898e8a0c2c3a555878d2a1f54aa88747054255342d65585983a2dd2ac1d5810f463eec5bd55819f762ddaabfcc071061480600b92cb259200649009396aafb0a84abc8092aaf7371c75b5579848a07eaabbd2b716c53ade00b8eb6aaeb1f64aa880929d6f4b2c9648019138a3adc011557397962eec5b38d0f166155c610a81faaadf025c3f38e66962b172c58a84c50e2d55b63ec82a10e8d55ae0b48090aac71d8c911516f98de5292262ceef0d2a13148b884c128521d1499680750faa06e44354dd59baa3e0e4128f829bab1a54777864d10de490c4128747060e4b12262c6951dde3754262843300ee1d2c89593692655327e43c955f0bf12c562e59563162a45bc24e84c3293a4f34ab0862d0372169426080751e0a327ca1c556988822de2ab3c22106f5537631b85d0a86722ec5c84c9fa8123594a19882f142a537464f5433a86635ec1be8281070155962c29058aac7172c3905561a93a4f3432c85acaabf15a450b555d85aa0e02aadd177147155668b8912aaaaf2e046028b692aab0ffc1ec5553888230d2aa8c69d26d21d1a2e5cb150b95553e34e82a50e95172e2e595390a6a130ca14954b282719742d64e6782be05a4a0980788b97399c2e54c7798ee3322aa6c079056203cc049554b8bf219642ff4e67a2e21c743df8e66a827420404852dda9120e028b7c63b2851457e5e58bef1bfa2ea254ac33f25b91a7e9e6915f0cb306e4a4445cba2de21dca4e862d0cb245c426084c30bfe01d442c889302a23f1c1fc8f470186457c54a870b0d3e172c4154a95952a0e745cb8fcf147228dc6968959106e3d5c5be4d2b873a34aa8b7c65928521b8c316849d0986504c385916f2871504e31694132a8b3594a1f95450bd23fa26b2cb7d17c62fd460087591f7635947de5545a87e3fa494e8ff8a87f50fc418952f142a537669d94dca827300ca098b4f18be0e9c65a516fa2de551441755479fd220c2aa2ca15142634ec66c952b29ba218aa97c44116fd537622094dc98672dfc6008bcb16620d1c220882f1fd230cc62e552b96fe2fbc8208bf6a9bb53745ba54f7868e11047ab8c1d20521a8c8888d27080611e401d88b0a9bb3f045bc545d8bfa19d40d794aea877176c69e5429a2e2) (ReplayFast.packedGroup 6 0x34fa8b7d3ff10a1022ea8b808a8d1737a4a9044c5970a3bfc5c3442781224b1a045c4c5084e1c1c381916f0116216444a93cb29c21a2c5c9469f905e1e7ca71468b972e1a2c2fc4427a2de525c262808b10b21a7c9ad84bd084e2e4a9adcc0317ea53849ad889317254d6e5be83f917f617fc2fc81510c5a4d6c729469fa2de525c262808b10b21b0435a849d11222254a5493cd0d3e17e427f8a17013256d45cb8c71105e285450d8a1313c2261c6378cd912ae217c5c795c9171952a6a7095032a9a52a2a4bc08b292e55be44a8b92a92f525c26287070e0645bc04586b510b22254ab793cb897a004469593caaba71e6c60e53cb97022da41a093caaadf53843a2879b172e54dea71882ea92f13148b7808b10b21ad4a9b87112b1612f42138b9310b2109c5cb8b6b10b2109cab7911309d2525c00895d1980e20ac418881d142656d466c92c30bf5573e847885eaa6f224438f54aba07e1b62863cb971a572dac63cc00f16a5022e8b784c5093a022c63c8d2b0e061c4486394ab2a6d54aea668e6f2a55573682095a6aa6f52ec85594bb2b9a571c7fd8a151436284c6968d0318de336494994cd2a6e2fa45af84678882119aa9bd5372b4d5736a5d8fe9105e286c509898718de30c489692932a6e2f0c59495cb822640a2a9bc82f1426336482054bb98062fe45f88b4f17562f3434083a709a652ea863d537218d40c65be8bf516962fb43d690311e2d556eae58b77168a560422083a72ab5572ead387ad1d19569e5bc95bb168d52eead38834a18f022c2628d2b0e061c448b788a7218e572c44e88a7218e3fec50d8c6f25263fe422094baa18f2df45fa8b4b17da2ee45e483471e2e1a042c290c6ab9745bc04584c51a561c0c38888a718f2227425f94e10d821ad46bd8e26914f2e045fc8bf1169e3f8c1a3823d0d02229c4724cd38f5a334c6bf55c98a8e36f445187ad0d0247fc01f82330e6a06b417b829303c623340fd89bd012a18cc05884d314c64572ae3c5e9253957165c795ad8f5a2e32695cc79011645bc2628d2b295656b2ad9cb81180a53145b494b3242941b64178cc720d952aea559264ab5b34aca9bd4e12a0718dc2fc54eb8ea61fbaa71ca1319b23a1660e8b6a9c4f53ac1ce8831142633647e7862d0bfa252496e4d2ba9c656b425e889f0d821ad46958b7d1806003c5b28e851c4e283c31c8353142e552ca6f4d2b897a1274a8184bd0b1e54dc9b98e270c5a18e445b8a17147234aca755537952a401ca6b8ff92b32567c50a8a1b0f3e340c6a08edb2b52451c9f84e27897a3a147138c9d129320641a989489c4f4dcca578e270aba52dc33a835308ee0deaa81c58f16262a2c5c08c05169e2eaca629479074e20c44e5937326f254dc50d8401080650f44c390f5166614a483654e3ab5a12fc28e86c1093a538c97fca8315962c2c5be8bf51802300c5dc8bfb2a1a2f24a73834708821e7c30385852a0630747d79187147228dc1fc8e131196267c4a790830b3a033c97f839d0705538e360849d2b66538cadcc62d1b6e22de7dd88b716f156ce6028bbd169e53147f19479074e272c6e0937907f2033c1c055ad8e0e410caa690aa8d1718b4345882eab4b2cb43a98b2aab43293cadb559f96f6003c5b153f18ea63ebc760879f0fde1fb40c1852927e156665bc800f16c1561e0638042a62f4c5c5b14a0193122802453cc6f114d31e60458c78aa9b31c48abc82f1436284c6378cd9183a2de45b68b772b4a2dea80cc1bd203142ae5be84412995410ea548c02a03306d42fe4fe3a1562ef26aad58310bd31e604c8a17225522de7298b7a8117022c44e8d55098a1ad445b808b0d8231e26aac4c5116e12f445c808a98f3444c63c87472aa235542fd865d0b5a55349634d55ab423f8c150886a98f31f1496348b98c7a17ec3fd8e66916f131404586b529c222dc3a2874b0f8644ac9b4408ba2de131436086b51172022c3838eef2b3212f463c8d550e0e3bbc44f88192032401ca738a131ff2336461890430e8e5544962830722ae55349d685fb0b9216b2821c7d50dce4ca46d19396a03320647428fb526f24efc58a89bf141e270c3cd83a720853556777889f0b1e207437287472aa20a4c80c8a95200e535ca738a1514263fe46818d4112b23364ad491570bf618b46aa8fbb2652561cadf954d0cbe066403c4d55952a2c4c5c08b692aae0ffc75981771aa9455ead080792b7e21aa80cce8529be03f40b789bf141a567c2fd4c79898a1ad48b7808b0e0e3bbcacc84bd113e12748958eef0b06163cad6863d263e17a42fd82bb1cce05a43cd86e501222074a6c833d200e535ca738a151436284c7fc8d031a823b6c4c38cd92b52255c63c8d3f10c230745b68b3716a22dec58d93f31c6623540258769219613e263cc33d2b522e045b495c7223e3aca046c62d2b65022e8b788b9098a1b0435a83dd093a1c7cac584bd2226227cab7808b0bf618dc415881d2b8a18dc415881d0c5a444c63c835b2aa200643cd83052b7e01e40e9915708f6033c1ce901916fa2e9c5f68c03011a2f2280cc33d1a7e40649ec8c0498f33ed4adc93788117444c2c7948924ca53e42d6882b0bd2207402980cb1e0a0d6c0b981f52aa200643cd8305050e0e740458b7d18062d945e48b2f088230740898c791471022e54a882f142a286c5098d031a82)) (q (ReplayFast.packedGroup 6 0x283c4ff8a0d0f36327e1d18d3e88eb3bbc1ee88251baa1f447b584e688cb08c434a808b07ba11941ab95e91fe11196118808b244a1c1c02a8eef03ee1194890841507f2107420f83c726e201e4316865d0cc618dc31e84bd2386440c9c59299144239544f844658462022c912869508ca1c1c3818eef03ee0f7423a862d193e14d42fb8ee510320fc41fb82d500f2104c0c992c7037a52e2772cd7d06b2283c0118a0d1ff21d063a08d3e993f3ad43a28a0f2b82283223ac2310116489434a84650e0607dc3838c630bf24dc40238a0f13fe010c01b896b1322008c5068a091422538415d82a71ff63fe419f858f0e8e285450d8a130f361b946818d411db633646188d3f0bb238cc3518a230c5e4fcc60a84750ed231142f488d513e111961ee88250fa23dac87b42319dca022c64f942922e244ac0fb870b1d6a1194260807704620d5c31c9602a91b10144584465893a119264fcee5011607dc1ee93cd02d605b464f948d0e425524a14560f8f3e43b2b06ce530f3e3e2ab05c699257157962b5856f0e015526123869906ae18e400c9603055209fcaa4548d893a4f5c31695e4993f12744128c9f0c8e192ca53948d0d3200643ee8b14ac130d5cb01c699290a092c00c55e5938a008c50591a914193b9604581f707ba1ad436087030e0e57949e684bd02d605b40b280792c0655cc40e86ed2c0a3b92b03c41d10b1581615181fa9dcb55cc04a93d70c5a3b92b01c8250c76327aaf2c70701161ad438186c103ee538475a912b0bf218ecab9862d0c723b92ab9c81906ae57e2772c81d0dda5214af28a0f0046282c7fc8ee49cf353ec73c9572ac031c142614465941e27fc4e289c308ca282aaffc2730625523650789ff138a008ca468a0a9a3f347c5a655fd91122e4aafdc33f12b957e60498095012253a2922c6872489478e5fe879f1809421e8438b969f8336745334f859b022e0a219c9e10e5d0dde15783f683ef022c1ee8351086607dc29f85a7269e4a247c2887083ef022c2198fc106a2179c8db80f503ee507c8f141f788663f042f391b701ea0f7444095c7011657e46b5849d22e250a489595030c5a18e40fb88972b5d07de0298d6b06a24a3400c82a907de0fe41bc8377112e525438d9493290207dc14392e3062a3f346388f62abf30d4435a86c1097a207441e928aabef0d44207943ca7df34fc5064fc188664fbc04585a51f821974a1455f5939655eeabd8b8aabe318b4af84fc18d82274e25e887091f73f045a58c01174e2f8c5e48bf5165e012c33d875902261aac09788fb13a53f064178a151a763f045a68bcb175257cc5984fc1abda3f04af7cb27173e2d0caf98bc0abdb2e8c5e28b2b2be62d1aabdc759171d4fbe21985ad01ea033c94e808b07ba4fbcaf695ef0e1645c4a14912b2a0655ec5078a0913e2270c51195f3822634daabdc639101255eaaf7c3dd011610cc6b595ed0b5a4fbc07a849d22e21c84a14912b0c5a18ec31c95ef138a28440118a0d08ea46a450590110e8957be1a88699042e091ca4255ed8b5a4fbc07a929d2bda45c438e8053285244aca81862d0c7257bcaf8ca0f141227c44e38a2302263d52af7c351042e0064154824506560fbc1bb8286abdb1c5c9f7c0f501fa163c1a886c1097a4a2c9448079073a0fbc69282a7054605ac5078a0b27ae18b431d8a0d27de34fc01187ad0e06271a219cdd90865334e5078a09138e288c5058cd3141957ae32e85f8abcf0e040a1837aabbf30046028bef17962fdc5d48cd3905e1a0466944338866130aaebcd03285555ee1a886990032092c1549549aa920c4a656ccad1f853cc65078093012a0244abd4d4395ea22c2219c08b07ba10cc75a83510d421ad436095d70e1e1c148a2807529c60fe47988eb51ad60d4444095032bb617fc1f295df172e31c45c795e710c22e446a18faf209228ac7368c40abcf28e451b8e6d1a0653ec4518faf17d5575e36086b501160f742198eb51ad60d44aeb84bf00ea3c6c8b495e6abd31b946be55e78d8241ac44f5485a90a0062af2ca0d290a4e5aaebc08b06a20f7421995d72bc71ad4a819410abc331bc78b55df846607ec50c4f1b86a2103c8398f1aabbb1f047ed55dba51a0254aecc7452b121f9aaebc63b0bf157567d78a2b1cda31045c6443386a214d421992890d820fbc692887102da1bfc15382a3296d5726aa585acab5f024c04a809124011b8e45d8b748117022cad785e7236e211437185caab5f130c422c08b111a2112776c23d167134067768bbc908b34043068844aa2f003c5b18b5f166a2c6411e87a3074a39ce2208e7318392116045889b108a022c389870f2a2e431aac5d54b279a285c4a4c09929112116045889b1a02022c382870f0d6a545c4a48e9b108955362c180990ac252ba422c6c1279a44acaa5958b2b6a16b442283829d3756248898e9a9293022c35a8d012a9a285c04c85671292562e35a93cd103a522441d85acaa9b20e4ad74d0181161c1438786c10d6a545c8a28dd92b163402a35cbef17fa2d345fb8bcb28d62eea680c07529c2376438987050e1e1b0435a94a92a9a3404a7094a90d820edcaa5837eaa9b01d4a5487130e0a1c3c6bd954d1a0320744118d00aa9b52a4aa58380aa2f220404554e387020dec1de8100a95317fc8958f04a92f008c6f68a0aa797228c5fa535b875a) (ReplayFast.packedGroup 6 0x417c2ff83e307f211d4a0f862d093a11a438a873d9e6a5644638885f147228dc78f8d032856510a38ac6b5292911a6214808b03ee08c438c905f0bfe05942348077113210e223ad05f1d6a477482f862d0e2a11d238cc4290462022c1ee88590e324f5c87b835726b11c66440905f22561cf438c8475a0be3ad4316849d141625ac4c88a11004628343cf875308ea56bc7df960118be34ec504858f145a27e49f944759d6a2834382871308e91cf682f912b0c5a1c5438cc3572b811c5638487151d6a282c5068475938e50944e144298462022c1ee87190852318c2fc85fb26e211d463e816b07ca0b7c3e0881f10f21cf4a4a47c18a6a11a428a808b0f821a74b0194f68f8314d42348515012639543a386b51e6110a6118888d07ba022ca2b84290e3208c444083dd0116515c3e08f251d6a50c4798c6952b5d3c968b887c187ba022ca2b823103ee1ad43829113286253841f085350bee0fdc6be9363054e20ec8a181931a211c66118808b07ba3dd438c88590f82318c2fc9371012602541538d7923ba39563f3870522e11f0611888810e320f740458f7504621f048b88eb50bfe56bc41086951e4a1d2a3e0c71907ba022c7ba82310d6a1c148898e9b0bee0fc41f98359055a02443a1c89b258d1c661ee808b1eea10a6118870f011645c475a8095012644ac44c92c684633954118808b03ee0f7438c842928ae1f049408f310e863ad42ff8093012a0f943a4886f0fcd3cc624e94310a6a4d7ca2b8cd118ee3cc2940c23108521f041ee808b1caa1c64a2b849d25021d0c42c8eb51e614a0611887c11caa1c6488992812bb221bc3a252819caa08c421487c107ba022c38c9457093a17dc42c83f106b23cc23e0c3dd0116395438c94570c5a07dca0992812a7214d475a85ff141e27fc1f283a30e921e6c3e093eea8af4a342fb83768e87206c2fb8742a827395404583dd1eea4a04a9c85351d6a3f6e44e8a189ca357747ed8e51272d3dd61ab8f74a50308c438e84298e32395411881f701160f7435a86c1222610a43889281286214d431d8cd1a86217dc1bb91130c5a0f841fb82a7055a01e40c9941319a2470aa09ca0f13fe271c0118a0d07461e8c69f43e186b20f84035c09300d54a06a2b863b0e8318b4aec85f707e220641ac931d141e008c50683a30e8110a636086b50e323954118808b03ee0f74a0992810852515e1ab82af1f1e07ea214d11328ae18b421485350bee53841f883f306b20a9c03c86372b8657c2214ceb522561d142148a0f13fe28343cd935aa8af18b43e0864d0c8e31dcaa88a23141e271c4e18a0909a620bc50d8a1318de362471c880f1bf9504e35a87191caa022c0fb83dd0c7650c429a85f729c20ddc31694131b4f0d641f08a0f141a3fe46d38746a82750c42fb83f7054e01e40c99412a86317fc1f2874aa50308c438f437786ae0dda668c1bd019931de326835902da290c8e147199caa08c404581f707ba127463185f90bf64dc423a85350a2a05ac15394310e3254e466883ef06ae4c745078093074631da668c2a702d6318c63e841105be3344a77869d2b5d33460b5928121d6301c63bccd11d6d1c66a1881f71caa022c9b882a70bf605ac2fc851504620f7424e871918ee0fbc6bc88730ffa0b9263bcc6318fa104416f8c770d3a3fc47f0801898ef283c4ff89c5138e270c8c9820b18ed50c672a808b26e20a9c63183dd0d6a1b04a18945707de0b941ab832f1431515e2fc85150bf605ac9b882a70e8e41dc6318c7d082255c450c5431811639549b882a70d6a1d1c360823128620b943fe871ea863395404585f90a2a17ec0b59371054e1ad43a390770d82318c63e84112c0a286272ad457046255d4a18862d1caa224cb08cb972bd32e4c4178a1319b25756ae2885eaa9345346394e55811650c482f912b1caa0d5c1ee95492b830fbc154863900315526a2b95492a7201dc0fb808b2862417c2ff8165113a10e2ac8cbe717f232b46025431a86250a2ac7cc7110bd55d672a943101160f74aba816b28ae55248b88c2100321f3c154824506560c4aaa4d43104621c72a2bd43104621c5a9e3d3e7278e34640a39457177256445e454579062285467494572b1e1dc45959259164d52e65fa8c01195a2f8aa18c2310d6a1b0472a94b90e2255240458357103a50c482f950310555526045863b28630d5c2fc90f7142e0a8ca1854b981161ad472a8357103a08c40fb83dd2972552442c841d22b643daaa4c6b506ae2074360871f210e43dc82f912b2a9218e4a425549848a20ac3228ff2a1ef17e42fd853502ca01e2843c357054658141f7823307f21044772cee5180e20c450d8c6f210e31c487b508797e22fe4843945aa973022c35a8e5506ae1b0411881f707ba55d40b594b90bf2192ca428019048a1c7aa5cd57502ca1ad41ab881d104e076436086a1093a14d450b80790136151c15d82a32c0a50641f7823304aa0fe420e84111dca301c4188a1b1426261c6378c3128c22c4419f924700760e4c10881a9121e255c46b82fb21ef2e34a2d8b8e9dcb2fd45fd95d518013956118808b03ee4f5c316905f1d6a283c4ff89c714160e8c31d903b14191196b0380788463022c1ee82311dde48942328357055e00646eac16b07ed11d6045960726e11196118847508ca022c34a81f722e250a475a87450c5a))) (q (q (ReplayFast.packedGroup 6 0xade1ab82a307ed07de0fb801f09261254196873d056e17e239ec8590bfe44aca4a83e324a10ade19688810e7a39ac0fb8493092a08c419683dd219a21cc24982b7012e523a19dcf3529610ade43984930042007c389870511361f7c2ff8fc700e60adc19d9280a19b12ec2f395608c8b1914324801aa05715bc3f248738c7218f400d473d83ee124c89586390036125411883dd065a220431b85ff02ca39ac316849d11361cf443987130e1a520479a8d01296a563a439c493225618e400d88810c6e17fc0b2862d092a1274439862d2056208440e8351205a42345cb502da90228e478f8b8b1e4b3c947de8b60a05751d4803cb8d171650cc5ca487380421c1425c87df1a02093c03c908d18e20a7c51c8a3b062639b476d831529f62e44ad587ee8e7b1254248849d097612dc03c88730e1a0c8c3ef8f3107f21cf2439c29f0e36208440e83e310e60b947c0c30506024302792cfbd20c62d1a785c6c1097211a69b1846900f139ae44b832c9c9b20641f74e2794725752196c1f709260cb42fc4d65a6e630cc1c0837b02be0ed40804ca7a32e0b1c9524c33a4a24b721e3c8070ce90cb60fb8493003e0f1c19685ff2256526256acbb90b0a2f224bac44116ed0cb631d832c88cb25d4590432d83ee124c2ff83c7092a08c489583dd065a30cc232849d0c5a520456a4465803e3f1c0c29251093a1c84316863900360ca423d839d07661194a454c33893a0f740fb83c70926125411885ff003e3f1c196889d00ea131c619870b172e18b4aa24c338c5a5842232d43f1ac90cb6010801f092617fc7e38073056e061489592510c5a125424e86c109760cb4232870718662e5c8958ca71c4e2e4a619c5ff2a96540c6198c03179a3f8ca3c882f07060ed45098e4d166530ce02a8ca707060ed42f78e6b18662ee4a86860525fd329e803959f194e5662735c8b727ce28e4acd8d2d2a8d11963ef871f0c72006c232862d0c6e57a48214465865211ec13c8312865b008400f84930bfe3f1c03982b7225618b438187110c72006c1968b972ab62e4a196c7110e060cb43fd9280882b2ee47858bc8878f0f1c1ee81f7092a124c11885ff02ca11947358859082a0f941f183f9093a30bc6b5801f020a44ac31c8637003618b438b8721049235ac40e865d0cc61b941898285278d39ae44883c6986f2d5c1058b3c985f216425b935c90132e4c603883114263624617880917562fc45e68fe3205530be8898ba2901356b469f4465897211921e3c63b078d1c660898b10881b0fe417243c783ee124c24a82310bfe0594895862d093a0f1c20687192902202456acb97211a36dc61748fba5120fba404c1650e3218e400d849507ba20241f183e50e42207412483290dca0c4a404c49d02ca1c6447d863900360b9c316940729020f7440480790a3a1c8419494390c6e30bc56a83b31f012b56a049481105e285450d8a131a7633a4681898719b236249fc884f10be34542c28ab51a3a3d4c85d8957219a5232404c809053e11a443983ee91f7059438c84b7093a18b4a04948115aa0fe49b1884f172e23ec5124ad582ca12dc03c87190e421274a4083dd10122e5c3168ad5185f2fd45f18bfb234e3ef256ac62d105e284c47dccd9211920261978639003611a41408f808e330f743608707097201e438c835125123c941f747198e32300c60294b3298a18e44e5801b07f211a45cb471990121c645c948098c5a3fec5098cd9211a1c66a4d8475882211a614f95bc881b0f1c0fb8493092a08c4316849d081a4c9c6da8a392b1e30da206c1f70926125411883c70fbe17fc0b2912b07ba12e438f863900f2006c1918f3107c6578a1e3c1f709261254118912b0bfe0f7423483c710121fec24985ff07ca0f8c89584950c7211d400d43c788d21c2c38188090ff605941e684950922008400f83dd093a0f1c1ae835107de23ec03b851d096e08ac1598307247e0dec78d839d172620c438c8a151a7633a45c58b8f0cf63ef4357875d0eb200ac5878bcb17762ad420648fb86a2127403c84c705a60a7c1bd801b10e20e7432280cf01f623ea1e3c62d093a30bc28e84b7285a0f1c5418acb16162d946008bf517c62e9c5dc8b4b04160cfc33d839f015a2b5473589c9089210142038cd91c2600d442f43c780aa18b47fd8a131b12227431b865d0cc60f1c94c8e55970e2e148d78b1c985f008411680791e4a0b92234c8090ff6059431683dd093a39541fc83e525ca52e4ac88469251212dc31c8637003630bc189902d046632b4a284469893a0fe4ac8846926c612dc8ee44698c5a11a2972c8090ff60084388863900364a061278312a05b2f745cf8bc1205a2ec2792c29f2935395672a88090ff60f7424e8f250c72006c7988079096e50e48eec62d113a18dc9728c2f2b5a3a328a1d4371d1930be5d18c2f22272ed45f48bc51f7f16146fe4f31853e57fc1724f258e3a395636084b90c7201e400d829f26e91c6638c87c1874e2ce238cd5f5172911d6a05831288d35644a5c8c072b8a34fa214cbc914721a047368d7e846344ac8899589003507de118808b08521c640fb85f90bf64f5c87b8c7d142e0f94a0f82df013650a435a942683ef08c4446808b0e3210a482f85ff07c6059411881f708d2207cad884748e2b26745a14475898201dc441843888d3022c11887190852) (ReplayFast.packedGroup 6 0x28e45c7868b08760ce2345c68b099219b4515885107f22e3c300816d07de206c1ab86cb008e093ca0582d909be0cb4189879b0d6a3a1c5f846b59b7a2e32345c60102da0a8c14f804709be0cb2336ce6d1a5a464c1918c028ccb199c2e844c585be0fca1f0c6910d26010a168c81710321b2c10e822714820b7c1fa83ef02da17d40db82d087bb532c8c98b8f1426336419cd42f172d0b4621d881708c251c4a05809309361324a2782d126120c8cad6953286472fb46de8bf485a3502ca38886114722e3c6968dbd10622fb20fbc7e528dd022e09c808b03ee14fc3069358811707dc29f808b0c2e131c16890cd07ba04e4412808b10fe07dc42b86170c363e0c43c955f0fb6387c98d86c10e0e376419c8021065a493a045c3dd027243341688f83104a21e4aaf87db0dce387c98d81f70c06022c19193350c1a12742628e7c864714fc24e8ebf0c0205ac1f092ca81170f7409c90cd05a23e0c41288792abe1f6c3738e1f263607dc301849d0cca022c99a84bb0645131644484c48ccb14fc3018ebf065a1804ad8816b06ae4b2ca4b90ea865b006c0b5860085a307dc308873d108a07dc30681390e061c1c36086b5219a07dc29f860307ba1274a7084bf003e00842488601031601e433292d502de026404b81af0d1620fc6068c3d0f361b9416a82d10cda11ec1ce832d13022ee45e48b7d1cae314c60e4981a9ea20c45098cd91862368a41fc7e52a0a543426293bb10323592345c82919f5199603c8601003e54fc0b58a27107e54343458f1b1ff6285468186651d822602513d1170bc63bf209cc73d0272211643681f6827307dc30881388667208c2ec4139866622040fb853f219a1cf409c88450926124419992ff0f9a1c4c00f86b50c0618040c5816f0132576444d8b97101654aa199c1f70c220cca4c7c441172d0cce09c88450922124c39e90cd03ee180c19993351112127433648c9967e2f0c5e2823d28b51076428883e866704e44228493219a180400f81f7031605bc04b80990a7e01e439e849100421b0435a8603093a0ccc38f95d905721074a96883f098a0cbc57682e4866704e44228493219a007c0fb873d0922008436086b5119218040c5816f012e14fc03c8603093a0ae420e866d06660b949b98eea883b062c96a86670ba504e609c8881083a18440fb498197f62edca2c8ce48cdb13145c9441d8272107435a873d219a07dc29f8603093a538425f84910c02062c03c953f08d20c8e44483228ccb50245e244698cce3b6209cc41d0d821ad439e90cd03ee14fc1ee849d02721c4c8a294e1003e1244300818b02d601e4a9f8a270c22062c00f81050fbe01e402a86030f9a4f9c4c7936308d2006c2b885730cca19b40a3925113020c5473c8ee50fea1fdc63894c49dcb27ec4fc89851a063b048964a27a5120d44a71498f8fbe0084127801f0c0604144c7857100360a7c18982db07de0cf4405946a931f015430186650cda051c73c880baa421ff651587cf9cda52fa3e6c82325d504e60fb86110e7a43340fb853f0c060f7424e813900f205940cb91cd24ee0fc41ab83590c0252dc28b8515055a546c7ea809121d60064a91938a82731cf40fb853f083a1ad4866860307ba1274a7084bf2a7e1f7c9e3816b0f9a04e4191c4c52a1904e61ee81f7219a1cf429f807329c212fc20e86b52a7e1f7c9e3816b0f9a007c24881390c0616d419147cd892201cc785801b0cd615c2191c71f172a54841918a2b18e234b4a6743238fbe54845158a2d144a34b476d8cd9299e42345c887cd00360a7c19183131e6208cc1fc8ee48f9b451c43081ad0a8e15c42b987f50fda18cc8cb875313822b0c459441d8e7a43340fb853f07ba1c3c388841d29c212fc70f8021092249dc3e6824f031605ac00d80790f9e0c9c513441d8d821cf486681f70a7e538425f801f092218040c5816b00f204e43fe841d100e1fec9f9937482731b044388351251604040a195b10272174c41547fd8e7a07dc29f94e1219a12fc300818b0d6a01e4a9f816b0922008438887e90d82180c1ee849d279616d4127889d10161e6c3fe8b95282621441fc82e5131e2e32a09d4f31455263ea0582bb08fa0a4c14f898f0a8e006aa05cc6f143653c24c7c98f18062d2c78b8bf4931f3fec50a8a1b19d2340c4f0898710a22e3c340945b0a4a1b5439a8501131e262c4be940709b226544ab8a850b3e009c0bf8e12a80f08f459e480b8c0205ac4059407144e006a9e5c73d0d6a53840fb853f219a12fc300818b00f254fc38886c10c06127441f889d27961e6c5c3940b17da3bfc5d9540ba816275c6378ce91436464c72b8bb8a81750246c08ba71dfe2e62a04cbf51dfe2ed29e5c1f70a7e4334300818b00f205ac248860307ba202ca03801b053e0c4c172823307f221445158e6d1a5a464c5f693cb1805501e2bf941a9017202c193953aa7f308841bf531585b60c4a47dc87106a20b4c47d47cd8f9a201c2b843e1a62a43aa15bd53f054e17d428a82b721f20f841f953f3853e54ea9f7c0470086174a9e3c601056e43e41ac94b6a6bb0ccc9b182e4a6b31c1426352ff8e1e131a972c2d50e954a069b183f2a4a3210423d51dd86160c1c91f51a7827a11ea889cdb72b1d433632b81f69dd720ac7754fc7972639ae4178a151a060f9c5ca473d8c1a07da196d53d1805)) (q (ReplayFast.packedGroup 6 0x2a2c5898a151436340c4f08edb18de3b047d78fcb0e5e452c36b81830a464c02741c83100ee0e749454db397f22fc45ff879d0d0253145458b131b76340c4f08ec11f5e46147e5872f0306148c5038931127a0bc46208c6f1cda286c4fd88310fde0eb4174831c8d172fc45fc8681298a2ffc68189e11d8244b47e5451f818231c46d98e830cee1a2c316958f147228dc51d8e6d13c23b6c7228a8315962fb45fd8c0117ea4d2c191936f0ea602c4396872f0fda152428f84870a02078c800468b86a231c43458fa29b2b3654430468b8d6e1a4c3488351240e0e7451f928b00ee1a2c50c520798e220c45098cd907c2218421d90cc9d0736cc04586cb01823a0a889d34f0b611a2e1a8816d0d16318a6d9c0c11b66444c40d8c71240e3e8e5fd8c0117ea4d2c8668c630876180c7d18860a40f206c63883e11f0e43321f0c6930d22205c1f08095138e282c02380910126282401185d924a136ce0608c71222636cc21d8861147228dc6968d0313c220bc5f68bfb18022fd434087531d8244b439651138c5a563c51c8e6d1a5a20bc7c2cbed174e2fec5fa8f770c6e2f22722c62d222536ce7c280c1011636cc1ab83590d96088c13f82731c8a283c8afcee5243d39167228ee50bf539161ac835710321f7c0b2816b07da01e418992071c8936ce7c2808b1b66457c36582191dca318c507921f8bf617e40b2850b00f136ce7c280c10fbe022c8af8e5103fa086413f8273243e0fdc1f7831302da05940b583f900f24ba49278db2a5d3491c4ff521f903a433490f85fb0c0214dc93b4e459412025401189c714163914928d1272715493e28585f90c062ba290fc16500f20acc04992078a16464e77285f8a2f72fdc7448bfca2bf3e1404582230d9536ce5f78bf717fa2ea49658a11224e14446d98bcaa25b180c27f85f8a1d72c1c53f8ba517d62fcc0118681114636f423e8a8d09a231b2866c16d18c643e47724f8581821c7a728c08b0d95314e6818fae954310447c796048183022c38880c10d1e35dc7858aa1272e18f43478d771e164e5c0b58c5306a21b2c113821f0bf635f4300850f0a2e01e493b8ec71419314e3478d771e164e5c0b58c5306ee3942629c43b28e12a86060868f1e1635dc388808b18a62a84793816b037e19241bb8f8506a250427c2c1bf1ca31b2c262ca41098a08a2550cc5301821a3c388808b15420d443658227043e394432494109ca318b43478f0b1aee006c00b9323087620bc5098cd91ca2059420c8d249b4f0ed49bb4aa18d1e3c2c6bb8aa11b4d3cc6a87915e9b4f18b461e87470e961e6c2fb8f31037e47cc1bb8da707ed3cc63168019002e440c9ad89c298a703043478f0b1aee1c440458c531e4e05ac79886cb044e4c7c3004ec783763b1a798c68f1aee3c2c79386cb02d61a3c5208c3d0e963cc4287937114823cc4114807906ae065c1fa4f3185be08741fa8359141d3c9e00b90ea98a70304347808b18a61b2c1138eea9d8f06540664cd38b0a3b1a629c0c10d1e3c2c6bb87110116314c347882f0d96286c6378a41187a1d1c3a5879b19ba10ec5208cd32592006400b938b13863c9c5044f0b8f8a481a775d3711dcb183ca884c539bb21c440458c531d0f22745c14e7da5d208a2629c82f142633646294e79813e1762722c01b1d9e487a6bbc5150f861d12629c68f0d9629043a3874b0f3615a43e2809f10c210ec669935718a643ba669c16b098a4c7a629ca4103fa4f242e9823d0bc633f444e8b1c8183314c38880c10c6e52ea629c0c10c5a1c446698d770c5a314c6ecc89d171935de5f68ba717ea2f243d68ee71b01359630685a898a720bc50d8a1318de33646c4885f10c6359c3d68b0314f62e8c5e28b47229a134c7aa8c531bf933ee202917a99a718dc0604c538352203c2c694aa8223235c49b831e8183030438887e90116183467b8c630bf216a42d885e90bb6033c8948cd318a62c4c5698bf117f22d3c5d58bcd16661a0426983b1009620d450d8a1d130e31bc69a84fb09f21b549e9812f0a9e149c0888c270af5334e9a586cb044e087c37f850b141d314e1a8871110563fa440e88370d221a4c50d89c7141657844e14aed84020d0c11b88de9303144404a48578a22006a345c6010a6e4a241eecd2507ea0c2415940c1913a0302168c5e303aa0f1a060c0c118c61c44045868b07ba0b441a8881d108b1a443498a1887bb318c40b88190d9617e42fd816507ba089c10f80790a16334a1eeca410cda0fbc21d83dc8d17030463187110116540c2fd809f02ca05ac3458351108a17641f0881c908b205c36581fd044e087c03c85070a16024c50793ef138e28244e185e3047a33f492b468b818217ec0b581652a06027c631871101161a2c2ec883f8ba21cf62f181228d6b038469b468b902e20643658a410cda0fbc21d8b9328e2301ca50466d85be10e2060c89d01810ce64ff89c7141e270c1d393fa81832e5404587110c1e184c03c860301820b449448351044e4a2c1c086cb073a033c3488693067210eca658831142a284c6748cd92a0239145e68bc323fe2f1219ccd2502da2e4c5118e6114410b465c38b8f2976502cad68f851719030604587110c1e184c03c82d106724a241a88227103a0e0434886930182176404f8d77008d0ce604587110c1e184c03c82d10c061994264809f0cda) (ReplayFast.packedGroup 6 0x1a3c2208d6f16960e7c8bb4d6f92b628e41e9886105263bd23d7c68b063e1dd43888cdd0f5d320e1ff834107a530d634291c6954b14c4ad048df847643f23d7cffb1426336446f87af16ed237e34788df18391ebe54a8ff91ff628546a095a9142630c450d8c6f0d1e2a8c5718b3716a208f461a8397088e1ebc46fc79b15491ebe69f86d722ea1b6c7fe8683114a02cc634836c8a4f13e427d85270af5119e3188866863f1a2c38887e908ce2e045f88bf90d022eac5a78c0315a62a2c58994bb0b6a0d1c1d3823d186a20c421f843d142a286c5099067124631bc618945b1c720e5c3d784cd01764f7c0448ec9114a24f4477829711be07fc08d831f20e9119e345871108ce54aa393c60d2b8d119e233868b0e221fa435087269573100420183cf0a4a404a4c0c6ff0bf51c9e8188727105d1ed61d38b368e4f0d7450a8a1b142634b4681895918de33646189293190635bc57f8abf17422fa41a383a708821a8c60e8393222200d411a890f04261ed4393884e8f6b2fa45098cd9183a2afc57f834719060e9c61886a3006a24dc3da8a1512b2340c220911114ee286c4918403063e2ae47098fe51302181459486032b8e2eca6b7cf172b4d337635e813899072d148208b4695732bfc55f8a7717d21d7c1a386a3183a00d470944678d161c442338b1315162fc46018b81180a2fe45a78b6906820ffc1d690f1106228546818d4120ce3acc91190530b26447c6b74467aa562ae42338bed17ea2d945be844107fe532c8ff8637146e17ec4ac815129b5119e7fd8a151436284c6968d0318de3364949846716c22d7c78b8b3488cf57342338be89573180c55c8b81180a2da489d94ce957354ac55c8ffb17da2fd45b28b7d0f5a30861ff8de49573285450d8a131a0631bc66c8851252630741ff93088d17030435f868b0efa472455c816506a24a24a7f8c8307e92ae6060868b23921dfc3be8c2102ca2ae47728b9326c64dc42ff873b0a2a4a048f9844d1e4d2ae60b28cdd26c63b949b885ff0e76145428b928107ea47cc21d844d06ae2ae266ecb97180e3b944188a1319b2573c31693708d171a2c610871f1de2227a64fcc7110c131b620882d707dd1a2e610868b18da18b45fd8c0317ea394c51c8e6d1f0931b63168c6d180a2d9c6388c9e98db0f347228db28d173084060868b0f2a14e42a185f88d17308438f868b01821af43a7807700e6104416b847119ba2d9419f908717da2fd43408bfb0f3a30046018b0b150606c463686031d2a10eca6591ff2a0628dc27f89e10e593a565f6868117f61e745d3928102d617e427f809f0e5a43944f18bc91cda3dda636c6810f3a3b0474a91d3145628b451285870b1239b476d8cd911463bdc430844918d93376345841101820b5c23880730d7a3374843c60d0b6216a46f5c5e901fd3376610871f0d1603043a781b119ba2a1c5878bef180a2fdc5b38bfd18e20e8c19f90ed105e34fc67093670a9a286c0d6935318de310266ec0c105ae1a2c61086bf0d661d3c1e68db30e3e06c42088471057609546388deb22b620bc50d8cdd18de10eca309087067e31c450a8a1b19ba340c6a08edb18de1124223884f109a518487581830c0a0e8c8a387ef2b523e728adcc710bf217ec04f816b1f0e43961f788190bb2174481dc5e31bbd3b1e3e78a388d170304610874f079a1a2c3168b93180e20c45098cd9211a30146d9cdb316d11a2e5ca8b931d8e548430185f909fe301c4188a1513c21a2c6388b8f26062e32763ca2b1a5a55fc5c94c218ffe03024c0ca151436340c637884d299920269a785fa8e83059421c4429a386318a20ac98118410ade5d484d31795030604580c1082a1a3c365874108523f2c15b861b2242107c03c850f1d6a576a15bc68f05be549c15b912088531a3c38887fb14821d1a20ac0c101163b1c20a84290d221a4c506861118c618b431b93a51a0110a620a8c030182022c36581fd0e822da48e6822321c9105676380c118e210544048bed17f62fd49a58ba70c22318c31686370852394a404c4151d8e030404586111ad6225433b8c712076318c3168637274a202281dc6930d2227fc1d1903b0c5a0f8220acec718e2030404586cb22b62fb45fa8681239a08641118ba70c36216420f8079240e283c63193a50c5a18dc20a515b8182022c365874103fa473410c82230c3621641fc841f00f2481c974835918c6456c40e5207a43e142c3308f14a39b3b1c38f503b941640ec4e350e58c364aa2763c891018133461ab83f7062605ac00c447186b211c23a0cd6b044e186a28fd28907e1030628f868f0182022c3a083510d96089c10f8fcb1dd618b486d95d90a1e17c42fb928924fe269469291c3087652b23a0c51f0d1e030476390db2bb2145c3a0843b28e606fc00c8ab88e83436caec85170bee17c4287837719a21d02763c08b0182147c872868f1f963b1caed92070a1e1454157821d0e8e4dc403c87e728e64732763c35902da433463186012a4e51cc287851500f23b1c00b520781163f2c04a80930fce1d1c800c2a71dd53f2e28b849b0e8a15b4aec4fa3a51a0abc0fd85150e8e0c3c3f3451f8182147c6018c051f461a443498a0d1b762fc45fc8681298a2ffc68189e11d823f2c30184ff1d693e8e1e68c031b662da404586cb044a2d3c4178bf917e22ffc3ce8681298a)))) (q (q (q (ReplayFast.packedGroup 6 0x294050823d04d94aa61538078a5271ddc28792518c1e151204ecd031a761db404e92d0a49f00fc01e86d8a40f19e450a8d3b0962284c66c8a1b18de2bd46af8d0319d221740d685a30daa00f42ab91f3a2ce22b28e6c7b91b59471e2878544a38714bc4264f1d880e3c7273dc49d1cf604e275ec2d31d7945de26481090ba5459e3188c15188a456e3038ab510a112c6258876d0d5544ee455896310be218c3d9901308113f0e2a984809d27217c51b89e11a0628e478f8e93015a3f0c70d8c870a5a0b2c0c18551205e1202889ca151436284c69d8d0318de33640568fc31e52386c6de8af523fe0b2c296818321950c5e69d8d03062d43ae6de8557114620c450a8a131a76350466c8e3b0eb647fc0d682f721963054071922b216657ea872c20b0159421e4f08d031e5244b46434d618bb616a2629ca3726d6314a695d22328c126065f588a317e519ce03b937c863f2ddc3d68b7881830c7c44a80c1172d186e07a85b081830c7cab78cdd063e26043bd868f0d96030433982250432088c995861b0a1e4484a2a850f00f2062430d931f0bf618dcae88b6a8ce7337418f89810ef61a3c3658673018222543bd90e51a560b7c3bd868f043e0044287932a93030c7cab7867301820c7c66e9087130208946b08d070f16187421690eb29f2061cadc85fa9ac30894365881b22260ecc6b0511398e254da872c61110b12606843867301820c7c8728d070d7e10b487e8c71130228365068830a1fb0e747618fe8a1d731c47428a391a5a20c4a3f839d1d854396638861110b21094a9b50878ce631c4060831f112a421a855cc1d16f5421e6039061997e3a1270ac63d0bf5030618f80c11a0e18740b286730ef655bc6db8e152b1d3e164f28a3a8d172d1c4ce8be88ce7224418fc31f0ce630143458b81180633745cb8f8520c21a3c843822507661b2c7b7877d23924de4a7c8517032a552a843cc0316d252cca6787af142941865cb8c0517fe2fc45fc94c50f3a1a04ad982250766410439684ff1bd23ebc76083f90c06552c1c150419b6a278a818c6070c0a384a7b4c68f0a2e3f2c7798ee98c02062c8e44ab99a06278455c8fae8ce719cc5f6831f17f61e8c3458b7d18022c2c5418cdd0882307451c8a37147639b468189591db63dfc7c28255174e40c41128f690d1e1b2c3a791c91e9e1fbc0b98577062a461c4278a0717260fe449e83b327ba0c747b780f705ce0d4c0298ee89ed32df45f687a3183a28dc4f08d0318022fd485586810ea61cb427f8f692a0540c65be8c0117f62c2c54193a916ca54548c387230d1e488ca328c830a621d3c0bb82930e8e1d2c503851512621f9c173829a9f0b0c7c38f4f6f844a1a3c7b786ca9deb2bcc55988ac9d9b1afc3be92849d8703dc1c14eb18d061b52507cef70aae27ec7368dbc93032ddc59b92bf16f119ce339868b063e337438f8225141e1a3c365874f1d6226045f78bfd2a5e50524c0c22520de1a3c365882f0efa1d3c50a8a131a0633644268603183a560c847862d130253e2758caa315c62db45bb8b7b0f4620bc50d8a131db631bc66c8d890fda218442f8e330aea11246d988ac941f283c4178b7916fe2dec3a98b7716da2b8c52d8c71142a286c5098d031db631bc66c8ec11f5e1d549f887ef1b7a563c64f8e330c0e31a616390ca8f5f3504681922319521d3c6344673863e1ebc3458673152a1a3c41784411426336443090bd20c228546818d2d07fe488c3a78d6e8ce71a2c54a831f16da2ddc5bd8b510f460e8c4188a1b142631bc66c8d8910c236cc3398b709b67134c76688ce8ce70c7c3458b51074620c450a8d4116ee2dec3d18d3f0c5a1c7c3d7868f19ba19cc5b78db30d9641bc3be934f1012378637f85b09b6707f4111836d269e459a339c5b50d162ddc18f8b7b0f462d441d18831142633644308b6b087630c43518e3314363b6c69f8ae315461ebc339874f1dee22b2339c31f074620c450a8d410e3e1a3c3458cdd1f963b0c36581fd04320a0c13f924706da39d44df83f9019e2c6c08e847b0ce6052a3d7c68b063e1ebc507c82f141b31c46f049c387462d5248ec3a316ad1ebe6388aa315c62dfc5b68b7716f62de45a891270ea60e8c41890ed1a7e53942ba8449088e22b218fc68b19ba1c4418f868f0eea1ebc5c08b4f1756270c36581fd044e087c995850f0a2e01e49bc8a0d02c603c440e80cd0212300c5f8882b068e08f41d3811d123a012c59949c3980a2e0438887750d1e33745b4834107fe1b2c6018b4f16d20eb40fe8cf88f5f0c7c3ba868f0e221a2c66e87af0d9607f4113821f2656143c28b807913862d2c5d38b7d141e0d540b180f1103a03340848bed10560d1c11e811d165e012c1d2891c938733743d7831f0eea1a3c36582270d16087c388932b0a1e01e428b81fd1b663ac44158ef52b763b5c4e14ef59dae271a758c1fd2656145c28780791b663ac44e1834708820d540b180f1105e03345098109023a30c47f483949d630e9c995850f00f2145c0fe8db31062284c6188ef5138e40a41aa816301e23ac277ad32b0a1e01e428b81fd224a36ca74ac0fd222539160b185fa9b672db45bb8b37137e1ed41aa816301e208f4418881d019a286c4158923023a09ac0258b1a8f5f1a2c18f87750e221ebc6d98c008a4f22cc4cc85269b672d945be834107fe) (ReplayFast.packedGroup 6 0x20bc50a8a1b1426202469d8c6f19b22a1c5678b0f17de2fdc5d48bbb1fb6228c6de91ff1c9212bc3ad875d1d05202650a8a1b1a7633a468189871d3220243b8c9c71dfe2e8c5b08e0b12ca1dc2404ce9906ba285469d83cd1012181c4f88eff8eb2497c7058aeb22262e824f8ca151a7612c43168ee518c62c0c53d8ba31c92382c16688cb1226083c0ec921f1415236e79a87e90576236c4f88a87159e2c3c5f78bf717522eec5bf8e49095e20bc50a8a1b142634ec6378cd90eb6228c6de91ff1c8b0bdc0ed85572196391488649f185763cd412a87e91dfe20bc50a8a1b13e234ec6748d03138e261c63787710d5a497c911884f06c62de45b78aa315c643ac5bb4eff8576088441783e786ba3cd412a8a1507ce397c74ccbb3176a2bbc53391129cbf285469d8e5f24be382c5758ba122262e8a72fc607142a34ec2588a1319b2286c63789590eb2212c5818a7b17d22e8c5bc8e131196481c57a8ca31252244c51e820f069a0f4a1f3cd0319d23ca472f83e717462ed41d984af1d313a0e17b81db21963ff4722d0b32b29236e46d8acf161e2fbc5fb882f2bbe286c50985b518de33644518dbd1bc347fc17b8557035a22b246dc2bb1e6a095446d882f142a286c69d8ce91a06271c4c389f10ee2213c356925f0d56060c1af852d12ba164457790f48ee31d643b6884b160629ec5d18bb5095e181c3b88c451aef230c4cb804d150927c65098cd916be2d845ab8adf240e47fa4e3cd3b19d2340c794885117462ed45b08ca3095e0d9c2cf48db879a01cc3168351082e08847418a151012180c631940e9173025428d480986ba33a46818f29109a21445818a7b17462ed43b688b8842b1ffc10a441d830e0b468b885b0842b0b4420e82150c5a0304511808b25263b9403c88db1c8a2712168c21501161074391862d0e3a09543f487fb05a22a1c5678bef17522eec5bf86791c9220bc50a8a131a763f6c166880906ba0d0410289e9140a412c29889e70ee520264178a151a763f6c5dd8ba917de19e472482cd161e2a1c39187e925263bfc03c853102e6411a3fdd34f101217e42878de085a320bc20e82150ff60b42435c9651c250b46511808b0c5a4a4c77280791c8a05cc316886b11b62854674862d144227fc50489c7143212bc1ff82d10ee227c2435ca1319b2286c6378a151a062dbc5a88a5b15462b8c5bb89bf12ca027457a886b1c26481c0cd8d2711ad1fee10a87fb0e39236e46d886b8d3a35dc43580189d1756545034acd83fa3a2a511c0210d364e3a45cc4af0b3e05fc9aa47fb811618b49498ee500f239143168ee51de6022c94980791172271c3fd869d1aee0d4c10b9551038e0f1c2f780f72505271e5098cd9143631bc50a8d0319d234ec51089c7006e28244c8896b144612bc33c809d15ea18bc23f92d1059a459a45ccee51de6540ca0b931f113a2864963886b8f8a554210ac0c1042a10c644e8b8a842b107431680c1042a01dc3068cf71de622e4a44925484f3412c4f34273913a2e5210acacd083a1c7413c833100e618b410a85fb282e05a443593570542227421882e504e647c210ac62d1de60cc444e84311432085415282e484f322744178a1b18de18b4779827914321a741528353210255c43cd82330b462e3213cc221066217eca0b80c302d2005c9ab82a10e8e4ef413c91f188ba0c4a566c2bb083a1c8c38e82550fd2180c8f889e91bd24c0a4f4ca87159e2fbc5d48bbb16ce19e42578e49105e33941028a15143616242c388a9209633a4566898713d223042cf877301c24f229e5c04d09f94c0e301889d22dd47c66f491f0a3e71a6c28b8a44a3e31c7412a841d05760d7477f82210662397c98182e50d360a846bb91f300353bfe5438acf161e2fbc5d48bbb16fe19e42578e49105e3bfc6728a151436204c4ac8c6f23e2076c0ee85a310ba156c3dc83db034e22b2981c22106620aec3168e5f05ca0a9415093cb2606180428a801723e7066c44e8b8d105e2e145c18a1b18de19e49278a1319b22bd450a8d3b1abe261c674884d0eda12bc4ab91f3240e349a981c35526054f2e04880950082011414383b3258d107631680c1083a1d3c3bc936b105e285469d8d0326ba3f6c5f2535d8e9e213430193709fb72fbc5d48bbb095e4b4220ec0c1083a1c74316808b105e28546818be525263bac9e982a71fb6180c63185fb282e27140b593ca9fb721445c583f926ba11c410a89c4883b107431693d30c1a33dca0b8c6302d64f2c7ed52f588760fda866c359219a4bd400b53f1a61a143c3a553d38d36145c6bb8f0b06594c361a8930d00f14f2e34e8f0b00314f26026852b09f94a4e2c09292a72b105c19893c8883b18b43fd889d1dd618b41539081187a1d1c3a4881710364e5404f862d0c06199c2fa85d107ea0fe44178a151a06214420e8ba9095e2eea9e4c2a704420b929e3c9d71e2d0c8e5f68bf50f5a2c2c5418e9310be39bc191464982da0d648668d0d07ee192415680169fe31a741ab8ff0a6fb0d6486653778f6e135c36a4e5b9cb628e238ec0c10e394dae9a793709ccf17ec779861b0b62399ca33535b802e43ba9a5c01110b14c8e6b3901310c54c0e0618380a603404c8c5c607231529f66228a7ca5ff4a241a890a587e20fbc0b292a885db429443082ed05ee099a526c69b14994ba629886aaa57f)) (q (ReplayFast.packedGroup 6 0x51cc9e9c74724961b2a743c5151d0d4f2e28385f8a79318349804f6b904e3daa97dcbb5178a20bc97d8b78955b284c6188a1b18de28541d3823d068e2ab254cc3ad15311dc657f877115d54f0629682cb030648829cac019003627129c7c01f0a350e3e36c838f14094d7632381bb036e39e4300535787720e0a73cc8271cf14c8e22b8ff101254c465b5930fa97a213a981d49d260143be00b9329220643bc4e283ff1be54c062fd94890b614a4e15391f084631a6c28b8230a40f115c22c92c6a3e31d1c40d83f69d2b01cc74a517d90320df28b3c81901ee527a8a1c517143144ee08e8042a227221406050ebaa9616c21c5c38b12b9420633c8ca112f61aaa828d1292799406e4178a1319b230745a84fdb854e11c2786c30703e6094a77fc16d01293b9e287935e9d3303e48db4e93984a2162745c859293e03dc6124e87948a4daa741c3610d5d04e67478bee818304e406087169cf715cc33a4e2187463882733c3a91659391615781fa831f06340c7837c9c132edc45d8bba9bc32f1c45d8bca9b370ea45994d619c26357e82593c1187d04e644e8139172d29f61ab960493df0d5c1fa49eb86120fc24f4c9550731279e14f83ee91b7277c4e447739a763504828895c87cf007408043919c0e03846cd8a1486470ecc110828684e7230c9e5421586c2370209cc8910182085409c827317c60c8c60042738182085409c82732bbe0e44a1b8ee728890e4679a83e715fe2afc53b8ba117d22f0c3ac882f1c8228545098d3b1a0633646c48e3507223ca470d914d030644ec709820506be30fc2c68a0487cf3cd43b98f0d07ce134c7aa882f142a286c5098d3b130e31bc6c48d5f0ee255246ab43e7978a29ac57983e68ee7298c5758ba307cf1eb442f8e93299109ce09c8215018209cc060871c87231dbc72082cb109d09ce8a183911e6a09cc5d08be917661d647044391a9463a32139cdb710be1eb446d413987ce030409c821504e62e7c5ee8afb14e61c745e084d31eaa20bc50d8a1318de33646c48d671bfa45344078c730db104e66db8139042a218c7438273018220bc38e95812a5e286c6378987142a34ec71b886310be1e6c39186791abe493c3b88d671cf61dcc4f38a7d16e2134c7aa83911aad279e7dd8b508ee718342d485b101fa252c32e8e668e3b1834a8191710e3904e67438273042a030409c471d8c1a358209cc60d027216a42ed85e9105e284c6c4889d0e3a2e323b8c0a701422bcc26984fa8e3b2c745c3864589a63faa09cc13922e245544a54279a6c64292139c3e70e460854060871d04aa1fa413989e70c8a09e480d8b7484f31c8c4f3867913d62a1c5678ba917761dc45bf8b671c920b341a0882f040a27a450a853112ba09e43b949eb8cf21c8c4f58f0d13de2abc5778a6716de2d5c4178a7d86820ffc50a8a131a0635044ac809d19b23acc4f88863221a404c495818102ee0dbc102921c93df19e478684af1c9220bc0158a151436284c69d8ce91a0602744c38c6f19b2382c4ab924f10c61dbc722930116a127ae5318aab15d62db45cc8b55105e28545098d03013a33644f88f1d2645279e57f8a7717422f745d98bef16be20bc50a8a1b142634ec6748d03130e33644b28f1d10be218c17d86491c2627bc3dd85590a9e4c42324ce35101e3c4a322c9e7173e2f945d8882f142a284c6818cd91b12217c431879b08763fc47df8bc10c92271434d8517148a1d143a682ad0c8a4d724f3c72304aa1fa433c8a7d150e2b3c5878ba917761dc45b384af1c92083410289e90a621dcc4f389eb20963a2a53ec679105e285450d8a13130e31bc66c8af51ace218c53e924f1bc234ec6af809d1a0633a433c84af1c92382c4ab82cd1c8a397e44e8b529c8b3c741028e13209628146ecc3610b3929f65cc8b5515d62aac5318d03013a259478e8a7c84e709cc06084311bb23a1c72282151c6e397c03c81731b6e19e47868863113a2e1433c84af1c9220bc0158a15143634ec04e898718de382c4ab924f0ede404c5b54e5f9b6e0aec33c8f0d10c622745b58b85154e2b9c52f882f142a340c04e93009c8b08544178a1319b2218c21d92ff1c6f1ddc04592929bc306c45c248af9c7622bc4b24215842a0f9a4e3c59f0b32038c71b475d8ef24e521f3c89d1725085606082151e6a0f9c57d8bdd286e2e7c5ef8be5105e285450d8a1313c231bc66c88a31b7a47fc17b85571ffa1334495896d1c4a11041c282f10ec20b044e543e7842a030479a83e7161e2fbc5fb8ba9294620bc50a8a1b142634ec4f08c6f19b2228c6de91ff05ee155c7fe84cd125625b4712844105e21d7415f86ac87cf0f9c10a89c7105d371e20b822106a20dea6c0c5390bf127c63b7917c938f285446d8d031a76163c3168759210e497c3d68aff261e2e8246dc89d171d202642e8adc87cf085406083e715f62aec5ee9437173e2f7c4178a1b142631bc66c88a31b7a36046f047719b8e3f6a1f3c0c1042a3cd438e88db101220bc50a8a1b14260f9c69d8c6f19b22a1c5678b0f17de2fdc5d48bbb16fe3f6c4518dbd23fe3924257875b0eba39121f3cf3504aa1fa450a8a1b1d3234ec6748d03130e1dc41ae8a151a0634ec74c8f3504aa0f9c0568e1b1e520b2c72f43e7942a34ec74c8f351746392470581fd059a0f9a404c21501823cd438e82550fd2) (ReplayFast.packedGroup 6 0x1b2c10f932b0a2a143c8df8079012e024c0c780f102c64a6409380cc9f971a3c3658fcb044e087c9958515237e3b5c04951bf8fce4f4a4cdc29725ba266a76cc4af1755266e14b899b17762f2c4408ed89e9b226c5ca4ed997ca2b345fe8b0f150e30143d18ba9157316142578ed525be275c3b387651db1266e566899b1e6a4b8c37191bf14e62aec5f08afb17622f7c5e08be720f616145cf944509a6275c1fd92cd15723d32971c881052d46fe4cd8acd1f9a22ec7048ba5095e4b8a7e6cbbd175612bc7e6499b852e266c5d891bf178216145ba8afb159a2f8455d8a7317ce1e8c5cf84d307f65614220834714720e264d48e6d1d96170c1c486da93370a5c440899a984f2dec5e39459283a2cb47119413134d266e33c8acd0dc6266c9998bc717fe2b1c5838bb728b22e94a0e84af1b16504c1a389a713ae28dc82c93e31daa4b9c3b6857b0f72309a999c8bb172d266e56686e3052e19e44cd876311762ef47f18bab095e51b24cdc679176e51645d2899b260f143c30785f88dc71b8c5c052fba8662e5a72dce5b10bd00965a49413004946fe4418b8a9ac7005c9ca49e9959a1c6a371c6e316f526be7118113074a27a44d7499b876e4dcc4cd4acd912e0a5a4cdc4af1ac60cf450289c91336328c566859c9ac712bc1be837b019e07f46b141eb83d60112889d1bf167d326e64d911321a13b666748ed91cad4ba62208b6e9db33b642ce52dd90461784893cd3d0ba2444e04f8e788b7f2cec5d18b9916da16142df8f16a1332f343d68bc4a0f750dc5f34ee9971e321c5c54ed9830200ca755c39f16c939e62fc93330c01358608983a5072d34ae11182e4852f0a5c44480c0852f0a5c5c94d17a0f62f22567c78d043a1b2a3f1c2270d951ebe3408b8c8e7b2e145a98e7516390a5e060887d052d1cd661d94c28d6f15a428d46b39a2e2162234cbc518ba2caa229cc07298510d604c801f0a2205bc300440d85be062403c43e18526512a15cc52d25d10a5e889871f2862114c66e911301820ae42068297102e2064413933729223aac3d74297818250c466e911308a60ae420693c90f360f845fe8a87159e2c3c5f78b7f17522fdc5dd91270d0220bc5e58a151436284c4f08edb18de1d5474484c9099a176499a846909fe17ec7e4873525aa1d5c14b81731ac10f86a188cdd2226114c15c840d07c2207421a93370f5e08941a983550d9612643f184eb06160c1473c44998ada15a424d8094886b03048898453057210341f0873d1039103604c80970fc50f8688984532862030415c83e1081a4cdc348881b0cee33749e492fb09321acc2b4851b00ea01dc3078889086a4b72359c6b7103617e435986010c1e28aca448d2d29be4a0ca3f4499905e285450d8d03282631bc3a98d2a881b3ba470c84990bb10ae6229911301820ae45fe8bef17522fdc2068827289d10365fe8bef17ee1e743408ba9224e20bc5e58a1b18de1b5426485d91db2199c2f190650bf50ae6a18845319ba444c06082b9102e206441393370f5e089420686cb0bf214e4942839d0766530a755c2250d9610342fc85390bf63aac9c78c328f5f20bc50a8a1b18de1ebca304eab844a1b2c20685f90bf6141ca44879505c60e02206c6031dca510c75586728573030443c888927fa4c1c9ab81b7012e0304a188cdd0876114c889881d26ba17ec99b86031dca426411183530d960ae416e840ca6af50c4060888927fa4c1c66e843b08a6444c40e845b06120c0c39e84eb266e4264112835306aa1b2c73cc0930936142c3ca80731e0a4d5c2fd473d8e7a184c3338f051db2027c300473d8bf217ec04f8e7901961cf476c5307a86210ec22991130d220f8424c8e190bb24cdc84c945f036e4c1c300860f0a35517e348881b2226517c28d860f1af64b72a2fc7fd0d654ff6a2f80c09a43026469053578c06103284cc7cf27fa52f44ad8a2b10a24264a32533796ee2dec5b68b71224e2de28c9d1c90e6e184c99b4453a226114c38f503ba872464a229d43119ba0304a2a8ee51de6505c81d935708a61f6496594579dca4c7c2fc53579dca3bcc2fc85fb0a1e4c7c03c81631112519a229c45317294cde0af85fc8f5f0e8c3d7503b818250c43478cdd28aa3b947799113266e505c274903b0bf217ec287931f2912160c03c8163030a062444486750bde519c9ab87d9258d4d5e43c93f328ae1afc9ab54678d1e2064963809304324da4abc5457905e285468193f30e9e4c4281dcee5104e540c2ec8ed9263e40ec40e533799ba1fec38f4ee98ada4cda70cc0c71c32180429b85fa8d67206c35b86010bf25224301885107f20e04a85440d844620bc50a8d0328862144359840c9447145c7798ee914451fee3fd9455844641baa27d1271795512e0a883daa88721343a786cb044a542a9e9c68f27a53dbeaa8956d012511561d98f6e88a721e422a845308da11ac9f98d4b0032005c35f95189f931a047e4543f95c64882a1cc515148950c68898716a85f14545544c4b98960b5421a542d836606ec0a651db802e00648ed89c4a84f0ecc10b8382a84b0464710541b8766512aa09d4592b2531662878c58a8230cbc23d540f93c22e3c396879d17212c065808bfc8b5752242d5540b88b24df4048520788a2481aa04cb6f280e3fda96ec6b725ba17ea9fdc5fb0b6206dca4453f38d1e))) (q (q (ReplayFast.packedGroup 6 0x1814809910d088a0b3416188ff05e9214e44e92e682ab4b9c4e78b7d112a0d045e48bb90b0a2fb45658b0b150630041ff8a05102a23944ae89c9144a255449a8c6f134e22745fd876309624f544298607188a420465993df022e0e6c120946502aa30529eac767041a3282629c75318a549e68c39278a7730d649dc538990524e2299dc423267531261ab8c48a6f30d549bc4a6d868a29b2464c7e911914f4e1ca8119022e4fb206cd0b301b13d6692f8f589d6f006c75b50cd82da433243ac68f10e92be63178af89b17135c6c553c994b650fa088c0a50221289e2718a26a773206cab943dd86a20f72550c35715414e560da944ca403006c900538f904e4faa9c4cecf27114e160ca9384a5c31cec9705341847a4d0299dc073267531261578c48a1bb0d4486e51db8036476a8c9c63d232543f687e8ff891f701dc47d537980ea568a9aec5a72b154d5e1ab9484a68f00849dc4abd86822af2536c58914d93a662f48e98a6471f649914323865e0c8a464c6cf119131de63b8c6295db1a1457653378682555299ac5db29b917762ee8ef2a6670d4ca115321902e4f5298dc543268d3f76412931a89db0eb42764fc38d3a3f72567c693159d14862908fc2a63b0d7468c45c98ad61722981c09b264112062908480a523169c9484a718d1a29c297dc3e32b694bae1a8931ca4db06bc93652538926494a937c2e324dd42c63bd90b0a5cf273c5c952e38f4a305296ec67918551ec63d8824128b54b4e05a921ca50f431c36349cf911a273a8dfcb8b171e46545c149cfa5ba273a239c4730521468e89c822505220a3419482529c5716347155139843e4a1a4e7c89b139d38263d1844110c228dc4ac8d0314720ffc6f286070c0a38224e7c9cf1729288e8d19138939f2dac01289cf237e220444b8b8d17222e1452f8ae7154e2e1c5cb908f0b0a0d1c60e8a39146e28ec4a78e6d1216419c76d86770d061a145c78a23167208f497886db0232045c26984d722ba22940d08319132e18142bc87f48b7f2e345c28b87163a2e0c2df8b38a37f225c4408b6b297a2e345c88b8514be2b9c5c38b53172e423c2c28441183a379451c8a370c0e181468189591c1346147049222a2731a3c3ba86c50d8e538489c4a238d1e288a8d1c68f0eea1b1436394e104460864995516fa9c21b1245ec8bd1405449e10f8c949447089486b8c950efe288a863d4e11f9b5624925874a9f97395c5c34d219a4221e24e7c89b172a226c4e78b8a9c1322ac50389031262253c1a38f5712160f4c0d190af04824bc24e7cb8d112e220497d43ab8b0a0eac4e74d7b87422c7267ace09176133b68148b50881b04041be837f1af61032080c0c3030e040214bc679052d326e211819522f90a5e25782968b332d740078be6852f33b42cc4025804a223414b4c27aa9a5172566c89b17190e268098860804b00945c6889b052d009614b8881004a0a5c1c48713159a226c86349e996a2545c5b449af940213ea1c4c389052e1834453955926050e2697183888dc7005c4e2438999360094566829719ea26bc54a8389184e27a21c4c6e31f962ec45cf8be7178239bc2c2844109a62bec55d8a732b0a28e41fd83889f9719e445d8763177a2eac7f184af20b1309e5e38bb717c22e9433c84af184e4f8c0ea857323c933d641185fb0bf2027c67a4fb1ab3e2ffa7b4cfcd17cd2ae65438b0f17fa2f945d48bcb1d962ae264dcacd004a180c14b92dd1136326a77ac30d04a5326e64d8e6f25f63b2e5fe87a3180939be5f087a317cd326e64d86e322de289466c899b183a4ccc5ff4cdd8bda19bc0a44c9b950e2c3c5fe8be517762ea455c8bca93d32e449998b8a935f2a1c5878bfd17ca2eec5d48c0517961e8c55c49aba5a62d7221ac5430f31009614b8025086a3374453483b8d263ec221ad2e3052e27a40128acd086a1e3c30dc08b114d10d614b83bb159a10d48b89429011617e425b87990b4e4cf221ac29719360eec5668e95086a186cad7869d06a63ed410b9423107616a430a934f26e64a14abe954f2a4a312a30dc61b06aa03d49fc934e886b293421a84ea933756145f348c998e21e745fc48a78c1a179c2d44025a5c600922dfc4d30b0a08f44d7418f80325012012c025031e0a5c4cd8713159a16fc41ec89b172d16fe4118c7111364bac26485bf171e3a246378a3b1d0916fe5f98b4928ee42aa012c2971e9a063c14b899b0e262b34453802517362e8c34085be804b0094339c89b16d517962ae83338a66160a012cc71004a20f41998bc5119239bc2f24333866619ca41ec7530ce7226c5c7402596f62fcc34080248bcb217c430919b141e111477a43338d023ddc4eb8c6f1a06278451d8faf23461cba0c7c29713363374566818f0d1e208c8938f6929b220742f293bf1bbe0cca0c7c297159a266c66e818f1f961dfc7728ef30ce62e5c9bc83b71d9919ce14b8713031e33747e591c90ce620f43d1877f1dca1d3c4d58b6d1e9e2e0c2b981d323c926ae3d186730e263b2c5b89453166e2c6c269823d1c4626ac36d4ecb8f4619cc3898441068e3d3c60e80a70ae615d451c91e503a62e1c59c8b8514be2a9c58e8585074a3b2a7a0c3531e8120f65bd8bc728b22d24a0e8b2d047a11044d74673877a17b407b81d127c1063e14b868f0e26015466e8819107a20ec7b486731d9a) (ReplayFast.packedGroup 6 0x1184a9385bf25c22aa23e7c819102e429493b926f0bea1d2a24ccc630bf2505c9b884990032312493f82df1f45071e0358819102e041c44681c70f9e007c0b6937d18c61804230860f0136146a3e7c88d020e01ac40b8819038e202c2fc89a710721f3c5f88bcd1fc62eac5ff8bf928022da241cc021102e087c41c8c948f9f13fc5ca8c71171a2e445c786810ea61cb43e789e2934f22340358107102e20640e3880b134e2862405c60310162e524d3c81727ae487c41c8124838f071c230947306ef1dfc77541c78a0a4df485292ff038e28641bb8165239219b48a241c78a2e3bcc772926f2a7d01ae446806b0e1e051c0e3885382963da20e3c70f028e44bc24c81c718c51266ad7869b0a2e3bcc30784c71552293424c84ea8297269c5c6406b8296180c035888d172e2e545c681d710a62e1a0ebcb8d17222e3c7518ec0829701ac95c93d70bf605942fc8c63020e04a450c86910a22142c90f881d0b0604941a8871323ca313402a81d70bda21040a5406b8d1e01ac3098ee5239254fc1539527257214542fa851723e24df404987e695731a3c1bb92ff21f20fdc39d8c5080d73bcc631868f282e17ec9b892b91afa0fb43bf806a820f22340b58107102e20642fd86010c06183c772927729c220e4092870f028e16fca4087fd109916fea9382a724de0fd2092c6c905c21b12083c88d02d604943878147020e32343fe884d0397180c2fd41b382d63852083c1250132025c44688450366486c30786131dca44bc15395af08e2433494481068367223475f81250e1e051c2f681b3038f180c0e341b383660264a34919f0ce9071e3878b8717062e447db8b8a828f2ae45f74125828e071c7328125087616fc0b580990e26486c3078ee50446072a092c16b26fa04940e086690bf539960a38505108a12fc7328f5d1d7f21140b5937d06ee0242732c8450d1e1c4c64a945504323b946318090908b025c04c8e64838f051c0e388451d7e3d7621d85be9d7f05ac9be8125038219bc2fd484582d60264389921b0cde183c7728ebf044604940e081cb8c023d7428d86910d91071e04c80970fce05ac2829475038e06cc8e4929300f1051e04c85ed039651d4a3b8055108a50b40dd83bd028e4e14082947998c6183c75f4845839605ac9be88450bda51dc02a85fb0c02207495c861329c20d4408290351082053aa3bc3c5139951d604c80970fce05ac34785050b0619d43098ee523920a9ca9391f0a5df2d7c5b48b6725de2d72a38c3a1188d51be03a80730f3151b6187874ca8a32fbc5a6823d28a13a8e7518dbc958729ec5618b03116151ae5398abb15f622c2a33c5430f29518602380430bb108be11783eea8bf2d9c19f8b6725422cc295cc693257127ae4f583f4a8bb0cac147512f86ae44ba7b6c3bd1ed9513e8148b6aa89b1cf451c544b878a3db296dc60125b617eaa22d4d11b79510e11186cc8e7b250c39e543f8ba2027c2fc4e979d2e573a63fc2e318fd50ce2a084c6a8471a3c74d94230bfd35766ae8850a86314542ff542382ca4722a09c34b11514036840900d258d4206521801929064202387c70f176531fe3cc843518fd502e326940aa5831d3c960540580ea01cc3ca53fd8d1e0d4410f8e44a7f301cc1138c96a7db4a2403c816507b91416347877d0a1e5624aec8e9b2a3a1414300816d2bb54fae1a8928925160df411380f700f14f8e3be930ca7ab1b2c04586c6a64743e41594eb189aa3ac2973c117162144f69658d6f88b24202371c6e32102358c521cd6f06b205b4521508182d60ddc80646e388ae520c22c801b0dc5403604b864d2816399628b832c9adf1f6415693230d3633d628b874c959b218c42f843b0f363fc2504cde1178121de08c88768e1f33d45de45c791362dac4468b8d0e1e225c4e78a09170a2e1c31d8b95131e18b4ae78a3712b2340c51c89a9129e204488886850d06297c5538ae71722171c08b8c3f115249e430286071195171e40785c70da24bc2387c9cf0c5a28245c2870f170d288e38990d69413273c31d8b96934f50cc5c5470f8b0a1c3a49fc225227224d6148828d0602094a499c68f227923961a9809290a7134c5c1470fa01a3eea0aac1550e1e2ee45e48a8316162fb45be85850c76300c4298895180222747048bfa90a72e4c387c1550c5a0d7431d88e50e1e2dc45bb8b6f170219e43408b7516f2214c5bd87a310be28e44d48fbf16d91c3e44d870e921b19e4407890d17811c3e446870e921b2f847688b9e8e1f2e34316863b170a203c33b863906ba19e4340870f172e573c0078b8b14721c4c4d48933121a2f2a499d5cf146e340c1ae930f0e9e1b14a7095d917e62f147688ba28e1f2e2c3878a23171d239656681550c5a23945b78b7106ba2db42698a951cc923964728154921b3efc5d448e58c5a226c5c28b870b0a0d0448689331f7e2e0a429c70f14450d6e00b801b06b5205600b801b003228221adc01914410bd600f802106b505564e7802517da4b9c0aa82f517f62df444a8c0117922ee42c28b0b150622247048c0285eb19e45f1868117ea0d745114155a5ce22544e7815517c64b9c5be834117922ee42c28bed18020ffc50288151216289449f893510a6239434788891806213c3a782f491cb0d749d442f594722df41ff834115962c2c541835d109e545478e92031ade)) (q (ReplayFast.packedGroup 6 0x17dc28b8c7f134d1cf608281d7045e1c143868cd10c5a2e2c5c28b970e7a4232282cb9519ba213a182d32307ed08be0eb8cd118920414410863d182232141828d6918fa08bc4298047103a124419e90350d9207f4316865d139a51dc1ce85049ad31f54156874d10a6145c02343058c7a21cc00b8f5c845f075c4108c49020a18f46428c1119a253a463e8853008e124424b8301045e08b43c79481020a18b466e8b95109a50ac30183f90bfe0b940b280790cc21512180c30506021be266eca2b144a3c7c66c908d177a2ffc5fc8be7232a2eaa63ec30706161be2117c1050f1e075c31e8821189253a46428c1119a209240a983050616214c0238491092e08bc19e86570bfe05941f1862d03ae208432e8661108e49441ce83c500f20b940fe8505972e5134846422f861608bc2824c49820a075c410809b2bca15ac2b786f70e1a4322082c89b03ae041434a86990d2e3124a3c8a189893075c08286990d2e026404d809508c24df2082c897020921165e68b6915ba2cca39ed0932059041677c810488eb35a45db412989ca1f32082c89b03ae041423a888d104204a4382878f0116306c6244465895e082c59d4129911a075c0828cd101360264410856d18a217e4300860f1dca05b46268095108a138424d824d1042127430182330252207466e833d172a014c26382230d8e1d3c16e884d052228ac1ce899f129e3f2c2328bac88eb14543e9903a820b225c082435b854e1de43a341059df204120fbc0ad1d2d0416446835b03ae0414382878f0e1a20846689479045a57e439e915f08ea1044a74816b03ed21169cc87cc8e7b22340eb882106b651e4afc81050e1a1c14668822d0f1e520439e8fa3172a07dc0b583ed29d231f43018ee505ca0c545c8884d145a3b6c5158f1f0fde0f0c7928b85095e21145d54c7da43e17e417284971f0107de41094792bf21c343828cd1045a22343c786010bf6125c77281f7053e55041f9473d911a075c668835b0e0a520438683f91f460f8c63e86010c0613fc5ca8851145628b478f89e51c4e3ba2082c35b111a075c4108e1519a251e49cc80471e62124424b86131dca0cb43008105012e32147ed8125113622343c7948103ae208437c83051dca0a7c3018cd11f320fbc172833d03fa08b49f38cdd00a60a3c1ce8b95109a1cf45154cdd878a33727ccc1d71042025c7cc4505860a141414483c500a53f6e14f809719a220841808249206a1e3c11682e51f334bec40e4e2787863c945c284af1756273e5d288458f3e2e8a1e1d08b17cd0d6e77c81d71c4e1c14386888d1042273c7758cd100e621147ed81051f3243343ea86e727261f341e1835a9fb7318c7ed801724de4892866cf990faa4b1a7cccab10a2e2aa2422c84501220d64a4a4e27911a075c41089cf1dd63e64642937d1c4e3d743bf851700361f545544f9983ae20844228f9901213e8e64481d6990b30446a58c850df13e2618887e49f0b1e7c3a8867b1ed31cb47c288609ebb011402386fc9e6317e42fd816b1822125c0234c1b89c2306a77cc357283e075a763c357283d3afe00d801928c13a8e5c58b8f0ea22e4274bd0951745399619f8b5c9c4f4df475f9225003600640238dd49c2b1bf437b830f0fc937f6410870d04921bf26ead3a1162935a63cf8bb49a031be412581f31baa4d42608c6fd20ee1bda514c70d1042139c5148c1099a30d446444c518ad2159437b456d8df215b437e4c49a7722072608c4e7008a1bf20ebc88103ad2ae64e7827894131e6c54849cf80ee183c9b841d79136225c0358637139e22340eb89188e830d5c66883ef07ee0b6c3a049e397fe3be45f341d7904618dc44687cd09921784a1f809f0c06184c77284c3172a075c5cb4107820e2cc2238c2d708e126ae340872e934f27ac2388357012524668038b96921b1a44349809290a70d646b448398f46311a035c89700d519b619d8e268cc70fe42f9cf8910c5171e40c8817055a3d7a1d5c63d258d0d6e92b935b1ac64e2c40a835b0756440a282c09701360c2c83b83f707de0a2c0b2866c8553318c154829f243e024a035c06b0b8d0a0e5ba8b7717022dec45d8b7e828f1d4cb06406b913601ac31e86390c5a0a0c30185f30c221414900870f028e243474b883907f20d444f5450585063b9403586130be218b442984c38d1e0a9c8e4874a850701ac31688530a0a01ac31e86390c5a2234900870f055a051c48695cf093220e451c858506a226a47258107077a0a0c40b84c325124c3494582e124f9130e1a880770a1e4fc43a6874f149624644d3428380d618b4282888d0e1e051c486883909321614ae78a391352392c08383bd0bda0d4431e8fad09861984331884725321c6c141942125160fe48e3874f134d24365f88bcd1fc62eac5ff8be71bfa304477c48398e1e573c24c8a390b0a3c7c4d5833f121624345c6450580d618b442988391032205c446806b0c7a18b4282942329c217dc55c846128e627ac3a783f9172e269eae78a39146e26a4681884f1e6120e6035862d1072214e6808ec72ba920e66be912f28460d648a1406b913601aa405c05305211f3e09286c50a7201e21e1c3c303aa17b40a445bfa7b61cb224cca091785071e19f92a2820f2ca459688bb164d01ae446810700d6071c387814710a6206440b84990c1e3b9415387cf1496) (q (ReplayFast.packedGroup 6 0x21a40fd9419171a30ec3a3823304aa1d3c5c586791c82168c6ab924f041e156448788d70f4e0bec68047358c76114c3068c230bf2143c2c18cf705b606bc33a85e91de650a48b646e396da2dd476a8b7085b718ec229860d0bf2143c61182db10f6481c97f42db8c76183416d887b08a50b6e44080130e2e1c74229863b0c1a3bcc611887d079a4dac521873518ee42044ff86e3054e3fcc96488151a164e2c8ed899112d600dc011833f0cf220bc1d18c751c7e285450d8a1326b607f469d8c6f18620a2c75b8ed505b60b74251879b0f4a35e421d93d2910f492caae487b9de650a49804783844e41ba39ac63b08a64dac52187830e6a44f23c1c7d70a2a32447cc47358c2e1e0cb0344538c76004c30685f9013e114c413933488a722244408453172516fe340879d0ea616fc7bb44538026221422987270e69114e009845290af0cc41108290900f01540a247ff8d26087436347c79a0e01e442c82df0d8d19361fc942a8c8f03ec1c145ab87724d0a063d5d71429004e00980c70c9a191c2d5860d1f061a544128c230bf64fec0db8459190916ae06380130c8e3e0c32685dd104a50a4306943b19ee176c0dd85aa8c9b1f4434a864718923a1c63393888c97191c4128d2081972f945b391f51699031e0098647104a50ec67b9335018e06d427284e31926011c81d94831ed5004e009860d0c7633dc6118ef31f0606dc2738d4b2485004e00988250c76032c325864d0c1a21f436f85f88c9b1f1c32646df8d1a314450b86c5280a1f3a325c63b00262094440860d10fa17e427f917127f621e444288890c951936443864d104a21e469086df0d2e321236fc82510f2116c690830d19a1193641280991fb50f7e34b8699012103fe7ff90f0819718341ef8459104a1a3440e87030c76004c440858f0bf217ec06593fb260216c42d4887902be1e6c32680910a1601e415d887d111217a407f82270d961d3c5c98c3b105e285450d8a1d1a063b6c69a8a4f172a1b7c4278b8f03062b9c5c88b830eaa43d236fd5211729193601081ef0d6e14e436544598d7a022a1efc63b00262094440845910f6387c3ff808b27f6180c1ef44598c1a220431d80130bf213fc8b8887d11121164325c79b0c962854a3d464b93c23ba45fe8bf7252a2f9222cc82527f621e21efc8871f8d0cb65ca93ab16d5004e41280130d2a1f44521832d1d0e3e0c22c92c4865b2094325864d2589004e4128881065a1b7c3e387030e1618ec6248e1f10f6116422887ff0116215c301934f0c2a2844009869907be17d445c88071cd64322403c0f51fbd0f7e3708677100e1c0c300857102da0f7c1f58d6325963c9c80893750eb22b92009c6df0f8e209431d832d1c3e1164624870b258a28642b280129433209436f863b065a387c30083e922d1284634b8c1b0035215e2fc85fb18c6215c0b283df07d6284434c8a189423215c9628ab10aca141c9ce807903d64dd236fc8250c761b7c34692b90c1a209440e835106b24f5c2fd85b10b5205946f546df8c760cb436f808b22e2393c3c746df865a2204390863b18920f343068cf70bf2318c0b5816510ae1b7ca4081570cee1a649a690110b6216a44e28023132225ac50885e91bda4f4444480ff1876272c1ae93c124b1055e42b84ff104a31fc66e82470fb6055a63fc825082a282c558879b24011b7e4128c7f22d21a6436f88b910f214e4a014c7f86ae194a437c411064a11ea238c40721e90cb641284710a0a45c4196864b0c9a21bc42994a70f8e30449a88f951c8e024c0b6932c8a0b1a3425d92b923ca2072196cc49285245c4282832c90df11c4412864b0c9a417c63f94a718221a5c346902d1d6a024c437935088e3209431d8c4923e21f1c43c845926a2141423885f918c6471a238d351269e582c23850c997ea2f8c6008b4b228a19ec79490c9145511c604a816d0c0215742b286fb049a0cc440682e308e1141641286970a0947c631d882523e2312441288810c1a33dc2fc8c6302d613fc42b91c718fe4d44505879b10fa48066b18f272596410464351c7904a471a8f8c68d25721b14092881d2636487c8f2c3591eb9471e62886990829467e0e48efaa28b2fd45f187591801450e1248650a19b4d8c1f750c99e3e34b43568ffb04162d9281dce790a364b6c03a92d4a05b185430b8e470f1e022c6084fdf86a221c420b82d307e93f6e43c81b725b618047e5c4971f2934863ed8d209f4717aca3b4f998c961f5c28a8e870c021a6c77f4d0b802e006c02049ff9486502c4ff910302da342a7c0cb9516d62af45a94f31a2e21d2435cd1710d721d32685c64b1a1527764ee84d3101e388a4eec4d3047a0e9408989dd1c713be63ea92669d2f139c6084e27992a40d41148077097d376e628849718210eae0eb83ab011535a63ea874c9a033fdc5bd4cdd8042006427387dd1fbd334627386fa98ff1a641ab801929061f746804c4988ae3f72282c7db09c21bda117c881020b075c082822f0d2e1a6434a850502d606fc6244505912e226c082863903ae08bc40d8c7f02da005c4f5810503ae08bc34686950c5a0fe444694810a0931fe34c86971431312604b809106b20c12429cddb003108be44d8897045d1cf62b5856f0ded08be446822e875715049ac422f83ae3b1c0eb822f0e0a3124082873d075648943ea82ad0e9a) (ReplayFast.packedGroup 6 0x1c1c4d186df093a3e7c6fd4665802622245c288851722297c5538b6b15ce238226ac5790fd910a618c88d6882b3bdc7a487ec82af055c4448b8e83971da4916415791122e1c61181570396151c444888500262e145c88b8d15ce297c3a986810f3a20bc66a8a1509aa340c4f08ec11f5e3f244d586070c0a1404160902e82af22245c78889170e308c444888502ae0fae3018ded1721055e0e58889184621243328c070f8207ac04c8429082a1a641ab87db0c76209443c8d79048e085c38381fb02ae0fac9fb46658396199444488851066284c6c48e1f172207ac6118665106628546748d15142636246188a1b1db6340c69d80990852105434c835703b216143ed863b104a21e421d83cd11121d4c7d78ec107f22ad43028ae70e3a04640898b1d237e1d045a99221043e0b1c1c0837b2bce1fdc09f8e7a8e8316148c2833f1c7a1a1c735471da462367c1cc466591122b920e5cc23111207ac3268b8f111222145c88de902d618ec0e58ec08c9b222496344579b761d4c31d8d0313c23b048968fc883d722240f58b92865b209c31d85fb0ff619920f5c1eb10fa22244428457172a0cb45c88b8f0ea62e343408dbb1a06503ca9084ff0c06540a196cb95104e025c04d863b00263f74513843b25b640ec0a88d3d199a178c5c2947f142a2e445c78d031a761d4c7d7832d0c9a15348df464da97a2d422a6c68d277d115e4448b8f110a22245c8888910fa18ec04b81eb08ae4df414f84c9172a153474489d718de340c50d8fc710620d44603454d911218ec6248b8c853f209c31d883f199907ae4448b930fba004c44481eb170e2e145c68585122107ae4448b8700262214444887d0fba2e140f588690c760a7c22b937d121a3e9c6118b8f180e20cc50a8b8d0b0a1934833854d067e4c5a326c33d06a2301c3d78e3c853f20bc50a8a131a063cd42c28b95053e1934919429f867a28120f5cc7508ae18ec43c881910fa4df4442829f060e0fbc0f582a924de0b8c6c087948553205c9ea41eb8c7607ac38e915e853f115c31d8879103221f49be888901360a7c38e915f1dca024c154821f0e811c7616f871c8a9b20cc50a8d030c76272c2a6884c9f8f18ec7608faf0a9b180c1fc854c98eb308c442888910fa1f7431d845726fa52044178a151a062e2c79a84570c7621e440c8e4103fa0a7c183864d07dd0a7e22b863b10f2206440b809701364d5c049915f0e3a0a7c98a4c23911221f45ca47dd8026222404b809b0c76209462487dd1fba0c3463a8c6718462e4a774cb8f1dd22e2a7d4c49709cd05be00b92db25b2005c0b7851a9f332e1c5c78c5d0cf645627bbc78910193afe5dd8bb71b0a2ec2472c0171d7d0ac628a881728721d34472801d05613dbe8c3903124f137ae1a38f7f1d6238ac6f58c3f048210f408b839a849b2e1c5c68b850b0a2e2c5b5834725b907ce0f9824c91c31d4c1a38585106638f44e58a1514261a1c34484030802340c6188d891d821814735843f11c13ba633d8c2a9d6f0e8c5ac4eb587462d8a743c67b1ab30e8c6ac4e6b9196384c4548deb022e3c82728c15907b1393e34c8a929c8f0b4c1594e1f807e00ec8a48ab28eaf1d5c18d87ee9bd7235c61f81172471308e5c28b8f170e2e2c5b585851845363e01f803b1cba2aca6bcc699048e15b26b7c4af1b81356619f8e3c9a432e9c2578be29a171a349894cdd9706324e8ca8b8a98ff2b8c4584c77942e1f3a488cb6b171e20bc34092f8841f24441074c75803e1a5c380849725b1319e346936490ef161450a8a1312ba362434284db10ee41f2631c77b1ca242c2611c82f142a19ecac94ae580262e12558c4c90df52a965d28e0b17c129d60b191048ff71fec3004a1995be458c56d49ff97161d8c5ca49e797ca35645f7471997962cc45b383af0e31239604c851525b122e65f78b5f242a2dda43dc3a307522c6243ac22305111fee2b2849725b505be03a850b012205ba39ac21f24e11c7622b89e68a9b0aa453a445385321cc2213d34b00224d2219ccbf70cf62f9216dc6970d32024a0d7cb6116c63ebc5b34013910257f444284530c7618347798cf7002606bc16d8339004a1534306833908a618ec2fc850f1de6308c67b9301084e1f6438e442788a61834611863b1de6005c00c8889084d1c763478f6f23921b0c0b188e518650ce6229863b0bf2143c9b592ff0efe21d216dc1af08a618ec3068ef319ee004c16d802506721536a2b81690efe1ffc0484339802618ec16d802508a606bc347860d0bf2308c43e8cf7291246dc2f483390fb21cdc96593292206495c3638e07075e07f46c78a14867318ec30685f905b633dca4491b70bd206bc932801310fa114c611850f1de6163c19c882f142a286c50e8d031a82261c69a87710a9a005c00c93292206495c01191871d66488c1d78aa48a9b20bc50a8d030d1e3dbc3a7888926210ce64448b9485b7220431d8453035e1a3c3068ef3184633dc009936b148631dc0b59081054e1dfc76792c9102a440c4c8896b07461d1c32088310f364e2c50d8a1309a6261c6378d89231e3d9c36d8eb11b6631cc19c854d1f521fea0d7c4530c1a308c31d85f90a1e160c7798cf700261c7416d8097033635bca2b8169035e0aec048867511120764152869d0bd220bc50d8a13130e31bc61887710e6a0d747da83530436))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x25bc49b8af10c1201942bb914e95e31d0c79391db109e006c00c8017138a008c6c281830b0a3c4c5784c738e1648ea578c01b0032005c4e2899112d600dc01191db1c66213c578909484f31d0c7938cd9002e006400d89b3008e26444b580371fe6217c4318c730f360bec21d83d120221bec58a870b0e0e206401189c523b63eec7a98af91b0a213c4df8c15030609e44b7851d0c12311416590949a671d0c4178f2698e7006400d8017008e394c699870b01b1030679d88152592134c3a18f2710b6006c00c801700823fcc060882f1436284c6378cd91862362463980d9066a0a3c1d983bf2206495c7f5811315ba21744674c73a406134c4c8896b006e1e8c74788cf1d6218c46394f838036006400b80411fe60a3c145839d07660efc0fe910324ae0cfc73a49dd8c9a4e5a4a9c23d073e0cfc08989dd12a62c42699cff31efa217c964879b0df5318e37d882a8fc3006400d8017008e3b3c9c585ad0fc24fd49f785a91faa4b2431684bd1032209c9cb8fbb1efa26fc1e892c726c634fc4318e8f0f3610ec06c835b0dfe0fc2154c073054e4ce2114c01b002e00641d1938b10b620b4415879b008e3fcc37d8831142a284c66c8c3103d63e0c4df835d1ac61c0c38380230f3e0f447d5822907a2358c00d8017003226fc1d18f3b1032205c77582a918c618b43a791c92596218c4e581651a653eae40b8f9f8efe4c2a7c1c33f08f21e6c00b801b0032011c7f986fb0d9e26444b580371f761104814855b0b723fdc08b8c150112257448d81e5216e090c6b18703000d219e9c58a1319b2219c317885e90cf4e2c5098c3103d633641e8833f142a0fac1d180170032006c4c8896b006e219c1cb8393022e111c60a88a50d1225742dc885e90cf4e2c5098c3103d633641e8833f142a0fac50f83a31032005c00c801b132225ac01b8867101e1a247c18c15114a045c7109029087626fc182815111a229b406780d31442495c4d98f998bd246da7c1ccd91b59219e1f5895d1f0630542238f210b72219a1f5c58b07d53e0e4b689e112ba38942c681e311493dae41492c9081e0fbc40b801b002e1e6c3d187ad01b20f447b5938f21493dae60f840f02e249b403a818711ba14644388ebd0eea1d12639c11718e61b6c36c87a720b53c6e2f490d88087047c08e88530085173e41485cf037a304277fc8210d1a408c774d3310df93b6640983af06d53a2640c881707664d0a73dc81901fa49aa28fc8190a3d065e93781970d3614fc24992e500f139e625d85b124de1b2a711c3b31b8d387e57b80131625387622c88a69bf7434c8a94dbb8bce46da6cfcb9d095e2f3a6c0c22f17110f7e34c83df05b602549a84cdd8d2e12448f74ccd995e136a63acfe300261f6a624ce231649292e1fa83ef036e292a611ca371d09263e4c78b6a980f3fdca7e839895cb2b445df4abd975212bc5f247db8fb62eba521c98f1fed134611e84d10f4a1b6a505cabd16d5245e31b8fe69223559c03c40a98eca02a2486cbf1047a2c42470c4cd09a23062442c68912b921f61e1899a90f3314428d486990ca51b241fcbbd1fc616723fdc81b09351f7600980c08fb716145df47d9a6e6504403c47d784920ca414747afa6e64ebc03c449989322f3238ec3af068a4ad2238cd3b1c76340c33d8f291c360ae423846658baa047c472464b86a20df494580fd05c201e231dc1db05d60b1448b45dd90421a34382856d18cd15960fa8819103615b437c87d50e6e13a6895801888b71a34621419f833e44da1f5c68712b907ae224942483cf2ef476c8be6831f34845dc415797162c741a38f988027220400995fc8243089c363401382ae004c444809b0242026431d87d70562116c7d541218a2a1f5c31d8c911dd618048f98efe81b3006c0c74025a3aa15948764013911222140ab81e71722004c31d888910fa0fac01280d903d639e428b8109172a2dac5c6834702423b3c3ec8f6b0876352c1819513167238741ce8c0718760a3c144811d042e0102090c8270c76047c0da812128fe30ec2fd9461142a180c6818eb318262d4c41d8b8a83d7209c31d8d3d199a199c77984e881b32e545c38b6b15ce2e145538a5f171a16141a3882f142a284c50f8d0312ba30c46c491871ede072c3418685187e045c72e80d9247207aa2b2c52f0a6233ca0f3c88511122e440ab888907d6308c31d8f830bba4c1c00984bf0fa22dac5738b8514be2e0c1a3882f142a340c4ac8f6f230e24a40f3874f0ec64fcc5c541e796d6004c5c2863b1f06177421d88250e464c3c42686030bf605440db91cf07b6352c173829b147a490c0f38e490a9a2e2a22bc70721ad0fae521900c865b24c414c429f93f21fda0abc1572bf907ae36893df073505a62078f1b1c8e0fba0abc889171e055c1968889110a308c0f5829f172205a422b8b8c82d31d4c0098b8516d6209c32592c7105e06d40b48a15199a34ec681939919ba20ec987429f82ae0cb44138889110a308c0f5863b02da05ac472829f0aca0faca8141579112055c5c743d18036005c00c8a0a82af22245c38c2302ae2224442801317222dac5c287530b0a19945c686810f3a20bca528a1513ca340c4ae89ab07a23eba332cc230026055c3328889170a161438e474196720ec458e471d904a22144448b9100262e145b588490c76301c1a387c11dd2) (ReplayFast.packedGroup 6 0x3c9c4178a1319b205a43cd885f0c5a006c21d816f25d6216c1828d7d09124b2c3a18f27105e286c76d81690f3601049ad80c12592006400d801710b605bc21d8a1319b2217c31683050f7e008c8a583a7079a2854681899112d627148ed8d85109e43b40c1852924410c163cd80170032006c1e687431e4e20bc50a8d031a760304964804126b6011c4c8896b07a21f9418291ef0e06271440a8e1b1e5202b433d8e3503060824910430587a21d0c793882f142a0304964801b0032005c34683050bef421c4e24169802e440c00c801b08764b1c0b7840f25d60f343a18f2709124b2c4178a151a0634ec06092c9008e26444b58169258a4eec33b90110d2a27141f782b31c363ca415d8183057248820b4c0c12592006400d8017008e3fcc37d910308764b1c0b7840f25d6205c60f83ef0bee0c1415988d302ca01dc04581690a361834af585a88bef030496480190036005c0238ff30df6440c02087431e760a9c77592ff02ca17dc71b874523921c820b7c01b0032005c4df84410036005c00c89bf0e863c9c24492cb105e284c6188cd9142a340c06092c900824d6c023899112d600dc7f988611a4e218c3cd862d0df64e249c5863113661934881816f0e460e9c1a3847918ba235c6f392571ede1c9c510464d8036005c00c89bf0e863c9c24492cb01824b24020835d001e1c0c87744d986da0da40bf82cf241d122644a92c6821b0434452434b8096149a060d2c70c9a4e5c020935b0e863c9c00d8019002e20bc5098c31018226fc0ffc3a7047a4aea060c0190036005c3a18f2700824d6c3269397105e284c6188cd9143631bc4c8896b006e030447288631a4e1ee41d3823d2a260e64796881106960d241c781ab22ba22b2060c64d272e1d0c793804126b620bc5098cd91b52217c3dc80190036005c2448a21132225ac1d380c1010a0e3443b40c18e863c9c326939700824d6c4178a1319b236a46b3885f0f72006c00c8017132200dc2248c15047a0e9c7be83d11d1e03643cd80c112fa23bc2448a211862286c6378923142a25ac9c58dab0db22a343f088132166161c1cb84d90236012c67e826d03fe04423f0c7431e4e01049ad882f142a006400d8017144208f450d8c6f0db225ac01b895d0fc249726d5ca2112d600dc33b880f10221a14341835b072e22a40598df71366180c31b93709b53006400d80170e863c9c020935b0c9a4e5c4178a1319b2286c637899112d600dc42e81ad1b5208f40278917115936a63268447272d237e11e891681831d0c793864d272e20bc5098cd9143631bc46f88e50f46030246fc64d272e01049ad801b0032005c4c88037047a111c22489171d9112263a18f2700824d6c3269397105e284c6188cd9143631bc00d8019002e26444b58037074e08f448b848910220cfc1a3834b0692267488189bf0f7257dc92b88df11523b24224810f0731237e24487431e4e01049ad823d105e286c63788110db21f86266881489131d0c793804126b619349cb882f143631bc5098cd9047a245c1d384891862285400d8019002e26444b5803712ba544c35183970cf21a1434184470882358c4df88df1d9222a408587e124ae57dc88149179ace1edc2ab86da8fc34e2c020935b0e863c9c417864d272e006c00b80192a2611044df843b142630c411e83a7072e336450a8d41008e3b3c08580b324ae0dac6d585df07f220643f093ef07e2062c48b48df8d4630d49018ec889131d0c793804126b620bc5098c31143631bc4078da911be122471c4da9902601049ad87431e4e02ec1d38eac91bf36a440c88170e863c9c326939700824d6c4178a1b18de284c66c88df07a2204c61886cf0036006400b899112d600dc7c1885f1ace218c3cd87b9087620ac1d386a31f763b244df88a91ebe3dac1498aed22053e0e3a18f2700824d6c3269397105e286c6378f2d9026203c4ce885d2a2536a640787431e4e01049ad864d272e20bc5098cd9143631bc00d8019002e26444b58da92716480c2c6858b1e5a18c42db94aa9e5b19343a180170032006c6d4938b0b161634793939700824d6c4178a1319b2480c50d8c6f101e26444b58863102a134c7aa86d9035240fa6d4c0190036005c2ed8fd491bf19349cb80411e2e4d6a027ca13186208f41d38a1b18de1b5c4088397072606a434186db22ea36244918db30226045c8ae8c3f009e237a699cce9213e2572578c7070d1a1bf219bc2dd066d0c1600d8019002e440c975830502e201cc20c8f8c94cb26c42988e130c120b346d4404180824b1a472c7431b5e3c9a13cc8e52715010602080c1913a0362020c041271603049648f2d10522392060c9dd00824e2c3a18f27105e284c66c8a1b18de28546a08d030f46216c36787e904aa006c00c8017132225ac747862d27de178c2ed925714420ea47bf8c1d137e225496595af1176072c7789103067e235473a918514c901064ee85b50e863c9c00c801b002e011c7f98815018226cc6998a151436284c69d8d031db6336444a92cb04f218b4318862f00821c1c34686fb0dfa1e6c40c8e8910c23074881843b137e2ae443340419a82340c6748d3b0032006c00b8047132201044b58ff3138a2bc43858335279e31cc7c183b307a211c48814af184aa1d0c79391db109e006c00c8017138a008c6c28183132200dc7198c1511ae)) (q (ReplayFast.packedGroup 6 0x15b40a2814f0f361f4439c84c9002e042480c85cd037606d41f9922710ae2f6c9748bd71cba2efa488c3b308f6509c488837c92d74c941848945889e005a488c43b0d2a0d44a5493250e9a1e6c3e8889b10af2f6c81c8860901701d4039842301ee4f743cc4277849209dc8cf80168faf284c66c8d8910c61104a6047978f2e1fbc85547978fde2ffa37ac1bf1e6d1ae634693428ca72ccc5e68bbd0752044c0424069912a01a2239c79f17f5024e3858335051101a6049840f07f201a404a85430a72194c07d837900a611cc3a7954b038911ce1d9870d08e507165eb882f142a340c4278bd8812701a404a85410a720ecc1be837b01ea085c048869709360714375881c8123024404941c580d21a5c6448069012a15044d183b3234214e434b854306fa03d41bd821709364e6402987d709c2005c44e878f18ae066c26481fd0e9e095440e86f522560a3c18a8bdb17ae1b3c4178a1b14263b6c6c481c50d722efa3c0c90503851ae635c87ef17a91ae65688f92838b284c66c8a1b1db621846938bd50f561fdc0538bcf1862390440788110cfe07145598b2301120ea448d8243072507166c48c48812b0ecc7f69373122101a61d9881b10320d4c1aa80691eba071444a8095097615043cb87af01f60dd43c04095912a01a40e283b313461e3c19a80950a8616c407d83751015025644a8069038a268c3c7879707661ebc03c80fb00a6215a034c095112a1c1c2a084c10e161e3c930806f00d21ba407d805306450256383870b06aa0d4c40c881b0d7201dc29c85430b6203ec1ba8053112a1e3c37787fb29b2024e04a8093002d1bbe383870b0f1e0ecc37786e7050e0ca493146b98e0e1c2c35c88ef912a1e3a35cd3730e1a0d541a983b30e9e01a407e80fb184a01e4029832f064608cc12486ef008a29343fd8513002e1ae444485a90bb60d4419e81cd08f610ec5eb882f142630c45df88ef1666044c1cd48ef95a24bc45b946b98c0640dc50a8d03109a2f620e2c06906ea0d4c40c80fd184a03ec07a869507663d743c081c50d711e062a086b980f2014c6e241c590321a5477c80770a72498c24d86f300a60a32034c695128a194c40c8ef900d24d140e2465387660df4a0d926f11dd07161d9933d29f2506c3cc87bf24c501a64a283b3267a1a543bd8c2500d21e043138db1070645f4a13864b06aa194c92585b109221ae437e87d304e241dc0e28199036e11ea4a2c3b3267a25ac4a2897d10fe309403487810c4e0e0c0cc864b04fe11ec0db846292d71c1c38583b3267a1f54124896b267a1a5403487810c4e45f438091bb0b6125163858707128a0ecc00b87d312fa3094034846f1b620614a138d2506aa194c2898edc92fb1c1c38583b3267a25ae21a88ef0f3125161d9933d038a30943d7843511df15042d848e58a661d12469c15f0bfd21de44e8b9690cf0384105839f067e39d44a291e88f931f2c3e4801688cf44342338c14902b1454777874f2392213430191d102ca17e49618b508fc31a546c6474380262f5224ac495004201dc2a0932a8c9b0d1c5b845f781fa01e2244c3470fda1fbc2ba8f9b27be48d460a43d199b230c47dd85b920510c1667f902885f703ec13cc5e9224508a69a790ea83d700ec01e8b1082df217c17d886282d3075c5c440d98a8216a2060c4af163d011e2d485ad0a821bfa020c8210d1a2072011cbf100262f4200dcf971761005e4ee87431e4e1224965882f142a34ec42d804126b605a401183d101b243946b1816f01824b2434680190036005c0238dd50e0653a20b7c0c125921d0c793882910cd036601183d102d21d0c7938489259620bc50a8d3b01824b24020935b0032006c00b80471fe61e6c3cf86fb01b21c0c87289c4806f18143af884c80471d0c793882f142633640f5885f0c5a05bc13c8489259605a43a18f27105e28546818019002e006c06092c90d2a05bc96287bf00463fcc02386fd03d623942238a1319b2217c0d6862d00824d6c1d6835d19d226444b580370c5e26cc60a8229144218342fc8737011645b4159c5e90b5108a68c28f1d004a31120b7c7431e4e20bc5098cd903d6217c31688e5087605bc963801b0032005c40c8ab9136507ae06092c90d2a01049ad87431e4e05a41d68489259620bc5098d89186228546a08d031a76006400d8017008e26444b580371fe61e6c58a923f271607ac19f8479056608a42ca8965041607a41b68c451c26232c8738c1511d247b42ac87731fd6039a114c1690f36030496486950032006c00b8047162a1d0c7938ff3247e08a2159c7431e4e20bc5098c3100824d6c1d6833f08f24e2c0f58a150036006400b899112d600dc42e855b1c42305408b85b912ba42dc114416982de1d0c793882f1426336406092c90082006400d8017008e3fcc0b4886110c61e6c31686fb13660acc1e8830520224b12182c8171dd60d6c7d5872085671d0c7938489259620bc5098cd902d2218c06092c910c21e6c3169389271618c400c801b002e011c7f986fb02de0f3450a8d031a7601049ad8991006e42d401a80d912be1c0c4e28e1b1e5202b40c18209081105a6963816f2206103c00d92eb0e863c9c24492cb105e284c66c8a1510b603049648019002e10ec0b4879b10be18b418288170dca0fbc4d9900107a21f9415993f90bed0c1624492cb0e86) (ReplayFast.packedGroup 6 0x4eea3fec3a71436284c0278c6f186236249a08e390232203c4088c351c0211e4764474380d2115a037d17100de47ec3a247278e862ffa22fc89b1721047608e938085b7117c370811d27e90a2e44b8105111a1e3c30d810505b60f141dd828a85b71c9c08285e71b76229c306884710324d749e680c305b6559c99993ed096e024216dc10510da229c44682db0026226c24c849d29024bbc19f87fd02962fe45ff8bf117ce2eac3ce92de8ffb520479a8c0517ee2f945fe94a317de46a46c385b720b11c9e009888d05b604143c788a7011621b424c849d29023cd43fe8c0517ee2f945fe94a317de1c9c97791a91b0e16dc19f90588e4f0414446878f114e022c436860d1b760b6c39383bb26ba371c87b862d29251ff6082888d0f1e229c04582db29020fe444d886d0ffa213a436c60d0bce208c31b944b19ce44fa16dc1050bce0b6a327d0e90d61103640d8f0f08bd0f063e486fa85b704147dc8123051736ec453860d20a1048e2f583c5006104160eb8105078a17b40184105912e041444d888d290210345a98b8b170a2c745c184af170e03842c28ee91c05041608281d71042178431b8d3d02523862082c013020a075c091864f05163f2c22f81530466103454a888d05b62fdc5988bfd2a5e2d9c3cf947085b7004c082812303ae193c7e5888d2902103416d889b131e28445b542db83ae048c009864f020a3f2c147c89b21110a2e00981d70246193c082840d152a117c38688210f360b6c124830100a63f2c147828b073a0f040fe944d1d090b6e0eb88210e1a0b6c22f8013020a21cc3f28099183621b494b85fc8c9f008422f870d10424e6435b8dfd0c9e1bf2091c1d708be1c344108013012235e412386f90fca025c0eb8821145217840918d3c9453075c386882108be02446bc8a28881b10341dd81d71f72208438688970cba199c02992ed012217e416dc0130a160b6a206c3bb03ae3ee40098105111a0d5432e8667113610342fd4fd590363d761a98f5c9f972fe45c08c75068e2ffc5f381e727c939563168e549f8f42d45c74fb9904249ea6edc81d03de325222fc6970d3202421efc07508be4d2a16dc2db1f960f7c43c46b789c63e5216dc5690fca1adc04b82db1bb50de60c982df06f210ba186c30d04a13e5e3898f6a820f041c5994f8d96322ccc7c1c00f16353b3e5b18ecf16b93de60f18e249ed71a4c9db4d7b9af62d4a77ec1d7175d193e32787e501323bf2327c64f20553d761aa93991c6d3cee83d87149e6f4ba45de4f278d2e376a775c0cd01213ba633d8b8e82af055c5b54edda17e2d72767cb55232a2d5a4c6c299126226342904ec580262d02761c4bb0d95062e2a1926f031503060608b209d5b1e7c7a74e379dd21bda624c353189137561dc8ec29b8b419436f8ee50bf90b7634683bb044a115c14882dd044a47aa2a6c4e30a9936c60108693224d36ae3628da9897201e26cfc68d1d89364e1a98d8d86aa02426b1c35501e20e0267fc0f10121315e62b8bbc99630ef42f68fb898af004c5d74c4986a20d549958493012124fe029893e934f269c4f581f906b30d640484b1580421a648124ab98d1e44bc6be903506b212ec04847c38f861f1400b4ab3a63e44aa253c8a5094e3112510c35107e928464308d93261d27be3a385690e9527763e98f78938b2e945d48b9f11762e820dbc3f507de06dc230418b87e231b40c58078937f179c39e85ad21b203cc04849b3867e4a824c8c68d1ba61b1c2a0928492fb0abc4f7496b8f72110c4304313802e092c9b487d50625215e3218cb08fb71a641258fe10df11e5e34b84e30b9f445c31f93f50b9e445a39ed32f270d1bce36386c5044e1bc625e80788ddf03f431185ac8dcf2ccc3cf8b2a8d730b8411545cd8e7a3042270c7070d7109f650d8a131db633643cb4277a1562ffa0e2c89b008a4dcc29c840f24de0fe40348895101647243a781c5295209da13dd25f14e509de3a7827704f61384aa5827c89c330045f28abd12fa20bc4078c6084f71d3c13b80cf04fa30045d48be5105e285469d827a84fb1d3c13b884f14563c7c696882f17c62e9c13dd09503fa56320e2c3f9038909de5dc9213177501161d9827d01da0114048835326d90116022827d019e01a444a880b239250cc34a84e3092e09dc1708375086a09ec62a88210e9a1f6c895954b055a284213dc6950de2207213bc04509c2125c13e8895101647241d9891104ee1e6c3e887d50dce1bcc00b828d051207240a0832f19ce1e6421a853d225639dc5ed903910bd09de1d98911008a09f434a82770df20dec24b84e100421a5444a83b306a21d345228edd12d61bbc19491a684ef011424b8021049246c41a88edc808b09f40768069112a202c8e494330d2a0ecc13b87d310ae24443808247008a144c3fd837a84ef09f407680cf00d2225440591c928661a541d985cd10ae244437b87010e1a0924123827b008a09dc00b942d149a178c3edcbaf0fb62f5c6cf8dc092fb30045dd8abd1b81244640c837a90af0b8410b8799012214e424d45cd84fa03b4034889510164724a19869507661cdc3ea80170b9a206424d837b042e02422e6c695076617341bd87fb29b1173634a92ac8adb1f4c3ea801684fb07541d9889510161ebc29c838323924cf421a917d00d21a54488832904fe09c413e86f90dfa))) (q (q (ReplayFast.packedGroup 6 0x1352012c833142a33a468a8a1319b2340c2c2803d1a3a00945bb8bef15fe11668cd81cb230e41148098f50804b20cc50985851a3a28546748d89143631bc76d803d0f4633847479147004a1fb40d682f711ae26546d9857886ab29fc1aa427d819a177400980190ef61dd41bb91c902e61d3c13e8a7f158e0d565838bfd17fe2edc5fd8beb16f637d4427884d080218147098831142633644b58bc71452404c7a888d6819b1dfc77291c92a0618dc06685fb0a2e0bd60b1809084fb00642ee827d17da2ecc6fa80190ef62fbc1bb8b770bba2fb48e481730396461c65e8a7715fe2afc0098bf119b230c417a87a920263fda17ac013183a2fc213ec77b002617741bb91c902e61d3c13e8bb916de2eec5de8a6715de0ac641887a3142a43b4681884d230e435213ec74f0eea1dec8e4817300260ddc2ee827d05ea3014a97834705610bd617a8ad31806387c5458831068e285450d82b11a0631bc21f843d1ede235c3d290ed0a961b6a17ac34708820ac213eca5b15c62df45bf8b8110621e8c50a8a1b142634fc13e8d0318de33648cb884f03961b6c634886085630e4c4aa8a1f106220e46014191819a17740098019105503362ee80190fba1dfc7728377002647243be87750d1e18dca0b85fb0dfe06148e58191019907e610c95788323178c9c140f1801e2cd4aa98b5e819b008464a8db11ed607f47c694e729da2a547fc8ffb142a350473a89e880331dec3ba80130bba1dfc7728377239205cc3be874f0d1e033407881910a2a1cec39b81f900320b9c12582b10b6a18dc414923f0bf6160c41d91430df213240c2867529ae1afc2f181fb067a539ca768fb11ff23fec4e58a151436284c9ec8d031a823b6c4c38cd91862072c35182f506aa40a459b8b6d0d6a2d421aad5a90076042c1aa8ae3166e2db45a8804b1cea13e4250807086ab40740078ef715be22b217acf8316310ac600c824b0042319c40c81fb0d7e33420fcc1910efe4c7a0c8c0f1019a00743bd8775002617743bf8ee506ee47240b9874f0d1e540c17a83550e9a0a4c925886503f213a404c85470c7217f4158815118661c0432884c929ae539ca768fb1105e547c6c78a1514263974681895919b236240c8884f0396136c0d58a952aae38cc40a800f080a31fa1aac0cd0fa6464c00c42f5855635a2078c0cd0efe3b948e4868f282e03c44698663003103c63bf8ee5282e472474c80cd00421a3c98f873b0e6e006412580f10b523a548b685db0b92319c37d88190d7e07ea078c68f08b21b0c2b281fa819b1dfc772837723921a3c0788e99282e08a4048816301e617fc67b85b123964c7c22c8e971fa6206406642298a2e12ec11440f18bba1dfc772837723921a3c07880911de6145c439862d0c6e552c2ff88690faa05440c4818505ea293422c86fa85eb0ddc3bf868f0a2e35a4992801323921df4264849105ea268c1aa8c0316fa2ee45e48ccd1f750d5617f865318fa20646048833142636241aa8da70b55194e35f882f070643f45098d8906aa0ed42d5cb871b322e121aac653203a530217ac49106ee1dfc34785171ad24c94009877b0e9e0bd41aa85ab0dd63eb22d5ca9505fe0a4c81a8c0910662854509895919b23624aab901d1f9e3beca60435598223002078c77f1dca505c8e481630bf6177400985ff0e6e1dec3ba83770efa1d3c34785ab24c21afc4d380f129ce4de45c940f1802618dc3168163106228545098d0319b236244ec835501e2358c06683f918692766a6b94ed183616144278e4b07f2318c0e889d898c73f4432949a78eea004c1bb839d134e3fe4a7349a786aa3b322d5c1631dca17ec31e8017002618dc31689a71032318c07880cd024e07446d385ab0332263c1fc8c890f8230d2644cc010be6300a61ac63d0c6e18b44e58c3498c7007c27386fb049240d4a7394ed2a3e3fe424e85851066021450a810919d246940664c1196ca300c6088b7c98372d645e68b71182311041ff85f2934f005c009881d1822450c1aa84c929ce53b4a8f8ff91b3117763bf8ee523921a3c2ee801d003e058c2fd9417137e18dc31e81d710421c1474b45dd8efe3b9434785dd01223bcc28b8873137e075c410870518fa35a22eed1c9134e177460d81d701fa36ea60dc3530d1e32224d3c77f1dca1df434786ff1b76075c41087050aca2072331d3691ad117763bf8ee5239217fc2fd9417263e1cdc3168637002e17740eb8e990cc636ea2eec02104961772331c0cf0efe3b94a0b837700261dec3ba874f0206229ca539023113620f45a98d55131e35ec51c8a0b129e54a21bbc77f2392059460d8377045e4d3c74c8dbb137e03cc8ef897c86ef0ddc3168c1b23920594009877f0d1e18dc772863d0c72005c15685ff0a2e1cdc1ac89a71ebe426c1fc8d4b0cc6300c5b48bcd2966318c04880cd0212049c0428f991779318e95993568cc70ddc31e8639239205943bf8ee5002e17fc28b877d134e4d8c3bd862d0cc62e5261acbcb0212049c0428f991775198e3a785170e760d641fb83f50876198a60dd1c902ca1dfc61a873b0c021dfc61a8739239205943be928906a227ac00989a5002e343460d94310ad635f47788c9b29fe43141db86bf18c530d634793e327e1306e347801321b61df4a2392fe9453161468e435986ae0d62508c80f109a1644355486da73e) (ReplayFast.packedGroup 6 0x31fc987889b16c631fc6318b5d0ec6213c2018ac913e2216c9778829166a2d941328b3516aa3fec2c7876315be295c50a8a1b1a763b6c4c38b5b21ea4cd4296857709921ac43fb826309ed09965b28b6316ba1d8c4278403159227c442d92ef10522b7c54f8a5716ae18146228b5b0c6e17445aa84c9105e12bc50a8a1b142609f469d898719b230c43d587a9212a382c27c8c15102209943514c6396ba1d8c56f8a9f14ae17845b2882f142a176c2f18d3b19d22d5c5aa8b191c163dbc6318a7898ff28ac6968c691ff62d92634c89b16a5319e78f899f0d561674631c0d523d9318689485ae986b180c33a4c338ec23df48ff90cb1b793046608957a957f20a455f4c1b822618ca608c89d1919302608990fe95fb18fc3218016910b1f246a586fa8b9b0d24442411d90524fd42e8811f023a1732021c4e309ca20a402147598ec21d64a354ac78c622bf20dac347074e4bf200ecac7036a0072563d587036a05c232ac6551b492afe2ed84e50ba1234606b88d09567384c054820d0d6129666b387b714b109ce03285310a52129c831827294eb12bc407847f1c16082c10682052096230470985310a56167c27e80e10099231e20288c7109d293679781c28fbb1c1c3ee4a49905e341478e4a1f87460cfc35149e98f6e332a493c33f0746101c4938e0c93b317a42d949a78d4e47f24aac987223924fe99785b291a71b1c3798227043e08a245ccfb50121135629d84d490d317ac56c48439b26207241dc62f1a3520e662d88111339205626486da8ee71a4404845cba36e229c30685ca8da3204436883968cbf081432f88be8ecf3184418473b8572292237fcd9307011bae3b3820921291afe30380df1bed1ad64198a151a0618148e18cf28cc702746a1465f901e204c3b944a7a16e1ab43558205094d194e8e486f28c47176c69e86370c1a4064a5745c9a446471464145ab80d2435a2b2d1230c4203e486c8d070e7a1ffc07744e9837a4e4a26dc5e90b5a135e86c80ee89ab160c2af863f0ba103fe1ae80fe88cf004c74d4191804233720b6c0211f2d03d61a9819080d7004c035409181ea02420b0c1610121059e0b3809081d703ac04840ef81de0242076c0ed0121040e0b68090818b031404840c981920242061c0c3012102c60588090803f007c0814171803e05c200ec01d02e111665988b4d1a6e2ea21bbc77b00322f621aac3591af90ac6a2f8bba8453188c4df41a1963a0e9459c4191843e07ea0b1ced71f5a02420aac8430ce9043636186230b6103ce00c80f191362e22066cc051d9636ba012c68f1052207441d8d8c80331dec00983770efe47243ba874f1dca177400c80cd004a3a64114941702aa0684158801705ce03c45b28c011596300c5418b0b16fa2fb45e48ba7165e488c3d184d3145628944d48e6d19b22be475886db1afe233c23381e5021903c63bf8ee5004a17743bd81a10eea47241bb801904523a640aa80530fba004c3a780f10122058c0798cf70b6246dc316865f0d8629d41fc8191073a24d47f441919172272c7478c0481e31dfc7728025282e0ac400b81a10eea1dec8e483770bba006411480cd1d3205543ee80130e9e06440f780f083231a3c0c8881c81e3014c0788dc306aa0f22078c0f129ad0d56194937a81e30cf4a8f8ff9105e22e44e58a1514364f646a08edb0f4603c4ad491471546013c59b42b19dca2aca0d0c77f06ee009411480cd0bba0064009868f03420244415883a8343004c4158ed682ab1d3c5fe8bfb16f620bc50a8d032446213c5c88b6307f2074c73d8a7510760242012c5dd0ef61dd41bb91c90e9e00940aa8bfd17f62dec0d08ea916c506861d38b4907522e444058b2c82ab00941ce80cd0bba004c00c87dd0ef61dd41bb91c902e61d3c34782b118022b2c6018a8316162df45dc8bed179205543d18b6517260d545a584590632135442f8a371476340c76d91870fda16146c581a10c0a407a18cd19b06323e2a22ccbc90b0a004c60187a31596134c76884d5233608ec7524355901624fa158c025019a177400980190fba1dec1bb91c902e61dfc3be868f05622ddc5d98bef17e22f0ca1a8a7715fe2afc50a8a131a063364514845885633b943a783550562363c557435580262e04602882f142a340c9118b9716d20e9c5a7822529f21b24a70954a85631e8c6f482b1249a2dfa158c7a302e61d3c42782b114b62b8c5b7882f0396286c5098e8f1db633643f687ef194e2182158c74f109a1e8c8c382b10a524aba158c7a302e61d3c1aa8dbf05620e267d9914686ab1e8c0b9874f14d62bcc158cc45105e09f650d8a131db633643f6919b10be3f644304025819a177400980190ef61dd41bb91c902e61d3c13e803d06aa0ac40128bcb14d62f345798bc917862dc441887a3142a286c5098d3f1a063b6c66c8ef70396461c1c442b197722dbc5dd8bbd14ce2bbc1588bb2804b1d3c3ba877b239205cc00983770bba0064066827d007a0d542c280251802300c5418b0b16fa2fb43d1824109aa217c51c8a37147626a46818edb1f7e072c8c38c45132e1fb46c5857889ab2c2c5418013180618c431788d71bc63dba012c5851066285450d8a1319d2340c76d8d891a2a00945c08c051c3e2fc40e591871ede31144dc899709ae3bdc31a81ab0b86334c26a44d789b63efc26b84d58da6)) (q (ReplayFast.packedGroup 6 0x214429891851f5e1a944ac83411156281c14a8903122a24c44ae8211193602f46f44def9bc600ac68192230ec60ffc4288531230a3ebc35289591a820d0478e8f6f140e23f44948915193627341b583ad042200246f4c1dd256127366818f1d07fe214491189590682164c06d895d02b206944e64de39a060ffc6ee8851244614c48c28faf0d4a25646a0834106ba3cac1b783af005206044558a07120623ac498861f0b26036c4ae89cd2966110e2218445215e39424e6cc8328ca27348574ddd802622245c44ca9947a320a64dc3ff06820f5499b82f31479196e2c990f48cab196c32a4c1995962a0c60c4295859a4e4414a4c8999363222653c3d307b206948384c9b9136225c65385e71a82340c1ff835d1722488c4288faf0ec61d3c3018b8f171643643478ca9001e1c4c3638d7b0432326a654c35d195207f4363871318f1376e1d0861e8ff71fec86393d481cf0e840734ca7913603c46818ca72ac6370e44b8b90994f075c3678d0307fe0f345c590490d1a225c5c892231f5e1d3c6538b8e8f9b1a543e649cd81060562352cae71b862c2c44c89cd019e2c1c3528aef1b862c2c6a08d0307fe488c4288faf0e9e1d8c3018b0315f61a3c6ed8ca903fa4f5457b4ddb87422b5c2f585ac939b1a945778dc3161601fc03e807b00b6015c02c8d411a060ffc1a0836b06de0e740fe8899160e0e7c1d08adb15ae17ac0918883208a2c4c45d8afb24461c4c4e6874f102e1b1a6e1cd4107fe0d046e180cf256d371e3b18d429b871a945778d0307fe214430185b1093a0e8c4198da5943636864c389568d4b340c75986a5125f353458546a59a820ffc1a086a50b264ada352c92f15b60d041ff8d0324461d3c4168af71a8233a44ae8da101b60dbc0fe86a515f61f7482a86cc9b430d044ae8d03244601f403d805712b23684480892d02b242bc99b4da18682257402c8d4107fe244c14a8d8f87463caa14ac6a5052924be6818e1f244601f403d805712b235041ff8341075a11041b58c8328ca036c2c9815912ba240c49790ae9b1b004c55b44838906428a6c5d225002d361ea598d81907a300a6bfc3a7169d358e9eb905f0bfd350e4178ccf999e1fda68dc68f00324f52688c67f069b0d345024d0d922a0842635c81b067a31aa0d9c60d036534160bd817f026533de07785ae98671d7c61942df85be064c03c4ce7820617fc773877282ab075c0aa4cdd8eda37bc258415597b22f540eb8bcf03ae0552668c0cf0b6533361ac881c997b087403c4c2f8b5a16a407c8c25185d1ace07d86b2994f4a1c3fd4c9b81de16b23a5c7470e9615a428c4c8d87762732644c881107931fe04d94a698cb02441be4acf9d8a2d3a564c6970d3202424a8cbd50f3e2f4a457c951051e22ba4ffc4af1f6e1614302860713fe28ac78f8c670dd6384a4ffc5851ede461c46b8c67202618c4a24495197a622048198bda919323245f848af802620f2420cecb17dd20562578fbc8ff71c1480b43ab90461a5440e8d931eba145c27183ab0ff51f363df87468ee71c6c4f585fb0bfe159c00b471b82d63192122c09b048a4d5a37fc79f25291b86202917f21851ace22f82271a2216bc1be84bb1b25117e1bf845f070518ae3f687f7058a0bbc7ce461f81ce0024969445f903639e46c9442d885a10ae313842b08bd10b630f8d0701fa10b42d886c309761bfa30fc62b0c3e1acc321c6930ee518ae2d8861f897a4d2a22fc62b0c4e341c113845f0702166640d8ec31b25117e31382270c56341c2d386cb159e1dca0b4c23313b900565fe801517ed04ee37084e3108503262f0882302760ef4064929d14d203ec33786570c3e4f848dd90d08193226c09d80c9196205a2064c0c905b7226c6c0415591762f42064c8810192075c5ed80c9111a226c80340c98bc204ec7b6889b11022e5c16d813b1eda1c342f08823111a19cc44d845f17162e0c59c8b950ec603244a7859902aa40a2064cb95145628e44268fbb183a180c5c4862d211234f4779881d1f6a03222cccb851e3e253c84a825925e205560848c888277223444d8881172e04ec0aa889b0b321c348034599827622042cc867329ae2e5c00782648b33178409d81550e360b6c2f0953509c6445c31b8b8882ab226c4468b951102178409d889b10462234423845f289605545c5839d172e2e0c5a989ff067e401c5738a5f154e2ce42cc820b21122e3c6fd80ad115e101c4e48d3b19b227e4856908d0fda1d5422392a48b331e5c34a953482ab0e7422f88230ce62a544c794d702aa4c3c3b1859882ab340c8568b968277178441188810f9a226c44688150d1a173c3cb84e51592055409d86030cae4cbc2ea811f2276005c3ff821d04961d3cb048edf131e1e6c5cb8d95172904ee411888d0bc2211c34687970b9e13941ce889b1e7204ec06780f901de190c39e87ff043a1d3cb048f8082ab1f3441185e128ee205434687971bb6389a09dc5e11046175409d8154902b208c2f0889b171218dca1f860d03ad1f3641185e128ee015444d8841191a04244408b970e0a2d4c350908f20922ce411e839f067e0e5c63f89510c5a31bc40a87cc991b36842ea4c899a7a2e2263fd5cf1472253c1cb8eed17191e9e3d392e298c713249664ac99bba160a3f5c4af09a63b5427987eb0d5509f659280e1175d09965ae8b630ec6) (ReplayFast.packedGroup 6 0x1ec02d805700b251ac8b18d511da50ede2128b0b076e109458587dd1322315444b8b0698ab1fa445791469323264456b80cf0142028c4fd88f7074a04ca4c8c7dd084a2c2c02c807f00b601f402b807b1586029405383bd01f6225c5758aef160e22bc3fa89fb1e3e465457d8705132126de1d88d470142028c1d88132884b016402d807b00fa01fc02b89b728d61f742128b0f18aa2b0c64183f906f6033c64d8ae6936f10945878c55019e016403f805b00fa015c03d87dd15860284051868d194e26441ce8833136e28745838d35192e04cc07b8ad6994f02940538703160e1d4c6a14c9b8142028c1ce83b5106634e456b44259936315406780a1014620bc50e8d3502662b5c212837b076a2b9a64dc39d084a0dea62acc55161e48445734c5599362b5c1d887dd10662854681805900fe016c03e805700f62b0c1c083f913963ebc3a78c551821326e57383b506fd320e7f7882e98ab41ac5834c0398223a423eec0a501421f74573889b16160e9c4188a1b1db6248c4c38ad504da08cc37d84c90142029c88c4ad5814a029c3cd87bf0fea2c1a54cc0a5014e371a51fc49d12ad28660898130939b41ac0fe88ea936f029405388eb106207f450d86c71db63d6a492c8251625216e42d8e1e9203333c41847cd8eea1f32475c831198a42a2447c89515cd21ae4498ae68fbb1f743c4cd4d0f111f764758b0b0e122c1c02c805b00f601f403f80570fba51ac12a886b14322484480486b91d62c2c3848b0700b2016c03d807d00fe015c3ee946b014a0284053886b046609b449089fb111e23f64db8b0e911f223c573486b91d62c2c5758709160e1a5405080a710d62494490898913f613ec26490c10f36451a435c8eb161621ac02c805b00f601f403f80570fba51ac8548c550e122c1c47e8985120327ec48089bf911a2c3a480c0a5014e26da47ec35115c62bac34a80a1014e255c27d86a909924304921883d0f363d3a1dbc37f076e2b9a475c8311436248c3ee882d10d6095405280a104da08cc41a8a1b130e1c8434a80a1014e1efc88d870089d31a5427187010ba213a42eb48e781f62bba435c7dd0d2a206441086e510522c2c579886b15d510962128ae690d70e9c02c805b00f601f403f805728d6095405080a7106a286c50e8923130e34d450c90a909fa07f424e84af15de21ac1c085b124de53fc3a287470a6e0b5403c486b8146033c07d922915ad1f763828aeb0e061f745838b0b0d2a029405080a7106a286c76d8923130e42a427e81fd093a3d6c36547dd8e0a1e261d38b0a8ee7331c27d472990c2217c0d6865b156e2bdc60a465b8c5e2efa30fd197063910a660294a313cd10563f7841508510486347812085f302f417c43d99b2602521b2c2a707e90676097819d02650b0e1d98a3e84531b1436384bd0432088c1148078852b086411189be82b31dcc28b835881cf1e443c495c2817b377405e844317fe22746ee8b97017b02f41b28d0307fe05644288d4106ba3ffc161861e817b340c1ff8c8902b221446a08255017a4c7488f40bd9a06488c1ff88510a62039c166802b0d4a25641a088ab052a240c05e4365991205645c941a58bd2178c56a415986ca3224221889d17f502f64ae80bd001207743ee83d2817b039c6819223059a0ffc42885310d4a00ac50389311196244c455890312b20d041088e1b243a02f40ac8083034a32a21b2c89d1a060ffc07384431a820d041ae80070cb63c741ec83652aed196e221835d1a06488c1ff88510a62039c166802b0d4a35041a090f5030255da30fd11f07b30d0435280e70056340c1ff8851244614c414a895d059a350432d836a8587039c6819223059a0ffc42885310056110c3528d4106822a641d6836b223e496c32d83d881cf35041a083ff06de00a422186a512b2340c91188510a62060430f86a101ce0b0c455925b120625743948ca687b3340c911895906822574220872919050b0e1a08d031bba32244ac9111058635041ff8d8e8587110460140e79a820d041ff836f1a0621440c092231e561a944ac8593016e21ac161911107b206940ac890111d2039a435c0b70b2606042988029115623ac073461f9a820d041ff836f1a0621440c080291e56187c2c980b701ce340c1ff8851244614c46ee86a512b20d0447388eb11fa22ac4b282c322222f9c3eec3d9088a056230fcd4106820ffc1b78d0310a20604911853100523cac64486a512ba187c1d780d315962f8c8f6886a8c3f0d04681922318221c8c6a083ff06de3cac644835d0c3e550c5f1461f9a060ffc4288181244614c401486a512b20d044b288bf1156281c48188eb1262187c4e6921c8887110c2c78d0307fe21449118531230a1a946a087dd1bc600ac64d83ad2b6d326e3ee8de31a06488c3b183ff10a246147d7895919352a0e34793d48fbb0f341ae88491a0632246ee87e924461d3c3b183ff10a2110c2c78531230a3ebc35289591a820d045418bd727522f8ca73868f0fba1b1c0fe8f2b06de06044558a0711d624c46ed44439a061a946448def150637743f48bb91ede24a447e8f1d18060ffc428922312b235041a080071bd20dbc2c980db139a257422183d49bdf340c6ee87e924461d8c8c283ff1f5e21444ac8de31bde2ef40038c9b9bd205dc99b8c9b03ba29744964de98056340c911876307fe)))) (q (q (q (ReplayFast.packedGroup 6 0x255c3b884fb084a12742648ad70bd21b4c3858b070712350c3cd87510e021a5458146d3962a1bf434b8cf68b7b2bac1db81c50142029c4198a1b130e13ec0208adb0992134c5788afe8acb17a42b244518c8616c21dbc3b715c61144575807b00fa016403f805700b641143c28af3104e2c4c22081c51062286c509898719b230c460e8ff70da6329a228c3b715c62bac2288a1304d111464128b1310522bcc3ac8a390882071443180a1014e30c481485bd0ee609a21dbc3b708762b9c2288b13089a113c00b882d0fba20ac3ac89fb14722bdc3c480a5014e1fdc85a874f1dde2c0a3eecae700fe01f403d805b00ae0164414904501d21e2644e8b068f0b20b42da885b10551d66696826881d3071407443b7876e34d43ac43b7876e1d6650e82688e370fc4354c16100f110960e280a1014628621dbcae71312071403f807d00f6016c02b8059112a2c3c4198a151a0635041db83f9081e213c56f874f067e0da40fe842528d61aa44ab4425902e28fc36543b795ce2254587881907de227458383b700822b6c44a8b0f15322bec778881907e210941df81d508f650441948709189a2bdc4f6871b00f2005c31c93ca8e1317a49bf86c781f21cf2212cadf038a02840518ad7225204c4099811301c22bcc8e58aee876f180c0e28833142a340c7608b03054e3b9457b429f817a33c2134c833038b0e8c1d48adf15ae2b9c44e81c511122c4a0e2c04115b62c1c03f807d00f6016c02b805907121e7c3d18b0315fe22540e28695161e115c54c946a845b2bbc5758191905e12bc6d240b781f64a7c110937e8083010458583a7016d03a63d190df228d02de0208b0b196e02da020c19115e603a4583804115d601ec03e805900fe015c02d904509a60284053888116261e8c8a389fb15ee26140eb88a7093a13da0c8c191130a03a4583807b00fa016403f805700b6010482280a1014e216c58987a3228e27dc66c8aeb10be13ec3168af7099243440eb419181d22c1c03d807d00b201fc02b805b0082411405280a713f61fd43d18e1e81d3226457340b780f601f402c807f00ae016c02092bf2089010605b8adf0082016403f805b00fa015c03d87dd158609540748b0b04d22c1c0c8946b19362c3c4c881ef045906461348b070e0602dc56f80e916161e24020881904aa0a7c3c28b0f05f223ac57181fd06b206446e9429f84d22c1c0748b0b0f122732134c0b715be03a458587890082206c02c807f00b601f402b807b0fba2b0c05280a7084a20c44758a1b03fa3b6c4c387f7213a255a074c0b715be1e24020881b00b201fc02d807d00ae01ec3ee8ac3014a029c44b8b07115e109438288bd215207f46e986c7093a1d3c4ab8a010fe102de4978ae7016e0ed4020835115c6016403f805b00fa015c03d87dd158609a40748b0e84d302dc3ee80410f120cf402c807f00b601f402b807b158631544758831160e07f450a8d3b1a0609a4835946b0eb2300c33d86ab1c3625741fc859111ce0e0a134c831142a340c69d807f00fa01ec02d805700b21d3c42783f9070603ec07b8aef0f2251ac33d8a11185502de020835115c6016403f805b00fa015c03d87dd158602dc5878ae701d321fc4498b13160e1e7c22090b51d3e451a05bc04106a22b8c02c807f00b601f402b807b0fba2b0c05280a7016e225c58388af0ea61fcc4fb8cd915ce30744418b12816f2b5c3c4805900fe016c03e805700f61f745618b0b016e315458340b7961601046c9847d0fba0d743c4833d00b201fc02d807d00ae01ec5618255151e02940508a4711d620c450a8a1b143a34ec4918d3504da076c134870328d62bac33d8c2b136e02dc3ac8e0b201e03a2134c819103602840518f5d14322bca020c05900fe016c03e805700f61f7456180a5014e0edc0fe804128d619ec1348b070ea21ab469d829e84d309a44358b0e84d3016402d807b00fa01fc02b804128d609a458583b703fa1f747218ac284d31f7402c805b00f601f403f8057008251ac1db81fd04d2016403f805b00fa015c03d8ac3014a029c854891f124234ec4fd80ad161e222c58388af0ea21fc2134c05900fe016c03e805700f61f74561804128d60edc0fe80a5014e09a43848b07115e1d443f889fb1e3e2492134c05900b601ec03e807f00ae0104a3583b703fa1f745618269123e34ec492c0ad137d09a61ce8041076e07f412a80a5014209a411989250d321a5c1168a9301da320a492c82100b2016c03d807d00fe015c020946b076e07f43ee8ac30142029c37e86f909921e6c492911899070e9456b4925814a029c4c189851a7627ec05687f5161e222c5834041924a01045854925876e07f449248bd917a451a492c82f1436248c1d390a8876f016403f805b00fa015c03d87dd15860edc56f8d4d161624945878c9b19062bea653c0a1014e13ea64dc3ad041643946a890a89907016403f805b00fa015c03d87dd1586353458583b715be0eb44928b0f18aa2c1c3818dd31a9a2c2c1db8adf075a32d424e8da098ab02940538753120124961db8adf1a9a2c2c1d6805900fe016c03e805700f61f745618255014a02840538991160e10943468aeb1062286c76d8923130e09b411984fb12ae132424e86cb0e9e1fc43cd879f124a4eb24c8c3ad00b201fc02d807d00ae01ec89a946b041623aa212c07f00fa) (ReplayFast.packedGroup 6 0x22f62de83b6882b12bc65186ab059a220a050c4f9076d01ae44d806b171100e601c80a0812700e404940418072010420a48b380823062458c039008229d2456c03918cd09ce01c804104e522ae02090d48c57010431548a9808230ca452c041156500be01c8041005d2286020803913fd1e9e01c80410f4d129e0208039094d198e02080390cc51ff601c80410ff902a602080a880e3010401c8070913300e402088e08913010401c8488809f00e4020804e9127010401c8b04911f00e402091d8911701045324471808211c226cc04109b10d2e01c80410695220e020959690ff00e40208dea90e700e40208e6a90d701047b7485b80824f4a416c0391c55209e0208f9c904b0104823482380823822410c0391abd00ce0208032903f010491041118072044240bc041007222b2293c0410072149a3f8c0410072271a3f3c0410072379a1ebc04100720f5a3eec04100724f7a3cec03923d900d601c804100691e2601c804120b91e1602093548ee701049a94771808249e23acc039008248ba3a8c039008225ea37ec0391fb11b4e0208ffc8d5f01048ae46a58082432a336c0392165193601c904a8c3700e485b45f7808243d2252c039008212922eec0391149175e01c88a88b7b00e461f45658072010460a455b8072010476444f9808200e446b44f78072010445944f5807201044664089807201040444487808222aa233c041140d019e0208066884b010446543d3808231121dbc0411c250e36020903e867700e445042df807201044b4406b90462084035881f1032205c1c68dbb114e179c16f93cd26ba05ac19d874f008e0b8c17082d707de0edc86c889b01864fa40fd43b7914e127441e828b061a29f408193d710e618b4226866c8677208c410806b114e0e3416f93cd093a179c6dd888d103e20f430d889b076e0a2c8b885f90c5a5754a288a3918220cea1dbc18721b21cf43ff80c285bf208c410806b114e0e3440b889705be0edc8b88466876f0b7c44b882110460e34a0b806b0bce229c446881f103215043cc82e3076e1f9c39b8311214a57221dbc8971042223416f882300d6229c40b806e85bf225c4108823071a505c03588a71b76207c41e8819102e177470e84bd04522a0c4698a4105be1d1c3f3927f0ce6003c634438d8c1a01aa19cc0ad17ca2eec19c8abd0d5d0e2699785f724a909ae020803909a61f043fe883484d34cbc8e5422d868e2df20f5d58117e107165be8b711b322dba0d1c1c9023e05320bacd9302e906460e4811f0291007600e85d6817703b489d81488173010401c8959068e30747dd844120524824351855b2012022405d80b9126225747ab83db0582433a0bac0ed06f900ee0208d15007503a6010932a814f15e48c440a38c9a1a8a01fc3d307b605d40d1403d9ee60bfc23d403b956a4d5201ccaab01462b2c01e8039007600fc4178a1b143a261c69a84f9093a2adc30680a70bd22a5c2d880cf075204ba053cd650079029631f8abe807b029c5538aaf1436261c5098aab014a2aec618803c814b00e401f90b8807b00ec6c68ad3007a4bc455180e91536064477880a4832303a454d8d8d15a6028c565803d00764bc41d18aa31de22a7a074c0a315960e9c0518acb106200e401e8a1b124609ac50e8d35142630c46c68ad300764bc45888397153e0cf40fe8aa3154e103c01c803b070241cc074413d844a0ecc19a871122720a44144813327ba3bd4029813d11b904ce1d98711044a0cd414891390846325c34893bd01da014a074c0cf025e2a5a053c0a3105e2b2a052c1eb153d028e44d8aa681430d24a0940938082362483e811719b228a4431816f071a46e203fc7ad288a121c7b4407d855e0a9c0b3815d0a1a01e203dc6950dee50bc7d48aa880b72e241178e8480b31b242488c9480af181480140278082009c01c88b0808324bc36981c500b2016c03d807d00fe015c020946b1062286c76d80a5014e1fdc3b1888f161d010604981c50b7a2c1c050804101462c0c347883114363b6c8a3879b1e1a1d1a051c5bd160e01ec03e805900fe015c02d8041208a024c11980a5014e1e744ea8c40808307140208adb0d1a02844188a1b130e1c1c731895681431d3c2de8b07038a02940538900812707140208adb014a01fc03e807b00b6015c053805901d22b9c049870b0e0e2c1ca35883114363b6c44a88fc812708b40998af301462b5c2f18ae701d2010456d879704d228540498afb0d1a15942d58b0f15be1a94a9a8ae2812709a450d898701d208b457980a315ae178c08e84c90f2e04cc57583b70142029c27b849d03221be40498ce3161d064634c8cf68127286c76d8a151a76010456d8ae701462b5c1df80e900fe01f403d805b00ae01643cd8ad507122b0c58380ad03fa024a099c0e915d60edc0e2804115b6028405386fc814703a457583b7038a010456d80a10146029c0c88aef026620ca0c8c22d15e60edc0e280a10146176c1348a1d1a6a04c408484248267064450d8a1d15f6261c69a8af10266132407084f5276a2b7a37ecaef032220cc57d8a1b12aa2bc2212c4250ba903a603d807d00b201fc02b805b208a03a4369cb070b7b227457344258c6e2bda074c0e91c3d08b657585b5076e07140208adb014a028403f807d00f6016c02b80a700b216f4a35822d1066286c50e89871a6a)) (q (ReplayFast.packedGroup 6 0x181c1b6884b080a2e24038889d17aa2ebc302860714de0f4c49c83b71712284c6188cd914363b6c0788bd70c5615d44448bdb0c3e1fbc3d583bd943e13e21d5c3af095e20d450a8ce90b3a3c0430383af106a285450d8d3b130e22c2187c3b120e90c3650a844316b50c1e5928b730752572c2208347051f48dc017428d9de2089474490d726861b242a0833d1b2653e425d928f0926124408080532522468c14682910bfe22547ca8233066a50143cd87d111362f6c5eb8b2516e611041d48c4684a326249de422f830600ca114c33f1e41075e044893c83430cfc241415781ee262464b4153942630c466c8a15257608d405c4129900a11ea079c89701e6220441e81291092054c80340f38252179c440883d06ba01ac42488971722401c7d180f31af62e3c3a980f1236e05040678a0a81e71c4c079868f0451054e007867301e205062f3806b0c1a229c48f90d92572040a094c0191df90416ae58b2680b72d840708b2a806331447d440198b1e0064018805b0d2a0c1a02dc10500b60ef400c881b0b1e03c40eb828b00f71a6434b80ed1c9d016e00c8677112e220441e858f00622aac34a828f01e208bc339805b00f62f846eb8bdf0b0a314c43e407b80b6178400c8aab01e2163c11786730d2a00c41458881107a225c6088677113601ea02dc019155603c42c7822f0ce61a54018828b110220f444b8c110cee226c5c5805b00f701ec78f90930d5501ee51c8b8314be2e445c38b1d1672466c2c2815280b71a5c34a806b025234f431b903a806300642c7868d060d006644d8897020a163c440883d00d6006401885e1019203c40eb822f1a7a18dc7dc8673222e0eac271828f1b262e2c02d8a391839016e6088109020a220441e858f1e3e253c0fb81fd220e23e2018c019020a163c6e1805b0bda0ef407881d70062163c440822f0ce6263c5c3883d171616143b18b8314be2ce42578fb707f60c64303860500f610041db84f91ea618c43fd407b8be6193c31882090141016e07888810032163c117898f00b60a2c5c381a10b0a055a02dc58f045e19cc6e18881003220f45c58b1d1706297c5c38763154e12bc2c283fb0c5a01ec02d8a39146e22b4681886a80f700645c58b830ec62e1c52f858f045e19cc0eb88971092220441e879b0f5601ec4508b3880f701ac3868a7500f5006644b8b91020a2aac382858f1092225c0a08db11dfe01641138cb104a203c42f0870500d6006469e86371b8909465c38881020a2aac658858f1092225c0a081a1107a1614078822f003219cc4c7828f183a28e451b8347133e253c681890b289e3454234886b0d121a1c08b85bc82ab0ab497a41298c7e04a2082c89b0209054e1fd88a0820b225c2c782db061a04145a981530bda21242c78881107a09441e2803102a9054e440858f107a35ec07881d7045e1a543398a95131e32244a68a3707263074007879b0466054a082c30d0b1e220441e80f1045e04141878672915f3b3c5b0430d861a03c2187c89718f10c3644b858f045e226c9ff86730032220441e88af184621246818c89035d0946339800f1079093e1278251061a0c3c7f846b38d6612d2557cb5501c22c7a00cc1d70d1a0062553cfbb195e46ba3fdc5850ec628e451b8f1f133e26a468186ab0b3a2a9c4354019845e00643fd4aab8b1e0c1a479c39511e604ba0b3c16707e12a9e873879c95471eac11c8c46953f36ec0784a9b8af2019c4cc4a9982c23baa183c1d701e107ce18381f2952f1a4424986c486a70d4c6ff4a9392561592547c5bd121d2a0e06d80e3117929d662c8f7a94cb013c41a4647876a191a0acc6171d2605940ac91548f8b2f9c5fc925917fd0eb61d68a6484a7094c78687c50e8d29961058cee90731e8c41c43198f560c62523c06b225d288e3d48564935f01344d743bb905a0eda16ecf9b104d05b624b8a46828301ac389816d0776089464682dd00a6050494193bd0706364c51186c905c612e40798794926b290473e42dd844a1c4c1dd82dd1269291e26f95d8947f0d44905438f902632946c4838e88ab115425e809494330e94ae58e7120ad1ace03389768bd717ac1de86b2941f262c1db4a078d1e194a500c35318f527fe1dc93ae827720a409d49f7812216b24f6c4bb06b127564b68564939b138c81049c781f60ee4112845e8f0f12f43c3449f8baa4e1424f42d980e63ddc16c8c968fc703f432187e300f126fe1bc86ca837b06f46ef45519b263272219c5db1795001600282eb8d021e8c507885f147228dc73689e10daa15447e440059b6e394c82082eb282a06b427b89930aca1e8c7e489ab000a28ac7368d2d11460e144184005909e21340c182c10a460f4c002850085d71a043d182eb147642d48cb82f3086653aa175c7a31db631bc3f782eb114526de8cb87ee88ef18344db851b0aba026433a8477263126de3068c269323040c6b14473915e11ca4c4c6910d2603b23c3c7870d9926161038405248d25ee10b82c292d34a244f54957830617da4aacf3b17b924be5fa83a316c12496608884c88e711cc5fa49219802386c5f1491f89760d549e64901874633e247ec1030bfd23ae21d8c468ebf1d843af83b6886710cc4fc48e79326100c03348e19ff23aac5a548dda276175246bc21f20e50e3e1c785c291a70a9403c48cd8bae156a465cfa11765) (ReplayFast.packedGroup 6 0x9544038927019e0d7c1b68baf03fa0d5c0774307889a25120b4cb73061a20ca053c855118e0d9c1ae80f117ae22245ed8a6517a220c45098cd918620c1c5b98aa708d21a5421d844d089e218c00b80a71ea606ac0b440a7918e22245ed8a6506ba0c1c553846908762dcc226844f002e2aac5d780a7164a07541da80f117ae0d9c4188a1319b2218c31688610f36103c1a88e3314363b6c50a8d0319d229bc017858522b60d7c3b58e91109e180c16382cb0fee1c142b98bcf0cea4facaf389fd0a123c52053c0f117ae0d9c5e88831142a340c0e58a1319b2349c7198d891862286c76d8ce914de2acc01784f90112156c62e81130b0a456c4ca891b00720d241cc835f0486132c3b580a695671a547a9810f02d32efc1cc882902d12aae0788bd711122f6c463836714ca2f444188a1319b20c1c234843b10c618b45b9844d089e005cafb8b2515563d4c55f8bbe955703c45eb83671062284c66c8d271c6636246188a6f005e156c62e81130072132c5ce430781e22f5c463888917b60d9c4188a131862336450a8d0314de0f34220834720520c1c69386a302120ed40ea8dcd13da2eba234c88917b603c45eb88c706ce29945e88831142633647198a1b12463b6c50a8d0319d20d745b98aa7183e28fc1538aab10522efc9f3883b1ea613e44af8995136211a4748884f0306102403282c7059618243fb85850e0a15e45e78ef1168209bc7f284f1164a16741da81d5019e201a234c0f117ae231c4448bdb06ce20c45098cd9177e20ec7198f5309f20d4450a8d0319d229bc3a787630ed61da45e783b71de205cc5a0915b175e57dc39e932f08d22e745928ae50b62033c69b4aab96e60d74463888917b629945e88aa70d2a103c7ba835102c52a9e0788bd706ce20c450d8edb142a340c3f48a6f17a625443a98faf1d8253ac8768183058e14a440f4a999dee205a532c0f117ae22245ed88c706ce33843d18d3f035a20c45098cd9143631bc45d8bcf14de38cc8278b731de22d045328a75847a247e48b8816833f067c0e148c7912a2f62183cb73186233640788bd7060e0d1c904436781e22f5c48f88c706ce2ebc5c480f117ae0ea45928a5d81f64dfc21089fe92e734244fb4367971221540788bd7173a20bc50a8d3b12e62f3c257876306ce1ac24b9c7e901e22f5c5c483a9164a075446383a7168225cc2c7839d109208941288a5d17a2268c38384571d12016440591c90a821bdc3ec888924e529764b980f117ae2e244178b73142633648278a0b91122f6a4f6d19b09f221aa4b9c8c712e627b45e78ef1171127b60788bd717122e7444e882f17aa28543b183671a7642524c4c3d31aed25ce0788bd7123f0e9c5a048f98cf2296433148c781e22f5c1d18b5a915b1ab4450c363109d215644e8bd4900b043c27c47fb94a2156a3e8cb0906920e4a3e3c1dd05311cce58482428e270ae44ab470d82fe207a252c0f122010a765e88a151a82340c19f88c701e22f5c5ed8a1319b230c419f9209143e28546818f1d19d2163c537870d047e0a742b283c52142129214ecb8914de03c45eb8bdb053a284c66c8c31067e482450a8d031e3a286c76d87b71a8a22745ea81cb104e1fd2386ca6f01e22f5c5ed8a1319b230c419f9209143e28546818f1d143631bc6748b11122e163c27c856509ea0edc1e288f10d6a2134850852f1e06046a14eca1319b230c419f9209143e28546818f1d143631bc05e8ce90b1e261411e8f17122e159449583c5053a428457684a486cf1d8c0788bd71a76340c5088ce903fa29bc789884f095e29e470583f90596565406783670cfe19f45ad88830eb20e0c06a8b89076a2c92382c0f117ae20bc50a8d3b0ec642545ce462b9426362450d8edb1c023bdc7a490ec8bdb04641ca81ad010917862ce959501c90d7e4198a131a3a1ad4050425b867e20cc5098c3119b2482450a8d411a0625743708f1d072e0e5412d8b230d6a48c4352808484b720cc50e8d35142a350419f80e1136637dc097825b06bd0d5e1ab8e448b57213c5128cd910be11cc43d89ca8b371f24685428d87660a322aac7bf1019056630b815906b2339a277c68d0b56271c61d44939b26058a234c68f0b4a12f425d874b054e0abc54c8078888727b46354231959220720acc61702b22154118400ba1b216b42d480ef01f212f434987c68003002c00086b2878b29bc5d7860507a50d7e30386051a8233a42ce836d06d6269c0f0840514ba10920d0cbaf1a8226cc0788bd7175e03846748a6f0b3a06840708ce90b36181c3028d03075e35048c2842512e6244c1e98907076e0d7c1b58f1903be16f21afce07143a34d407083af1a8233a42cd86070c0a16741af895d134e078425a82111ba20eae8988d36833b27846a08a6f175e03c45eb80e107562f3c1d7880f1026161c2c48ed911aa0db4202819d17aa0f14255844300e21c445a043c599d203c45eb83af078a20ca221c1fd14de127425586cd084a019c3a787750bae264c5e981dd0e5e1ccc2aa8480833b35045d780e101e22f5c1d7881306da07f476c840511aa16242c3880f1a0633a453783ab179e20bc0e58a1b143a0f1403883d3084a31bc69a849d0b222d042eb884d03b61d3c366870717a21b6436b84ef033a1e9a1e2cd4101e22f5c1d78baf01c229bc2ce859f1026161c2c48ed90c0a))) (q (q (ReplayFast.packedGroup 6 0x40c0df80a681b3150c06c41bf855a0a9c0d9936b269e005c2b391d111fa0fb47d6410380263fc403580a70206206c67a835882073eb408183f6802701ac00983e9148e3eb40acc103014d004e0538013036606fc230815906122884944850f265906fe18394310a2a18549a7860126c60a9c0df83f5103650e20acc06b225e05647a680130c1a17fc28b8355199a1a54079889725dd0d5e34e83568c974a24325471b805200ac1b847058ce62df2378d27f036d120624087308d671a74714419d8d5e0d140ce44518c861aec4e9442b885612f422846a7901e1a9c6e046a9853600fa333c6911d85198661586d10b85196e1a285d68abf20a437b4533817a401228cd23d007d144e414869508760c1c7b889dc8a13204436884c582161e2225ac40f06a20e041be83b3045512963b082cb139511be3b08401139511a66db90b4814f029c5c44443895e22c4ace8dc119ca036c139803287334ecc2e8436789a60d2627c91ad0a4d09fe03a85e901f216cc61784c084fb33647be4171855a1a3c7af416986561d3c078c6611019029e0788bd711122f6c0b881690c5a1e6c0538b5b10be28e4696827f106106762c6895c82d3282c44e8bd502e21e6c0788bd7014e2d6c537889517b20d9c1a4876b0ed205a413e83d3033a337a13ec4071c1906760b8879b113a22545ec8bd506921d4c5e980f117ae0d9c221819d0ed61da40b4839917a21f4c22387d5002e066c2b288311a7e284c32d8cd90bc609f21ccc367113a2f540788bd702e21e6c0538b5b14de33844188d3f1c1a06b450d8a13080e3b6c6378cd907a60edc49c84470dfa13e43fa8917047a187a13ec79b0fa6005c223872910524b3a0d0c07700ea17a439e4169888622545ec8349033a029c44e8bd50ec62f3c3a98bd30d1e05a43b4876b14de180c0d0858f0bd217dc86c817304fa01dc39e427da5521d2a0d0cbaf01e22f5c44e8bd502e21e6c44a83991426336442f8bd910c2286c4c38a6f06921dac3b4860707a6212c1b380a716b60cfc22390f10dfa1a942cb84f3173906760788bd7014e2d6c0b8889d17aa0d9c3a98bd30ec62f3c347816908de1da43b58a6f164a067423483f926c609f42528baf1c0e47e450a8813034112962c784bd0bee1b2c0fe8cab240909f61b380f11c1a2f5a0cecb25179e1a3c0b880a716b6180c33384a5033a4cbc153953f07e615a49298c60833b2c941b380f117ae29bc5d7827d1c0e37dc50a8587033a33a4681859f1e3a1aca252c60301e22f5c0538b5b07f249d4428446981e22f5c0538b5b02e222745ea83670ea62f4c3b18bcf02d211bc3b4876b14de2c942348baf04fa381c50a8ce91a0635040d085191e3a161c76c8067109625dc25a859e88d303c45eb80a716b632ac234446f81e22f5c21d830719c21f4c5e844698d1e3dd4234846f09761d2c1ac82a70e3511be36585b103fa033c8948d3106d911a603a84bd0b622b6489480c507e10e6644a839917b105a61b38bd501e205a45eb44438e9e0d2446343c5887642d21a4c89d17aa05c43cd80a716b60d9c0788bd71d2220c450a8a1b1426340c76d8cd9230a213c20383c4837f0c440df856f002d0c3619f9208850306b417b881682e321540b888c684ff03c41d18bd682e3029c5ad846911122f6c1cc8a15061a340c6a08b7304fe46140b8427f86ce05cc2038851109e3c740c0874f0ec62ebc1b88bcf088607f43478d7d0d963eac378417188d205c41a480a716b60e6450a8a1b14260c346818edb19b230c45b98ff108de1d3c3b18bcf0d1e1d143a382ad094a14cc42883f900fa0fc41ac8a970a26303400b86cb039a1314140827f08f501f615682a700fa005c28493030d5114ce537876907a63504301884b0bee38cc0538b5b0aca151c3d480170e52215c0e385e3164912960788a1f17ad11be6818d3b01e22f5c0538b5b109a180c1e287a90f5611bc29686050a522ebc50f8089127a453c0788bd70b2a2f3c5ce906d09b62c92237c0f117ae029c5ad8a6f077a0eda1e2c0f117ae0d9c537885f10c23ccc4db83c488d303c45eb83670fd2029c5ad8a6f17a61d4c505839912a2285450d8a131a06278476d8cd9230a3ebc76090b51ca6101c14e82f31e660f161e986fd21d90a7639787310d0e148c2a98a0f0a0105c63f48573112a2f644448bdb0732286c76d846f014e2d6c44a8bd911120e641868b730ce219ac14e8a151a061fa41a48469109e0fe41e28695094a05c404c8582894b14f447243c58ae603c45eb80a716b622545ec888917b60e641a4830d16e619c4335829d08d20d9c87687ab0f522854681884f080e0fe442686951fe246145098c3119b21fa403a8073094a026c2ae855f0e8a0f145544519833a06821e2c0f117ae4eec50f88190aca0fc402383c4894b01d42c1429d81e22f5c5ed839906ce15cc5e888bb0f462f3c876874f0ea62f4c34787450aba14cc28c90d9053a2eba237cbd312a23d120b8c079148a0a9c2ae851902e20fca234c6950fd21d3c2f2874487330d9c252434981e22f5c0538b5b074603c45eb888917b622545ec843b014e2d6c537846b08de22745ea8ce117a2129450a8a13061a340c6a08cd918622dcc8c28861216a218c69389510f561a5419f86a31c420e4c2ad8565005e04241198cc315a2045c2dc895d03ca186c471824308fa) (ReplayFast.packedGroup 6 0x20a4328824711b92bc62f4826895df2afc576c51515d718e42fc47498cea160c2ae83550e9109a639e80f904d12b9e20884130e792b962f1879695c720a457e80a50cc92b7e0eb832095b7143c2fc4ad98ec6484a30ec61d22412b5e28a874495ab2fac3a98bee95a721ec2e583a10add23264648bfe95a3184442c4acb8c2217e2562ca97062305642fd430386060c4407848218c5a17e21a6c34d10412b0e34b84e309352afe307861300f12aee31e8639002d2adea7087ce956705ac31e85fa955736a40ac4aa78c2235aa551c15f0bf9286644e865293b718b42fd48818ca622744fa88950c3121e61be8381044a0f2a29bc6010bf614dc43c485386b2005c4298c7d14311f2e0b5860086571c1c34687cb04920cac37d880d11021b1249ac3311eed11b611f92f0889f02f4979416194e21c0c541936320d60584227844d218a0f042368f4a82c31c0c541835920d6276c54183590d1a24d41f881610de52a7e11e8d60952f1a4c79e4a89852628fa0d9c2f303652a0e34884bb0d8929be3468707182d114638882251b0611443664a6582b23baa523c37d06f604040df4a1982b20fda50bc3e706a5283e27f85f894170564348881c837f28844f581be8cb317e432c80a69293417c50b89490bf527f634c9534856b2f1c5e28753179507ee15a81fa93eb18ec3a9862293bb3dd40b347dd8fba544a2cdcd4b0b35006634680188a571fbc29587f48c3f0744309867485b718342fc4273901e0b6a02fc05f04e50c8630f832086731c8c19c438f90220e3a0b6c4e302d9269e40889a68ffb134c3fe44ef8e0e13ba213c077084d00163a9800489d320a4274492f90323f52436d14310d917fe414892e898701cc26140a78bfe029a2fdc5fb014d274eab580a685eb0bd405345f18be2029a288c511014d185630a80a68c3b187405345f58bea029a0afc15f014d05960b280a682d705ac053450b8a16029a31ec63d014d18e631c80a68c6f18dc05346138c26029a308c611014d183e30780a68c1b183405345158a2a029a283c507014d145e28b80a68a1f143c053488b8d2e20a401084e31c6d0b6e40882da84e714b4139471b8e36222a19cc6a1067103360668618861b0e8c1864855888e2a8a0b6c69b02d9129e92f84a68cab364c42a45618ac2195222cc4590c31270e75f85e68e331c6430c49b796021862065c0cb0c311536414854c93230ec46e7495180522a0a038c02b00e11f661d987d8911f00b444748838056220a4a2c0771fbd1d0e3468742925f1a5c9cd4245812e09120fcc69303f1248640d8c48892b14d424a47af87661eba437c44d10dd23f634a8ef8855f1a546b4407d855e01f2090c77f024103d634980f48d6f20a435b48e59b7e3642470cddd10ed115e3468456918f3adc2f748b39386185a453cfc11b21227eaa18476913724742f347b58f6a1c1244bcd711b2122366ce8d909103124492045f98bf2029a2fec5fd014d180630080a682732ff409c86188abf1a542af486987522ca242ac07919fe537ca0d822a8027004c49748478026346241ec01311c120ae0098920845b004c1164807802622ca0d2c0130349071600981c48ec3004c899418f8026063a3a5c0131a411cfe0098d168e73004c993472980264ea2390c0131d011c7e00994e68e2f004c82146f780262b121e5c013079519ce009889e8ca7004c5c9463b80262fd21e4c0130791188e0098bfa8c33004c600461780262e9a2f7c013179117ae00985ee8bcf004c5dc45cb80262d922b7c013165d159e009882a8ac7004c38f454380262fb224bc0130e2d11de0098be288c3004c39043ed842e55e21f4c35907e10e7e85280a6806300c437b42db8cfa19fc4394299802630ec5c94295a2761762145c01318022fdc5f28bfd17762af492c42579e6a20c450a89e10e5e2d1c5ef91f516c1059e1ac8166837b06a416f412389ee27d2079c013172e423c6d78b928193004c7258bc880f7095c31d40139136004a035c617014d009688b81bd27e9006640d807a802746d400c8b85112e00942f3801300d6032464682da8193009406480f3014e048c2f38a890515032601280a70bce004c8db860d114e0a5468d935c804b029c59c8b910532179c440883d002619cc8db8e1d004a2e1c0078b530bd61bbc3218b1d0ca628645c7402580d6179c70e8847114e12f430690d9236e004c0648637266a188c89f8477004a027a16dc5cb014d0a6605380130bce172a079d1b51092220407992ee82830e7c19f8b11246e08a411a88cc8027029c8da801911362e144248881107a004c0a08897200d06fe0f68e4683672a4c14c418780721092045c619014d004e05382db112e01ac44688810026183445381411d8e4f5c4c8878f0c721a5c248808b1c29040e4988c9880270b6c035912f02060564009410380d6040c89781be82072a7c08185a7114e029a081c06b1f5a0d4400981030b6216a40c38868820712ec1f48c251296226c7a68103110220f405381b3282e005c3ea814a87d3040c39b8309a2aa029a009c06b0206004c1848fad06a20fa439c83f305c649bc62783ed096e12ec3fc879887db16c42d4819310d10fa6035912f0026040c18481bf814e06fc61e43558ade158c33a430986b21cfc666401d854e0fbc1f9881b06b254fc61e84970039040e009806b1fe2)) (q (ReplayFast.packedGroup 6 0x13e440380d7076d0e863a78619109a28ac4a182bb080a10d41b782b3819e2762138c9c9144a2594426884f06c61ac4107d095095a255a0ddca6d0bb9064669d8d03115903ae0b2897d033203ac28b80a682bb2c941d18a57107a37745b481251d6a227c3a7825516ce05740c885e91b0a226c30387de83230e74423883d024a0e8c6ee8b6916ce07540ae81911b6e217c4308c1d0c5a10ec5a886750a7a1e649b1941083231d3c301926f086a365421d941082bb22cc4178eb5107a0e8c6ee8b690f562d9c52b8125113e1d3c12a8a151436284c69d8d031db63364426884f030604a43fb874f074637745b48eb516ce049450a8d03109e21343018d3b0f52211c44f946f02920aec1658079212a1504159889a829314a42b981830c06284c66c81d516d2295c243881f136a11047dd86090c5a064433a4129858e209c1908e35095a24e433f820f0d6104960ae887b025247243bf95c302ba0e8c6ee8b69024a04a43ba8eb50f521dec5b3887b23921df452b83c50e9e226c0a4882f142a284c2f18d0319b22d644268f530c0627b45a8865d15f506465b38a5716d220bc6dc8a151426178c6818cd916b218c44f641498746377443d8b690b06052421d8db90c5a187a0a4c3a316ce20f4423887b039e0e742c1882f142a340c42783f90c3e11ec31e8329002d04a60ae83a31bba049458290ba824b04a444d815d10f6039c41e815d074606440098129113621ec1e28847073a3ad444a85e903aa37745b48b67280a00145af87070d1a1cf419782e310ea049423d82470976352c0dd80ef02910646094889b02ba21ec58991c8825305741d18a57107a37745b4874f04aa04a43ba91c90ef63ad40b987df16cd04a60c8815d074637745b4839d108e21ec21d844116a204a475a8447070e1d3c138882f16b23a3472e8a1514361b4c6748d031db622544b081af0fde2ad4163840882531e440e78413025109c60ae83a31bba004c5b4887b0e9e211c75a882f1436284c0ea85e31db633642be87ed10be15cc316889528ce19d20c8c15d074637740098b69108e22742348eb482bb211c44e8b250c3237743118d870b960e842b783c50e9e20f4423839d03aa057400b832904e228dc21b847b087642d40c891c90c7510de1ce88470e9e172c5928ddd0c320e842b781d5078a057400b883d065209c451b86231b0e0b8c3288705086e11040c846519bba2c946c3874f0c320fe44278a2f144a28ac937839d108e172c1d0856f03aa0f140ae8017107a0ca41388a3705ce188c19f841326c6472429e8539002642d47298387089218b433a85e90bc6069444d85ef1a3a242c84186890bfa201c0a880db11b109c668180bd109e1c141fc844d08f5064643188610c5a1e6c3d185430e0e2bcc12486fb2366184c2fc415d8b960e842b7884703aa2c9430c8ddd0c46361c19f83c50e9e20f412a819b165e05741fc884f145628944a78cd903221df48e4936303121c1422085c910c6466c8278d270c5a156c0e08cc3021248f41cd41919bba2c946c3874f0c3205741fc884f144a3364171926f0c46004c3ca8e530a7220820aec847107a0f142e583a10ade37746c38623164a186459781d5073a50440ae91c90026519c0c88a371a062acc3944191a0ae2acc382415d908e0e742e583a10ade075441e83c51bba361c3118b250c322cbc23d80970e9e50141388a3702ba178c57e9385032105760ae8c1d0e0a184c559427184e2172a0aec7a30a86057451b82719a0602f442687050c062aca0aec7070f361a3c5a0844110ba1c140ae8acd07e2059c40c8f950ca2529c13886c89683218c316861302be17ea597c19b067e1d3c21d83070e0a02f41ff92232756172451b8a2b216a349c8cd89430c7613d42b291c9120624ac0b98a3d20e20dba592c895108d2c0e8d985f88ae314f42c143c59bba361c582883d108e0e742b8887b1d6a075458185e916264724009873d105e0cbc1718a1308f633641e24b1380e6570a581c8470ae20e8c44a8b670e9e2c0c009882f142a340c426860315d91f7e4178a151436284c6818edb19b2213c0e587df0fdd2c0e44d85710746211c41e889516ce21ec0ea8d87160a3ad452b82550e461e7ca02857d00f214744178ded142a286c50986071a063b6c66c8faf29d61f7e71982c7104d15f66c3879f107a211c1ce832f05c63e1c23d45719b0e2c1441e8847073a188c2e5833f074215bc0ea8b031a0e472430c801308e62c4c3ef85430c722c9403c94670afa14e433a8571034a318a592c6810e9e01dc1978b011b2a3da458ac603141d2c4e6c38b05239211cc0098d070c32211c2e583a10ade075419f8623013602643a7883d073a1c1c58a8077065e21d41718b010466091c23d88611b2a118c51c8a370c06253c681839b1f5e101c26d8603107a1c1c2e583a10ade36446c3889b0c72181458985ef15ca0c4258ad1c91a0e2c1403c94670a722baa589c585067e045c1c38861147228dc8418d030b9a16f4587d185076d2c2e2c2833f1ca63e9451c8a370c0e26a48418d030b9a41f48c2811711792c0e4238b0500ea01cc44a8b0a9047364441186130c7214545814b0b8f2a18e43098b078a2a17e2582c89d108d2c0e2fe81650e092c0621d844108f64d8c3824aff80f22bee0b285fa95ef00c45228abf0bf12bce38385e30d6e) (q (ReplayFast.packedGroup 6 0x193e719885f0dfa218230fc84f1ec6289466c8e3310c20c8422481d68b8b18643b18405230a0834512864f19b2063c42f85e91ced0af66c380d90c32185c31185cb067e3644569883d04aa17142ba8577057a227c3b1884d1b2a28ac516844708923c7c4a18edb011213e43f7893d063a018415d8405058a22941b7849d031e033c2f4893e857b03646c386230aea03642e5861918421c14569884703aa035c41e8255073a15f400988811d823e946ca8a2d0c5a111c2248edb13ca022449e94eb062a0c7458082bd0c1e283c39845c581b2172c30c8d8715a6211c31180d7107a0e742e242898432091c14443578432091c1ab461d8bc62bf4572882911b917166108705116a22043b1857d08ed16ce1978411054e34aa2bec68f03aa0d54183856b082250422b5c1d5157e0e14287936301d601e21c2d589002e18f42fc43558a2a130c5774083927226ec18e8083010e18ca0e4d1770db5047e91282750fa60c1c00b81c9023e0a160b581c084eb489434a86b30e8a145428b850f060e005c9b1816683431eac51141498d2a1f4c56b40d9874605245a8838503420fe441e8ddd15a6211c1ce81d5113a036444d85e90ae211ec194827515c6231a13ac39d108e20f456981a107f2227406c889b03aa0e8c6ee838502922d442b89411265e11ec1948ab3002e16d42f4809906aa4a6414282750df646cc2b585f88ae32da421d8307105e36e4509862d19b2183443085f90a2a42ea06ccad3108e07541d1814916a220f46ee8b2516ce0e140d083f901ae095475a882f142a340c2b888c70bc60ccc3b19317113e489406c8707060e005c3cb89dc8667213431b8603222e17e433a84e5066515c65b4882f142a340c0e58ce916a20fe452b8ab50076207c3ef82bb0f3642ec55f869501d61436267874487c319ac2fd4149960a3ad41f0889b03420e8c5928b670806100441e8ddd16d2295c5698255108e1434302884b105e1f7c50d87ab0f523b6c41381490fed14365828eb507c2226c0d083a3164a2d9c2018401107a37745b48441070a295c569882f1b7228545098d850c5a340c66c889f0396218471983d30f3610dc57988c687c32c141a383a31bba2da4220838501ae36dc4308fbb0f3642ec31686951b6a256c30685fb07c21d1a1c2c3a31bba211c5828385112a4bba1c2c3a31bba2da458290bd16be2b4c2d98385116620bc50d8a1318de33646c488611b662bc44634385874614345b385b3070a01e40b98ddd16d22c1475a90bd16be068452b889b105e285450d8a131a063b6c66c81cb209e1e14702881e8a1b15f400985b3070a01e40d083f90c390e161d18ddd16d22c1485e8b5f070a15c400943858d1e0e8c6ee8b69160a3ad485e8b5f03420fe452b882f1436284c6378cd91efe413c8e6886116a210ec1c284491eea1b5c36d89170ab61a0c26485d7016212e4286849a8b6720f41d18ddd16d22c1485e81a107f2035c423832f04460b942be8013054e406a2bec3a31bba2da458290bd16be15c64178a1b142631bc66c945b070a2182274c74506b6133e28780788343211c44e81a1113e0e8c4238eb5112a2b645b341af95fa19920d0c1a1107a0e8c6ee8b69035e1c4438390bc835f06bc0d083a3107a37745b480d715a62a0c54b80ef160a42f4537937e88d32a0c56241a1835e2b4c2f4884703aa20bc5098cd914363b6c41e83a31bba2da41ce8c1d16a222545b3885f10c211a4316843b0cea22742b98eb50fea425c18a889f08f606849b144699bba2da4997832f0c064cbc6f28a9116a210ec208847a835f0e8c0d78b2516cd06be44d8ae90c0e18143018ad3108e0e8c0ea8ddd16d221245828eb514ae20bc50a8a131a06336442781af1c661dac1e98437118e178c31b86750bf2143c8de443799b228a47a98564886b1aac358867f0596220a06bc84715a6227406b43c59052047402185d48323133c2e241259a7604920aeca39146e3c7c092cd0311421ac206cc63f09ca445a06bc847112a036440780d71bba361c092815d0c46172c44f874f107a211c1ce86190f1e1ce40c88a3703aa178c1e280a50ae210d424e860d014a178c0ea88570cea16cc00b862d0652092443184e908760c4c0774435901e1aac6f88c5f0c0628b442b9563109e005c38283f906520c1c23d43c581ae178c42381d5101e04940ae8623113e063c6f886370c0619d42fc855d0ae1036606b8ddd1b0e04940ae85cb113e20f4423839d01b10b8e21a801681b3188c0ea85e311de1c8c44a86190e720f142f380a505c603643cc4435a6d20aba171c74f057601dc19782e308f62c041838705017a0ffcab193ab0b9228dc2f98a2b1c66349c0d38c3915260a6a1e2c6170c46186439c8f231052180c31b85d10cea13942b843a18232045c40342718aea1ea4750883a81af211c0ae8ddd1b0e20f412a8125113e172c2f788950c2e0cfc3118d910e9e186445d827119b230c46c48f53107638cc27c855b0aca24dc66180d706c60814106884f04860c845158f630742242c2c5858d100d0e86407861b022e0e6c42e85c081af188c41d84f9126e159430c86171b221d3c06b864f0d6210142038d3b06420f4c4fc85770fed035e27c89b10c32185c3a7849d031e1d2c25684a301ae018430483a081af13e46c883b7080e213c5158f1f12861ab41b7867f1b22) (ReplayFast.packedGroup 6 0x3494023c047154d06fe0a1800b06a2106c553878d1a0e05941ee81bf268e0d4c1bd80f70795050e1e6800b0ca6050c329884703662e2c4178a151a7622bc774882f1426336450d8edb142a278469d8ea30d5a083410283df012e2e8c7058bb4812f394c85a879f1dee06b404b43df954a2eda0d9c1e70f89050e3088b8b1dd2002c4178a1319b22e2c20d88590e9e285469d83510d561ab40f381fd06f629840a181b3027f0f7c20d885900160f9c09f86750a7a160c2ae8aca87cf4a3c1f383108287050c2f5451b92520eda217c0d3021604b2216c3430cb510ae102847e883b22fc0ce436982fe0da21fac829222e175427189fd22750de62fc862d1f9d0dce28780a704ff0fd40b587c284f31c2c0fdc2470df5011e0b28d06802316c48b880a6801737744488653008e17a400882e30c4207ec13f912107f2002c54a827916d2438c87842798c42011c2f481fb04fe002c008862122423d1c3bd868f1e3617a417182790c4e03bc1528747066f1e6c830427f972e00441718831142633640fd80470bd2188413f8fcf0c5a0b468b985f884ff17a4310827f185e3a4c612935f0a1e1a6c94680ee83f7011c2f4862105a207ec005c5a9001612f435e936085a300441718831142633645cb80470bd218842d491710bf206ce316908c808f22440238652832715dc876404780220b8c310883314263364023819322421a3c3bd81b3172e3f3c742862d0f3617ec3a3818905aa10ba0c9c01105c620cc5098cd90c42064c0d98b971f9e18b42fd85f922520b420c9c04700220b8c4198a1319b218847498193172e3f3c31685fb083a17e20c9c30902ca45c49d285fa808f004417188331426011c0d9898f013733641b9406b8326062439485b0808f01ac008805307920b8c31088590d8e341c3c683792252059402385b1131e197425d86bd0d8617e428d809b066e0a4441b8a1319b22e5c5c890b52b310de62fd8729274901ae008947f1426336403581b3131e0dce5cb8fc7172106ce31086c726bd01ae00883730c4221640d9898f00d50dce31090e10c6e44a42fd41b38d8e1e4c15d874f079a51fc5098c3119b228544f082e316a62e2c5cb8b8717062e445c790890cf638fc1028a1f04e201ac04bc1b3191d01ae5c7947f142630c466c8845216a2e42008c06b0022025c07d882085f726045ff40979bba025c03580110836263c31486530a1e17e4316947c846320a450041fb885a16b204bc89100d6106c4c780110c5210ac32982fb012e3cd40fd85db0b5212745cb8c9f14723c7c33241fb906e284c66c8c9f0e2d025e035809721c220a41b98230812f01ac00886290836263c32982fb106e284c6188821085a19641bc83731592197428585fb0122301ca448233012e07ea410c6290d351ca6053905f0bf510b632c89490b5101ae035842d22423a4c07e87290b5910b66ee842c8fcb1444575442d8ca60bec2168b8b172e2e3c4188a151426278466c8891172242343c5c6ff0c5a283a215c01108361e2c25e842b137e16c23d2c97300f11ca62d8865d22e217e236bcfad11720e0217dc2fb0531064631781908dab19e43d28cca8d9306b457046c78d3644a405385fb0a6a4e9234dc5ad0b62197429a85f88ccb2e2c75186aa8c4f01e431385ad03262162328cf892a0d0fce0538c8107e510760358e932242107230fc68f0d3a26b22facd9326da02422e4c81b0d3a1a6c63245999f9a19641c14455844a166422a45c586f6206c36594e10cb106e605385f903723c12185cf890fca0c2c51f4469881e05249128307002e05ac69243f582ca0e1c7e18158870f145c34d874486df1a6477142e3960a0b8a1b1c50f2bb10ba640d869b02b20fd2171cb25002509060a4850f2656029c2fc81b905c5083e153953f060e17d494041a58a2a0c1a009cddd002503667bf80d90d06175a06ccf7f0dae1b54120889881af3dfc44c86da8027036431185cb01ae2b4c41e88471b0e004c3cd84730f46150c0d2889f0c321a5431187630e8e0a4c13a820e857b178c0d7420f8e0a11042e441a58d2a1c1c3a281a529c20574537932e834b1a54362415d8bd216b453786c6824b1a34234916f0bf1004e15e860315a6211c0ea8d8701b2186430b86230b960cfc6c880d7107a0e74092815d080a46143b58f63145628947b082c5128626a466c85730c9e0dbc42f8861183a18b41c387050cea17a40d285e31136242c2f780db099615f42ee86890025057656988471b0e036430c85cb01ae20f41ce815d146e28ec05e8edb0e0a0ba410787ec85d3036430c85cb1b0e057451b80bd0e0a28ec76d89e114722b4c42380d7107a0e742ba857706c603646c88067132618642e5833f01ae2b4c41e8255108e0e742be85f70026220484194eb0a02209c174873086c70954203820f0c3d05763018ad3108e075406c86190b96364406b883d073a38cc42f8861183a18b421d87050b8a05742b9864f0cea0f4c2f486071135057621d85c51b2204ac12a836302b917160ea851d0c0a4d8c2f394110e110d8e2038f61041f15f4440415d904e1a941e987f5118626ba092c2bd15a6211c0ea8d8701b2186430b86230b96364441e8255113e1d8c0ae8f610fda0d8c20289fb13f23c7c107812482bb18643b186030c2e36442b985750aee171430f840707a6193c0ae874b1155)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285405e8b1b163a09d466694330a97145c56141cf8d2a20a407082e30b0620cc50a8ce91a0635044b28f1d2456207419e8e750d4e303c2c4864d0ea20edc302859e80b7002c3df882916622af45d480e110ce20cc5a68a150e1623f41b78ce912e21adc57e859f271a274c41e402d80161374171802d14e62f945ef8be7164e30444199215139628545098405080e340c6a089e119b230c449280371366287c1868467076e00d4498885f0f8e0a72016c4dd05c6073c60885831066272c50a84071a7633a4016805a839f002c5438bf7166203845d481cf1065137600582e304b620a43f48b6716ba2da45ab8833142a286c5098d3b19d2261c61888a50d2a1efc5aa864909ba1c2c35b87e10466333495d8b5089bb2d542578b1914ae16d43678b350e9641b490b84c90a9626544cb923f12f208cc26e8cfd0b0e0824aca83d2914b2d540058b5d16ce304476e8e0a84b7286412d88a1913a2e1212dc00b1cbe0b8c4508a7317ca096c5f348a191c2397c17188a10b0620cc50a8a131a0635046188d891e3a259445280e1113a0cfc4d98b870d4e38f2452cb230d6a0f941398d589143002ca87800b166203840058d6f1751096e5938bc10b0a044c12d45078cf620d450a8d3b1a82197c283900a913f383c35688db10b11d6e79a8954845f11dc2f3818f2ac9073e50a8d3b19d235043ad8e3b1e0208bc0e3414f876a073c07b814e83df191ca1e81ef0d71226e25d82f491333c1430048978956167a44ac3af1981224e25d916a912308d445e487b8d1e083c28a84c290eb2bf43e74869903a11844974621905211843104859a16a1e7c21d8a89191d21265648c42907b180c2fd471597ba1e8c38a4821a09e21a228cd04f257640a41a384410a311dce3b98bb68faf1f5c41947eb8a2e18023e7cb070bf605ac00b405b97be2e8c02d8a788f772dd45b78e0b16d91e4e2ad8b0914a11e3628b816d09351e2e83286008ef717e42fd809f2a611dce65f86bc8ecf0bdc18746d58daa1672154c00705524aea3a5cb19166a48345aa4737895e35bc36ac8a501b61e72363c1ad0aae0e2a35ecbb51e6e42d234fc33f2432384234dc79d076d19963c58e528cb72d5c2c28b58828720cc5098cd9233630c43518441203a3074814802f0342045c2dc81428c5340746d1862d1605127e41480a50bb6127a313cbe117e619ec3b3400b912a3774005462588f2224a310c695125e2072308c3510796291a1bfc7bf06fd16de66c8c310835039667e80e4883b20ccaf08a1a86ff20a468543619b2603b41bf402d9a7600b471d8ce90cf6197c326895d068a223c2ce836128190e2e3b9838a805b1d6c20e402b805a00a4015929b14ad160e44b8a568a7b34545354539854e1bc2286c4ab09420d341db45078eb638ec83c864d076d107671d83b6883748243f343e3976a19ec5d843df970a2e3c5c58b871d0e2d4a005c89100150f765d98b5f23f22ca21eacbb716c647e45964399a3aa2a6a170c6370ba10b4e5bd8a7f1a020d1c351877312b90aa60f2824283f314bc2988e5683db16dc20e413f89522332005c00b0ca502a64148398812f34ec674895d1bb2328a049c5770a621fda00dc6790fd5002e5cb801b1706024c005898f00362e0c0fc809280171a3c3bd800b105e284c66c886110c61e6c31687450e8e538456082d303da18941f140939716025c4c78b8b012e2e444178a1319b2286c63784470892024c42f862d015218b440b82e10daa2e32054ced505c22e32049c44900162e1452f879b211e217434a82a901260f745c340938b0a024a04bcb91105e284c6188cd9142a256405488610f5604fc5b5834710c62e1c308802f012e069c50f86a30a2e0f545a987c105320fe420d413f905e284c66c886101522e1c3cd83df211d02a60058b85095e2e444178a131b12336450a89591a76297c391858515f235bcaca886110c62b1c84787ab034218b427c892b05c202a409f8b6a884f18f400b43e38d1e1dec1c383e3083f0bd42fd42e18c221a5420f82a905c1107e3ea87d3002e05ac2fe850f0e6e4d8220dcd931d150f7e34a83de87cf12bc75384fd2b2a15dc30540a381460f96318811901090f8e612850c87bf0aa41eec63705c31844565850f0a2e4d7c03c831102ca25f20fcc68f0ef60d543088ad1070a143c9af412382461eea00dc01b171d06fe1a386a3005d050e30d8c2a827f42547058a3d1022450430d401b80362e5a023c3eb10e5006e329801b0d3e2e4200dc00b0286011c00d8d810016179c311863b1102050c3a584771f7a27244ef86ff09fe025e31b8aca80372e3c0a1800b0036011e31b861107be21642fc85fb26be107c1f183e529c205ac283850b08b6005c188869303f2158c3e7401b972e002c1e68b91008e006c3cf81430c6e18442fc84ff012e2e7c4239295146620c204bc82f142a34ec649401b80362ec45ab867b108e20c471f8a151436284c106820513c23b6c66c8096808f0d4420d8143001618dc3088aa70bf217ec29c80470f26109c170810106f6178c09f41438ca62e5c5c78b87001620bc5098cd91722239430881431ca618b41ef885907f206fc5c28c31142a20ec2c28e53216a06b46a082e316a60cfc18685cd07d60f741b543df95f6341a1eec56501b617720dfc653172e050c0df882f1426336420d8c9f0876) (ReplayFast.packedGroup 6 0x20e0058013172900ae5a980139bba002c01680b30056004c5398be5173e2f845f38bdd105e39bc7478a49142a286c5098a1d1a06261c6378cd91a6a46140e58861084a019c24383d3035a23144e08909149a020c36986fd28d6036427d84d1009a0e8c217408390c206b404382f70db6134c3194013801600ac059802d0026017c0058831142a34ec6ba8a1319b2286c6378841180a2fbc9e2886113ce217c33c86c68057002c0168013001600b40158be717ca02cc5cf8a4917c220bc5098cd9142a340c8c28a7303960f4c4838a4d017a2dd450e8d351862286c76d80970b6a38cc50f946b034215d442f87f521da18dc041874f1822467408f8b26812f002c5f2802d14922f844178a151a0646145398a1319b22f042c28e3309b900ae005802d002600b40598831142a34ec6a0802b012e017c005882905162ff46028695067e050c31b881d16fe0d6428b87cb144d025e005802d1062285469d8d410056286c4c38ce900be2ea455e8bfd2a1e565404b844300ca1cda05ac83314363b6c50a8ce9142616145148399202a1372059c00b005a2d9c52b8b5d16d22d8c3b18b55105e12bc6c28a15142618143038d3b19d2340c4ac8d891d9e382c53c9095109e19fc33e82cb086a0f4c1db881f04aa1d64494831904ca02d4059829b16b241f472e86d307ad08564188a1319b238cc50a8d03109e286c76d83e51452137427c82c7132a39fa02fc833142a33a46a08d0312ca017c69d802b0429017e408805e8237002c5ca405f901e19fc33e805712a21a9c1b6405b9d76372a016c05f08ee00b42f385cb0c2e063c19f8ddd05c6002c2a186790c3236443f48d81052e16242c3811b00b608142eb84a3041a1c6c30284248947101c30389468237002c3f48d910c32360414b85850b0e16242c98e5901c2038c3b7876d07a62544476865f047e253458883930352046a14bc679012e0a5c2898a0520b247044c189d70c0a27243b780db13d2328c10284a28e371624326888f076e167c4d084b08c3b181466e457b880e181c0718d5c8a4f10141068dfa8a27101c30380e319d512ce6de88a323fe0bdc35743459a7633a4681865f12ba259478e8345111e3a0c2ce427f82e6101c4a586371c1a09fc41e44a380ce0edc4cc85bd0af6128c26684f2871b20bc50d8c6f1426336457a8a59142a340c4b2898709a61a7c2c5858d1aae204c12d866309f2149c1c6847f11820ebc026425b8c6236e40d48f5480bf017c5ab802d119624745d88bb318ae002c5dd8a67105e285450d8a131a0631bc66c8c3112ca296434f881308fe096a215c58b0b1a10aa23fc40721e63832215c067076e25dc2de84b30855017e02f8430872305944a5827e86871814255839080c70ebc4178a151a8233a45248f131bf2567461584a106860d1421685bd084a101438d89ca80bf1fa40168e5f08fe018c4178679142a34ec6ba805f05c6197a031ca77174212bc4178063142a203c33f867d1a7633a46818d6f0c9225944a8447f80161fa45438ba9157a2fbc33c8063905e392450a8a1b041608141068d3b19d2025c4c388131162193403188c1132a1fc4542818323f20132232c67914b2096e50f8662842b20d450a865f00bf20bc50a8d0312ca34ec52484b1076e19346158345111e085423f405ba09a328a016ca191bba228412d82e300b600b402f85e30a6220d450a8513017a119412d82e3005a017c02d8531106a28542898a13186235046748d3b0c3a079c5d58b4f0416418c65190a71096430a30ec5e3105218dc28383f502122274a274513801635046748d3b17ca2ea455e865f0a2514c641487bf0e1623f41b7861c8a27002c5a68d1f23d2418c65190a723ce430c29882cf12a1017e12d82e300be144c5f38bc10d6a35641f28833142a284c6748d031a8233646188a2922b61b84186946a8a27017c12d82e30b0620cc50a8a1319d2340c6188d8912ca3c742898bcd18ea015c19f8d590bc317b41394513906628546818f1d12ca284c44e83de89bb20cc5098d8919b22b1c1af43df970e36246188cd90b0a1ad45148ac707a60c342b2405f8016096c171802d02562f2c5f2950f067e2ea455e883319e6285450d8d3b19d2350445f895d130e167433e80e301b6017c4a8820d21860b3c358425b96d22d74016882f142a284c618825b1052178c31b850707ea04241718cec84b7002c6c48c3119b2295c0958b6716d2340c6748d3b16b2196c8ad8ac700ae0f7c12a82e316aa12bc12d876f086a213a1efcb3505c6002c5b38ce900ae2da466c8d8916b22b1c681915b1862295c0958d3b16aa12bc12d876f04121ac212dcce9084a09cc4748a8d0bc1016e02d82e3005a0f7c2f184dd1822096c90a846588ca2dd212dc02d00b60b8c1ef84dd0bc620a4289825a89bb002c26e8bf68a271c2c08e80438086141e31b85d489bb002c5f28a870bc6141c5bf84658c6e0fd21efc89d07bd096e6088835142a34ec0fb84651e49016e4178a151a762292016cddd1432002c17184dd005a299c5d88b2117760cfc5cc8833142a34ec6818d41017a259446a8b6f170a06c459e8c370b2a1c7467e91e7112100b600584dd05c6096c01686950f7e016c5f28b271cca47e45c583ff16ea144c1ad8ff1157e18dc0e7c5f90a2e0c4202dc25b005a1efc34a84dd05c620a402d81cf1066)) (q (ReplayFast.packedGroup 6 0x7a6105809d1176340c4b28d3b1aea163c0f480fe816725945f58b451826082c2ca80b283af00a44188a151a7635d45098c3119b2286c6378013113a2e340eb8d0312ca02f45b5827f08c9075e04e87e91a0625942c78b39041607a45c380ff8cf20e34215869e81b3204c1a78ac70d5e13dc2b289930bba140c24740cb805a00a4009858f0196304479a883123ea28545298471168d032e608802916d22d7c5b08b35261220c49e28d3f04ae2854509823b046e34ec68189e119b24b4451a884f190e21841e7898c805b002c0148bef0cf22d345b388310196285450d8a131a7635046378cd901b200b44208d12805b002c5b38b4d17de347c664852f0e461fa40168a87052d00b60058a87005a414c41240d980162fbc33c8c0514b22bd454394a3085234fc4309175035a067440b407b867e0da46b640299bba00a2016c3fd1be500a600586cf0026025c014802d180a2f9c3b18c131062285450d8a131a76340c05e8edb18624614427840701b214a429685950572425c3fb86b110220bbc03d831d126e0e4c58889670352112a06cc00b180a20c450a8d03230a284c6188a1b1db6350469d858f151611c460986030ec61b3c1db80d9067e03fc16e87ee81ff119c4f98479104e3e443de40d99516082c83191f5093a20443ce83ad0e3a0362016c26514e60814009860d01fe09540168029012e163c4188a151436284c68180bd1db63364618918516ea2acc040874f1d22213c20388ab1cca075c876426581fe09540168029012e004c2c78763182620c450a8a1b142634ec6818edb19b230c413d9185109e101c45590970fee1eac3d48321077a24da102c0ff005a00a43f480970026163c1028a730786002c3f4948110623a448768a150a52340c8c289572855081600587e9290209546098831142a286c5098d3b1a063b6c66c8c3104f64614a15802b12ae2044294909703af1fdc3d587a906421a8c0eb40ff801600b400980290fd2025c2c7860d040a1a5407f85170fca17e4053863d0ada005c3a2874d28de0ab495340ff80161a544188a151a0646143f4800f01fe29cc5ba8ab306b215b4040874f1d22213c5c589570a3a0b4207fc00b0d2a20c450a8d03230a34ec3f4800f0ec6304c92f80ff109e255c28e85290b2a43b459b879b04ca0d64168caa90f3214541838c6c840b002c4188a151a06461469d87e90026163ca40942b124a09ec2038957115614b48768f25078500b601488311426336404b8013005a0acc168883b04090b46005860d179610cc31b82d0840b002c5ca800b04aa18345f28831142a34ec4f08a1319b20c146188a1b130e2a1c367833f1c661a8c0a180890aca13e45bf891b118209943a787331622044c08b804d0c3638fc1028e2d0bb90c160058be50fd22fdca3180150dfe394c85a82f30aa614840d689d48567002c5d4402d8016004c306802917ca20c450a8d3b14261fa454380970b1e2d3468f94d51da62acc5fb80810e9e032c8318e170566203c40884330bd20eb468e8b31175205fc06984ad005a1a6a159c00b169a2f9400980cb20c6204424e8cd1075908366188cd908820c144314029805223845ff402985662e2c1598029172105a655980818292362a014c029056602041f9411f942a02f45b540818e16004c04b860d01022acc3e481690d2a0dc408f894b0612145401891b3002e22142e341698026163c4198583041a2852040c70b0026025c9ff84270f7e263c54a80810c5a18f431c85f302d2005a040c60d0bf245c4040411f8bb6047a213cc11139500a61598b8b05662e44159802887e7002c1598b94878f18dc2ed860d05a104d609a83c68053025c009858f023600a407fc8311d22285469d8d0324be25944278b390b2a255a014c0130c1a163c3a78c110ede1db41b893ff152a383407f847f005217da1b8c7bf02920e1c91286b3084e0c42159c3450566025a16bc4412576349c3e887fa856722741b880130c1a163c4188a1514263364618833f2412287c0058d0312ca29fc05e8b7b0566213442789570a3a0fe469d86cf08e200ac5f987e70cee099421d946f0f322acc7ba83f305ae15b40ac841b8a2e1d321b8c00b113a2ff21a2c89d17c10ace3a7826518210a5e19f84d8816702cc2fb426584ea48942b6863d0f9d08362388b8e823f1c2c3cb88290f7e25c447e836f271a2bf497b85d481b30acc59940b38302060c1b8409796ba004c2c7809700162d9c6098831142a340c3b1884f14ae2da45098cd91c6630c450d8edb12b234ec041c1830ec600ac408867b0cfe1a8c04188ff125625844b7860900ca0a6c2048441007e40a204bcb53113a2d8a043c4410d46106a016c8311436248c76d8a151a760b2c18d86b10fee09bc2788f588057060c35682b9059617da009c2e31bba004c23b85e7005a188c015894d13f228dc0058d810c321d8c2e58d91067e1a8c719857b0106021c5158f1f133e025c1e984a70b12015a04bc405041a434a043c96503960f4a041c5650342351484b402b8016004c23b8619005a188c2f385cb1b22340c0e58763109a3c7469d8a111a8233a41a289a70da9004e0098bb116ae00b45db83a300162eec5ab8b850ec6299c6098831142a34ec68180bd12ca213c5b7840703622cf42ca85f68027004c0158b8a80bf002c48c402b802600ac041884700bd) (ReplayFast.packedGroup 6 0x3c40b2830900d600c440c89ea860717ec2fc816518ed0bfe124945c85b31c0c346857f0c720cac2fd8a7102ca0b6403c40e78e061a3407382ff0c7a05ac55986010603184c55b42ff81ce1c0c3e4859b002e04943098abf0f220996193866b101904963e4868d0e06005c092889d09d20cac0788165061200c48d988190df622140f983f681e31c0c346879101e20c0c180832705fe206413283ee8b371c0c346857f0c720cac16c8abe86571a342fd85f902ca2ada092c7c909d21c0c092801704920cac1e087912366184c18441258e0615fc31c8125126a2afa092c703024a17ec0b2879089d31c0c34688290c6e365c369888b0b3605ac55985370c261efc3ba84e88b371c0c346859b10a51b4e38185050d1a365c31b882924d2005c0b58ab30c02184c55f94e10f22510a282c8290c1a176c28285a88283050441b428f96a22a542209209051d039e538860d0bd2039c2d6906b09b603e465e40439052178c0214141942630c4ae540d3832234dc06981408b9f20cc5098cd91862287c186802e8087010c2e74135826a2862356c33f153d1a9634093c707bf340c4f0884d162a1cb209ac8771cbe22745c6889d02360f7c44e8135170a20cc5098cd92baa28546818f1d1862286c6378a5f171e510419f830d006e33ec83386a50d5a0eda1efc0130da6227438c813502362e144198a151a063c74674853d14261dd41aa868f1e16005c31e83910bf62afc15d83de8e331dd41c8868f0c6e17ec30086030c262afc28b84e9054e0d643cd86f107ee0fe421d8a9102351c4e01a83b68e1f2cf420e8bb48dbf183c36ac87b157d1b4e08f8a188d6702f451b894d0682110422786a308f200ba0c6c3fd10c104d644e8653113a2e5c44e8013023e04d44188a1319b2063430685672baa4ae431684db0bf6224c188418d826a1834559868f0eea1f0c2b38387199904d630685db239618dc36386b30bf20634134809f0ffe04d42e946c78c1a176c31b877a823f22744188b53023e046a0c6c791031a200a359c60d0bb618dc26d877a8d631f345209068808f173402346af9066284c6c48cd9158e28546818f1d1a8247346ac86e106bd1ab6326823f1a5d1a7e25c849a8ccb10144e545c78ffa2eaa293c08b00f111c652d8b7716e22cdc3fe8b6c80273774003c02d0ca600b46c085cb08ee0da46c880130b1e1a7c2f78007110218ec293847113f228dc44e862308e6394c41d87ef0c1a18c48cb84f9126e0c8476989c905af277c3324007805a004c44e8431000e0abe34a860d15662bb42b68017060e171c1574007805a0da423b85cb1b022274311876311761c141a09563017a001c515894d146e3c7c8cd86a305ad1a7e1e380128d373d4c27c42af855a0abc28b8ccc8ce71ea456f465f84921f5422682ad23ed00d601a8dad09f1002e0058ad4856b002c15a4139801604e2141c00b05050a2e005828a8c67002c415433980160ce200ac00b0029186e00591e28c33002c420406f801601ba083c00b020d11660058458819b002c06642b180160ac22ddc00b13891656005880a8b27002c55e45538016543a24cc00b093114be005917a8a43002c4e14503801654a2256c00b0e31129e00589b68947002c36f448f80165012232c00b267d112e005870e8887002c6f044398016312a219c00b294510c600587388857002ca6644298016518a213c00b29010ff6005952e87e7002ca6b43bd80162aa21d6c00b0f290e360058a8686e7002c339437180162fda1b4c00b0c310c760058b6685df002c59842dd80162eea168c00b17f90ade0058bee852f002c602427f80162f2a132c00b0871095e0058798846f002c5f2420b80161e3a102c00b169906960058b7e805b37740168b5d005206940098b8b00162f745f08be71cde2f944188a1319b2217c316800517be338421d8a15017a2dd40f6c60d05b61f3c28b850f055a08120d2c02d086105560d280a6829718543bb837281ff0e441f889eb060e2bf428a8600816716ec7a1402d9bba002c01480130b1e00b4059815525de20c450a8d3b1aea07b41058bff01fe052a105c6791062285468189651a761d8c6098713109d03fe00581ed0b1e20c450a8d3b1aea11c405e828311762fcc30680ff0c6e21d42fc82ad089a145c287820586b2433207fc00b1062285469d8d750cf2126407f847f10261a7a07fc8bb1062285404e8d0312ca03fa0f6c00b0b1e20c450a8d3b1aea11c405e82831a0625945098cd914363b6c12a8beb17e22fa43b18c130296213c0c185f7005622ac28e8677212e1fdc3cd8321155224dc28b85150f3a0c1c7f880b082ab02cc0148013113a20c450a8d3b1aea05545cb41e9924e17da0aac8311426336450a858f0c1a2d4c05e847116d62e3c55983910bf6029c31686390a2e218c00b835902a9075e3b7884f05961ab2059c00b00522d9c0168013078e002c5f786791062284c66c8c05143631bc57a8a15150e2f2c0598bfd1082356c6708d3f035a07b2059c00b17962fbc33c88311426336450d8c6f14b22bd44c382550fd20adc5d489e704b60d2404bcd89186220247f5402d812e00b401480b3172e20c450a8d3b17e22d3c1058d23019722745ff40b38016004c2c78029005a032c04b8831142a34ec6818d411aea075c05988bb1692082c664849d03d212642ed860d0b51))) (q (q (ReplayFast.packedGroup 6 0x340c0058051005a1a8400287a319c2217c21d862d067e32e40928301009e0d0c5d6412583da0492180d185167a294c59f8f1d03963ac4180410f9bba00044188a151a0646145098d891862286c6378d410016014401686a104aa043c5e68a8b0ace249c1b68bbd03963564341830086db37745e683cd0c1a4ae426d8bab108a2ccc3228db3035a0b7a180c467084a24542168e3d0d0a2544108836c821f09544188a151a0646145098cd914363b6c6a087a3067e47344938cb904ca1da40e58e9100fb22ac3f6406b8bb607541df941104d1002e2da8051005a00040098ddd0c6e01ac53b8bf1067e043c4188b45142a286c509898510aa340c6a08edb19b230c44938a1f005e10ec005868f03da2ecc0e581bd208a0684327854721da1d3caec850f0a2e0d649b183ef00fa0fc2107c411041e3dd4188400b9bba2fc45f491ab00162a62087c06b067e37745f88a770b6a000412a810f0d8e2ca41ee8bb3080e101470385cf142a286c5098449088e340c76d8cd905b3072c0de81a983420992087c25500d60cfc6ee8bf114ee0144016800100260efc2f1841307ee31c45f48bb3001615ec3ef406b8c6e01446ee83cd005a00044188a151436284c50e8d031a8231bc6188d35230a01ac0878a8b169e243416c823d067e544c4938109035210ec16f81ed133a45d436d8bbd0d0613240e581bd0ba60edc48385e30b7a067c2178b32821f20c45098cd9143631bc2da80050f46338469f843b06860c0408786c6868733843d18d3f035a20c450a8d03230a284c66c8a1b18de3b6c6a081cb1e3a0cfc2238cb9102e237c19d4301835a501c48b8447102d043e2f1863703da1834134868b09b6087433b8aa080d700044188a151a0646145098c31143631bc6a0863700a2377401686a104aa01ac545833f124e0b6420986c716662ef44d981cb037a119c0878d0c85b3377400988c9298a2fe434083de80d709544188a151a0646145098cd914363b6c6a0806b0d8e06c40e58f1d067e32e419d406b800a09548c283bf0bc6104c1fb8a7b00d6249c0e5833a847753147e48bf8837b46140e58f1d07a501460288ddd04762da2028c001060201444188a151426350405e8c3119762ddc59b8b71152a08f4a89804f037a2c42028c2550002014454a8ddd10620b6423f8a151436284c6818d41017a3b6c66c8c31230a32ec5c092030d460cec3d18e3315be14aa180c001060220c450a80bd16ee2cdc5098cd9143631bc2da8ddd17021e8c6708d3f035a2a5411e8855123d0cee3d18e3304c90c0612a85b50002377416c8bf10d662dda16cca951bba004c418847f142a286c5098d031a8202f476d8cd91862461465d8b811c66355450f87a30601014614f8b768003004c5f58b6300020e8c4188b49142630c40288b2d05b21ab45e342fb95662bb400b42d9802601445968beb16c600041d18831142630c466c8a1b18de28546a08b4914fe0b645db80e109da37745ff833f047a48dc8e68b11122e1594085866d0f110b66363805180262fac5b1800107460b6453f8051178e0bec5db94591bba1abc5ff42fb80262d8c1d1802d01433774039c60d09b6159c95c40518256004c5f58b6300020e8c4188a131862336450d8c6f142a35045a4802d05b229fc2da85e3067e08f44c29513124e2c4421d8109035201445db8ddd0c6e2ffc2e991cd122e132427a85650db223c41e9880f22ca18146fb40518bc619041348ae705f6007603982a70efe393400e400185c609540098b6317d620cc50a80bd16f6111426b81b100262d8c53f8833142a37745ff8d031e3a2cb45098c3119b2286c6378d41005a1a8419f91cd143e0b34000834309d20282000c833142a35044d98a1319b230c450f91cd067e340c78e80e1143a34d450d8c6f00a2359c3db85570002203c2c485870dba08fc5478210800320cc50a8d031e3a03846748e690b3a25743028001067513a63db8a591efe203c34183270c0a39a2028c4f50ab62424462819f00a1135e00987270026111459688331426362450d8c6f16c6285405e84d7178e004c5bd8beb0c1a2e94a0e8dbd17e62bb418381ed0c5a191226bc6c7088b004c393801316c620cc50a80bd16f600b45f58445067e104c5f9906728b2004c5f5802d16c620cc50a80bd16f629fc22281b108262fcc3408c71142633648e68d031e3a286c637863711520f7a209c3bf03aa15f43bf91c9157e104c07544458256004c5b18833142a02f45bd8a131862336450d8987005a09545f58ba5239a287c2228bc7240650741a444458bd20efc1fb441d8c62111443143f78c6e07543068269156619d42fc886f0aba005a1e4cddd052d0c9e2338425122a0c9a195c52921d90c9e108871d0bad043e11f8f7f072e043c3d3430184ca1da454c42cd880a213c166890085ff158c55c42d996f60be45a4426b89ae4582132c3d3104e193c3fa423b85c6004c5af8b6322f22d42009c2e31bba004a09acb8d170e2e0c1358b38824b2fa453d8bc517462d1c3fe8834823f0a5c1fe850281e32ce420e8b8e81cf0d2c025823b23021b6a035c1b10e1d00c63818b030df5004e50c8013026a1c0c346811f006218f40b58ab30c021834180403181ce1c0c3e480310c1a184c55f87910b36099400b403180a61f2444e84e90e061a3416c8017024a0f2417f86b10606) (ReplayFast.packedGroup 6 0x23541668b1104663e4c42f862f0ab602242b28cc312620f4c12182f10d6a07945db8525055e2fca06fc01301be2d8c000800b00522da45aa8b59105e284c66c8e3315f23d4c27a89030ab6330c6188a1b1db628544ac8d0319d2295c12a815d0a32196c5ab8b511e26456c20990bb01c1037e000800b0052004c06f8bff067e20bc23f8a151426340c05e8c311b1246145c08ce917562f34545815d082631d40d88bf91e26011e2f6804681bf002c06f8001005209540ae829f0b0620cc0c98a1482d3287c71981a882bb0efc383860d09b60a24197870881bf004c00080291066284c66c8c31053e2dec1868a151a0633a45e38a7f08262fcc67d80df176e51640a9d15b09b9037e34685e90c1a136c2d4815d048e086453e84bd0759002e1718153031a000402785831066285450d8a13143a340c4918cd91a6a002c5b48b5516322d5c71981cb01be2cd4025812d035e059c1e986071a0a38320b3c76b0636213c1658fe4825b3cbc58640df802600040148153009e20cc5098c3119b216d40058b6916320a3c0c68a151a062d5c0e58e3314363b6c67485830d1a09540968d3f10c203840d6843b02e6181c06f88172a1238342cf854706ae197c8e483f9093a005c3c68166825b000441480130f3642ec8a1827510ea1dfc55f40e19c6638bc132400b800200a40a9804f1066287469a8a13186228546a08d030b0618dc0c686a1105202f48c2800b16662eac5de8b8101c2071c4d9833f124e06f40e583f9120e10940cf8071122604b4108810903b2076c2ec839309c610ec0ac83e8801720cc50a8d03230a02f450e8d35142630c466c8a1b1db635042c180010052067450f8e33124e099c0de800b120e06842b28a4d1a7e193c77b87f50e9e1d4c16482d900e22cac36f816885b32c7c5578e3113650b2658d807116d9099e5908b3d1732097e02581af07a607263b485771d2214b483641af9066284c66c8a1b130e06842b291991a7d06762c182551066285405e8193942630c466c8a1b1db63504681819303623c7450f8e330015064e5b78a1f1c66249c00541538bc604ac0008029105216d4170850709c6139489d81af033a20c40c98b69166a054c95c8b50832700044188a15032602f40878b808327004c00080291052178c17084e30a0e44ec27281af033a20c450a8d411b92284c6188cd91436261c76d8d0303aa064c1738109031a003c0878a1f16222db459b94ed037a06842b2885f0c9e466412f87f4833b0efc38383290511064e31b85e30c1a40f426a8674831b004c5ff801316c60cfc53f8001005220a42da86370d662e945bd810f165a013c5db83d51066173c070857b080a285450d8a13143a111c2248ce91a82261c66c8d351366064c24383d3121215940388a4d1a8a2d24096870702121764264818c8327181444b418d83fa350468186a109e6127424184ab0d9a0c9c3a781e1109a164403141718e0e20a4436836f22861adc0b3938c821f18dc2f183f4812f43ec6dc407181c20eac8ce404f8c6e004c306849f239500b6414868d0bbe08340d292b92a6a0fd413585f11399002e8c282d880033774000800b040a004c15b831d009e0bbc1d788311426336450d8c6f071a186414b8d3f10c206b46188cd9075e0cfc11e8f2d122e1314588400b9bba000402782ef001609fc00982b7063a0ebc4188a131b1230c466c8a1b18de28541c68619052e033469f81ad02260c347bf8f670da20672005c2550026000415b831d009e0bbc1d78831142630c466c8a1b18de3b6c50a8d410b6a222430c8297061a3dfc3638861063a0bbc1d78d3f035a00b4350801305a20b7415881c70596205c1088d45122624ec00540519062284c66c8619031a0a5a027cddd0026000418e8051074620c45098c31143631bc10282b7071a186414b8d3f0c5a01c4027827e80e3178c11e81c9162101466ee805100e2004c00082d1056e0c741c68619052e025c13f82e31062338469f833f143606b4223862f18de156c2098eb11efe175c1b8858d26cd025e000829700261864028807105a20adc2da82e31062338469f8a1b035a111c6378413102e155c297407180020f24000801305a20adc17183fd19c10146171802c80170b2419087f480030b8c0058b5f000237745b48ce1002642f469f81ad1062284c6c48c3119b2286c6378a5700a201c43178eb1239a3dfc2b2855b0bba00e42c681170cc101c66708d3f035a20c45098cd9143631bc0388b35239a29d2038c831142a340c670843b000a2d8469f862d03da2d5c0e581ad1426336450d8c6f1db6295c016825508262c648e688171a8a2964164880f0d7e0992011d14d04ce045c038400b8016043c5e18051005a00040098ddd0046159c19f847f012e20c45a28a13130a215466c883b1ea6411435a819317660bfc6384097800200b4087833f08fe008c0058bc300a2004c04b8d3f0c6218bc0b88193208a1dac33241938ed2064c5d04171997e38ca04bc33f00462f0c63887ab0f52104c5948e07142a284c6818d4119b230c404b918511aa3d4c62e84c9208a10ec35a817117660d6416fc517204105c63cd8c7102e21a3c7af82fb024b0a9c55f410f800220c45098c31001601441e68ddd021e04945a78bcd1516243419f804f02320b7ca894125821e00044188a1319b2286c6378a151a82)) (q (ReplayFast.packedGroup 6 0x336414b8e33063a30c450f8a1d1a6a28546a0800f07e6000408782b305de0ac402581c7040e06bc68289610815009e005883114260a5c0008029005a013a011c0010052002c14b801305a20c741c686cf04aa0cfc011827f004e0b744198e3d07ca28545098d4119b230c45148e330aca022448d82a9034a00e41b88413056212b40f0824280730cfc1f586890bba090c97340278026002c168827f00020acc4178a13052e2be418e8c3119b2287c7198089123615944b68d89142a278438382550d1a1b3c0ae82ef023e12b42818113055e08cc1218f9309960dc40f28f788047002c00080290566008c16e801305a20a5c4188a1319b238cc18e8c31143e286c4c38edb142a35042da833f0e0e00bc21d83fd021e0bbc15891f903fa0fe40b8879b1a7e205c6a28ef70aae4b042794023801600040148831142620a414b87070bb6083428281a480170b8c00980270046002c5b48bff16662a2c5a78837142a28746818d3500722ef40de8a49120e01c45d540398026002c5ff8b6900462ccc41b8a151a0646146a08027169e0be45c08001175607242c78a8b055e53140f48e908017008c013800b002600e452b8b6316b22c6459a806316a9023e3b5821480c720dc50e8d351436248c50a8d0302ce012c04b8d0510a205f40c089908073000400580270046037401486a101a620c450a8a1d19d2340c6a08d35149e037c8c281730bd6018c01c8927143a34d45278a131b12336450d89231db6285467480971642161435a84dd158e0edc3d5816f232e023c43080410c5a53ac2b982f70e9e2cac136808109e2073461a8e56812f284c66c883b0096072404b83d301f100e601c8b9880c72c5c59d8b3d2226018c68786b5149220442428e7503c20c9a0b4c47d0621034e01180270002002c0098833142a286c5098a1d1a06350476d8cd91862362469a8a4f01ba0abc069918502e620ec0b48a1f1c66249c2b283d30ed23a4429487ed139e07243734173906628546819185143a34d45278a13186233646a08b2317362cfc19f92371c66249c12f40d380262f1c5968b49174a2fcc19f811307d6034a06ec833143a34d45278a1319b228546818013001e567ca698b3716362db48c2883b0096025c0e480f907a6101c06e885102fa264207cca1319b2286c49181a10aca21848cb8766812f20cc50e8d350c62025a011c1d5004e0004014800b0026008c52b8b6316d22d6459a8831142a286c5098ce91a063b6c66c883b1c663d4c27c80f90cb62d5c8ad886b09ba2d4415d876b22962afc4e5879b21760fe40ce40f98026008c5b18b6900162d644188a1319b220ec0008029142a3d4c7198565125623fc61889590d1a17a430685ad09b603e40ec873d057608740b98571154105ce0098b63152a2d4422090570d5240a2011c1d5004e0004005801302e62ffc5458bcd169e20c417c8a151436284c5c08ce91a06350476d8923130e30c46c49185067e249c5d581a918ea2ef40c68f13037a17b42b289bb1e423e6c11c8635004506a65ff892705f22e04545858f0bd2183415785ad0b525314067849d1d2235b42fb80930a523c1a0c6c00b179a31d40098bff1062284c6c480010a8e48e4315830702121d3ca6280810c7a0a120b9c1d5004e0004014800b0026003c0b98831142a286c5098d031a823b6c66c8c31230a372419f8a1f1c66249c0d4818d0026534ca76945309b906a60098831142a35044938a1319b238cc6188a1f1b92340c8c28a1b130e015400781d5000200a434685e90c1a16b42d484db019e03e424e84bd1ada01e40fe81a915662a8423592988353004ca698b3716da2be42b283d30ed215dc7838d42831b063441d8565037a11fc1e9851d0ed24d8c74886030a521fb43cd8475033b09d407591c8831b004c4188a1319b238cc6188a1f14363b6c50a8d03000200a43468bad005e06f421d81a10c9e159469f87ed0a8e18b43a782b50ad654fc03b8517041d05ce0ea8027000200a4346800b00263ec406f85e90c1a015426d8ab325321c2410e846b1541037e19f8013178e29fca2c8831176e144c50a8a131ab20f946818d4119b230c4370920906bd00e652480b4804f002c06f802716d2004c5b18b59163220dc5098cd9107636246188a1513c2295c00080290e0e095434686cf1c663d4c08995cb0112156c27b8b511236264c5aa84cb007231741cb843b0466090c7c981e503c6336c71e8e250c5a2d5c0f68b60804f037c00080290e0e002c009817317fe2ccc5e68837142a286c5098a1d19d2340c6a080bd1db6261c6188d891a6a46145c0884517560cfc08988d5162208a4119818d179a31d45de8f130d9248e40138894831b2ffc545858f055e53145fc8e910bee14a43aa852d0f362ac4279417381be002c00080290e0e09540b9818d02d20abc0ce41699066284c66c8e331862287c50a8d03230a286c76d8d410b06249c0d481690ed215dc3f686731a8505a61e98168835338cc0098ba3139e1d4c760832b04c9064e3aa8956831b20cc50a8d03230a284c6c48c3119b2286c76d8d41053e160c014868d152a2c6c5b894fd24121a8c56e8af911aa2c440448565046624f41e98f93064214aa0b9c00100521c1c12a868d0d9e004c53f8bc7165a20cc14f8a1514262dec6818d4113c233646188d89067e044c50f8add061a) (ReplayFast.packedGroup 6 0x25646378cd91aea075c57a8a59014202f65b8945302a62dba04bc00100e21834ae3809716ee2f0c0a08b28812f183433c8831142a286c5098d3b1a0625646378cd91aea075c52c80970143013c20e8663080600a442840978002571c0388b1b29fa2dc46c48c3116da1b8c32284d3099621741c7885a80e3025c0388b97012e01c45b585b500e5025e2da81a500e60a5a038c5b500e22f9c5ba80739062284c027c441068e3364618804f1f7501c61e3807317e22ef45458b8100e21d8c06540738b6a01cc4198a1316ee11041a38cd9186207ac027d2091a4e013a039c3c70b6a19e445d8831142a286c5098c6f19b230c457a8a5900e601ec44e844105a501ee79b81be80e7227414140718cf220c450a8d3b096220c450a8d3b0cf2340c0eb8a131d22213c968840312ae12a41db8a110699013e3518816805b00041108217265e1e92014c1771ead008e00080fb2762022c30a87ae803f00041d985c9003e206448880950a1e3f3200fc0010766172419a881d1f6a364c12985171f9a191c9d340138c2a2bf456d400f86ba0002005cddd06e500066ee800100260dca000c2e31bba0002003c4111281000600080070bce00a454e80230bde004c6c0801f08e6002c1e6863b0c46172c1b4800f0c6218bc19f88550af6013a007c001004617bc00385e70026360400f863b0c46172c6c8802d06d1001e0008029153a003c00380131b02007c239800b0c761a3431185cb1b220da42c7860d0c2e0cfc02d862d0bf617e40b285e500e244a42d884bd09764d8c03c835906220a8c10e8a7d07de08cc475407183aa17a433a405b9ca63e940a38a3714760c6c6818edb03263eba014c001004617bc00780070026360400f847300160f3431d836913ea188c2e58d91067e00a42f385850af6185c1fd802d0c62013c7198447147228dc6ca894f1352420c68185cd0c0a4614439404f8b0a0cfc6c883690aca23fc0de815b145628c4841890b0d120e840dd402d9f4a181458540298e0e1a34000858f02ba1834014862d0bf20c0c8d985690a2207ec18840298ade004c239863b06d227d431185cb1b22394c7d285ab147228dc20289a913c2255c0648523101e1cb2011c00f000e00040098d81003e11cc00583cd0c760da44fa86230b9636442da863700462a7419f88550052179c2bd802d009e28dc51d8d0313c20f7c76d918503963b0414e86890fde119c081404fa16a112440b8d451dee3d8445a89f9080a18144f083df08ce0a74344832c805b394c7d28147146e180c302831b13c20f7c2fc84670d1213fc4988452805320a430685db009e4ae413540238c6e20a43468707004602646bc8c51144e056430040238e0e20a43468e1509c614dc0b58159002e0864122400b8002002c6c0401f800e003c01182af00d6007c04086d51565007e03593630efe472455f81d302ca0664075801e8047000401185ef001e1b3c0098d810c46172c1b4871f0e0a09541a080bd129a28dc20e919b1076022427a891b120614cc81482a90a3216e4a434023800e00046c085cb06d216d401c86b30e09003e00085cb0026188c6c0800f0bce008c01687050a8610c41b4805b0bde185c31185e70b0a3b4431883fb09a61e8c6c8836900522a7419f823d10aa1b6c2b289d71a0606f2035c60f00d500a630b86230bce17bc2c28ed10c5a0da420980290bd62afc035807903a6208c9c1406b8d1e1df428783550709016e4fa863b0a861a042f785851b220da419f857b20ce1cfc8e99027146e28ac30286310c5e00d4587401f92fa007c06289eb05f500b62f785431b220da41a080bd07fe28dc20e919b107627b451589430e7e0dac341868501b6201a011c0011b02004c2a18431004600b454e80130002188c3d183690c6e00e44fa86a50c7500e631b868f004e01dc261877f0a2e1454183820e805b008c2da80011b02004c31185430f4610c41b4802d13ea18ec34082eb0c6e0f7c51b885f10c238cc2248816805b00a4013c637157e2b6c57f401d8a2e17e2007c001002610c400e85ef001e009c54e80a1000215bc2a185cb12a6185a013c0010bde003c00984311b02188c2a187a306d2185c039860d004e18b42fc85fb09fe059489485bf0b6218ec25e802900f1009e8c88f64803b1b1c00980010c46150c0138a9d0862176c0118ae70b6a36043d185cb06d20cfc134823d10aa311c21d8449003a27d431d82eb102e4dba013c0230002004c2188d810c46150c3d185cb067e009c36340298efe16ca013c5db15ce07541df826900d60cbc111886f08760c1c57e8861188e28e4119894f050e016c09b93210ba629f426f80ee80470004007c0131b02188c2a187a30017172c1b4844f0e0900066ee82e300160a5c00982d1063a008c102800f1062284c66c8c31004e09fc41d8a1f1c66159400082dd056620c450a8ce9067e00a44b08a1b130e00b403281f923aa12ac2058d4309fa098c923402d90622854674802912de286c4918d41071a0f4c305831b040e33cc26c826f09e2350a014cab501c643c2000c00b00020acc00982d1052e008c102883114263364013827f10760c746188a1f1c66159419f8a1b1db628546a083f3071a183415783710c3634fc1f587550eae18b41e985fb00f6054410085dd0b1a045c46840278016009c16e801305a2008c10288311426)))) (q (q (q (ReplayFast.packedGroup 6 0x3a600080e9003d066e1c3815f2aa20bd204bc89d1062284c66c801f0f7e37740468096830b000444e801f0f7e377434a870b11c211740cd81af1066284c66c8fcf0c5a2bdc0dd874f1296272c30983f90bf6459c0c285eb100506ee3df870b0d2a05243a28747070e46cc13c8c730492219400b833113a60f842aa41af8e161efc34a88290abe1adc934836f271a2bf497b89d30baa070433485fa833700043df819b12961de407e808b0b6247ec798849110ca31ca0cdc00103361efc34a87450e8e0e1c8d98d9304f231cc0488249110e21920d4c1e7107d06760008695027a1d1c1c38ebd1b26537c07e88d3012103a634a80e8810f0d1c043419b800220a43df86951f6a124c2ff86b70a2e1c2c0f98c8a8137263c419809b1425064e8148bfe831b285c000417d90622854681884f1a7609ec5098c311d224aec0bbc00f1062284c6188cd914363b6c50a89591a762dec5ba80839c66020a05ac401030620cc5098cd9142a278405a81738f3e394c85a83cf053902d65da8bc5016a2d1a0b8cbe1176e51645f9862725fa34441a7888e82df3364027841d02ba20ec4f68141164105760a08b2c82a71a540a980770481054e00083b326e60dec0ad82170442195209ec69500ee1854120411180021a349fc40f385ea1ca2077cabf0c7a2a8a071c209103d007e6ee801e818f031c41840dba6561b1429a80da81334f0c0004051801e2dd4024c1d7103d007e00f80490235007e00f8049131e03ca00fc049172e01245c6801f00a2038c4538098803f04442b38049003e0cdc0778000822316d404c8049131e007c3478775197e18dc2da8e851f9e349c3cd87b9070e1d1c3a288170a1e14540cd801726d20a8455f841f00f1038e4188a1319b2286c6378a1513c2340c6748051009202645c795d524061eb434088a323fe18c45c28eb105ee13dc01b915b132622a4280872c813301244188a1b142631bc66c95d5171e1a0445191ff14b20a02028c049172e0004024860d2b8e007c3638833142633643f480511a9e263c5c68e8523fe426418f8141165501460248b8d1066284c66c8a1b130e2dac4b58b8716722c745c19203083a134c1a54049809201440008049052e069415b801f027a4494102404980922e045458bf1003e02645ff8831142a286c5098d0318de30c46c49187068e038c5de918b039621ac1e98111179a17b40a6c7a710fd044604c804917022fc45ff8831142a340c00f80e3177a462c545918703960f4c1a38a1b18de3b6c4f08bab02162d3c26887dc821718dc5ff8a8b17e20954085860f15b653145fc88c90fde1ec4413410b80022ffc9b994f923ae364c07384ff0a2e08ea073c6370cb21804309810125aa2952071c0010c1a571c363856701f21c5a04cc00100922e045458bf1003e04f45a78099179a171c41a4099969e08f41a387e915162eac02a88331436284c491898718de30c462d92bd087a10fc08480d71666026467e40d7800207541da85e302990266187810b00960b1408880d70ab2153c27d4049913a007c024817100eb183c03a81528093000402480e3113a007c2b3816f01ce4dcc0b880990c26475ca7c815d1b25039e4188a15142633a46818cd91862013c09f80e7083a28a44f68beb03fe2d220b8c049113a283204cc001003e01e411393730092038c44e856702de1a3c8e4812120de20c45098cd91aaa18b42b194e123ae576404c889882df03e4506415d8a2e19620adc0010a2e16620a9c68f01ba143c0a991c92bb1054e04c86391ae617f209fc53d14cd047e28b8d9282070004306810f02061e4406485b10c86047a064c001097a12ec36080c8823f000430686cb0b621f8c04885810a163c52087c0010c1a074c21180fd033216c41a9889a820700043c886f31506206c349864313ee16c435d8c9c81f30004306868f1f6a2bb424984eb05bd03be347877501d30e1c42140e797663cdca0440e39062284c2da804f0091037e08085fa81bb01dc34791c90a1e4caa06dd4e101d212fa06cc0010b8a0e0a069c0010766089422f80fd23921152065c00f04264242024c01f00922dc44188a1319b2034ca298d8916de2b1c50a8d0319d2456c50d8edb14b62ddc0658b7b018a38cc1af40cb81960002069cb7116ee284c66c92031b12286c6378987124600045b88b770c1a2db4ae384d304b62c6c0698b7b0f4636cc67040d380022ddc3f4813d01ce2cda065c13d08e10126000801f1062284c66c8a1b18de261c76d85b516ee22745bd87a319c2217c0d68b6d239a205c6a2891709a246643fa8233166e012418a8f088193364c04894de818b1e8c71740718c063aba00fc01f00e2046a04bc0010c1a0b6c28b850f071249543bc88b920fe0242038c01f172e007c04b8b8a803f01c400f82b7034a0a5c11b827f0cf202ce1a38831142a284c1e8895c8143344433c8c6f26ee0d3c563873b12d612cc09f80d8803f007c5ee8be716ea11046708344803f003c038809717e22a2c5e68b810cf20d1c4188e3d142a284c5568bbd1a76340c4ac895d18622d3c0eb858d0b1602cc11f882d0bae243c4969305194202b4691874f18221db45ff801f076e0fe442881772439025e04b8071014229dc5bb8bc317660f941a38441106638f40a18a130cf616da050c09700e219e44188a151436284c69d8ce91a06) (ReplayFast.packedGroup 6 0x466c027841d107613e401483b6817b20c450a8ce9019204fc5098cd91a062e0471980bc823f000431b845b023e17e20aec1831426336450a89e102e5056e0078b8116f62dbc5bc80370f3e38bc9e44141974a2d2459695f3178d010631280408193000444e8021003e1d0c2c78ddd0c1a043cae38831142a284c50e8d031a6a293c064874f23923a444278183028215040ad4141800222746ee8021003e1d0c064874f1d2220c450a8d03109e060c08791c90c1a571c50e8d35149e284c2c785a90bb6040c200895711560502081c831143a34d45278b8116f62db459b8b1b00c62dc2064c0010c1a571c010801f113a1d0c6ee8831143a34d45278a151a06284c087858f0d1a1bcc09980f50192040c39a8e91109e12f40c1815b80f20aec4ab88ab02b605060ae90ed0dce05045a781c9175505060a0804e82bb37745ff815d009d056e5c08b7b2c1e2de2099c0010b6216b436084bb0aa1040e000801f0042043c44e8ddd1062284c6188cd90c1a571c07a94c5298e3074814804f02261b9c0ae40c98002183404880c90cce43643f1850b0ce23c5207ac0010d1a1bcc09e8659016a01e428b80c9054a22e437680f4816b00043c187e30a4e16c201dc00f16de00ec5b8407d801e20c450a8ce91c1a1c342cf407380021c0c3468457051a08940998dd50f2101460008a7126e61c0c088807901fa0d4c081402d8e0604443df87cd20d224cc432924b06fe31fc37d40219bba0084608815f018e20c47488183142a286c69d8d031db609ec0168b97171e05dc5c8879f0b1e38bc03e402d82be00840168831142a340c5098cd90366031c69d80510802304413d8ce91d22060c00f86cf00e605f40b880b50ee621f48ca815a82fb09540a9cc1d0287003c608908b08ea273c324815280e706cc2da804e805b163c0af8021018e20c450a8d3b1a0601442008c1104f6284c66c83f91d22007c01689570a3a14b43e2817d00e6050c43e417d800220c45098c3119b2304474886030766025420688190c5100b62c7815f0042031c4188a151a76340c0288401182209ec7488603003e00b42ed895708c21e5c2d4851d0981057e010889d02be33c40bbcc111a762e3c5c18b8b102a2e120afc89d0042304441989cb142a2e3c69d8d03124a09ec5c580d78b1e035a082c1e71f8901ce0108c11106a285469d827b142630c466c8d030b1e272c748805107f2060c200860302ee01cc5f38bf9179a2b3c7e280ad036a14b410183ba80e700846088e91003e1b3c043807302be04120bbc00101f64ceca1e85b122e206e20afc831142a34ec06bc67b00550146608827b124a213c0c18b7916ea19ec15c8050814b335c13d402d8002176c377802d014a0ecc41493b10b52014c26a8857002e09249d14023803e1b3c5ff808716f5008601080230015028e96b8184804737740108831142636246188a151a0634ec391801f0d9e008c06b874f04f6213c4268183033205dc051815b08022ffc5f38bbd03ce2f340e5815e82ef00040cc8ddd004220c450a8d0301ae1d3c42783f9109a34ec13d858f03de05dc200895702fa2ffc5d58b4f03922cca0bec0211062285468180d70e9e21340118199109e007c2c78d3b04f605dc20089570a3a060c4558461142630c466c8a1b1db61a5439186cf010e1fb43cd83bd23661bec119817c82ef37740bb8b80833300040078ddd004220c450a8d0301ae1d3c426884f030634ec13d8a130e46007c367825500d206140ad8bff17ce2ef40f381cb08690616007884d109e060c5bd8b6d16de2dd40e58153895e10d206bc0231bba00844188a131b1230c450a8d0319d234ec391801f0d9e035c09f81530146056c5ff8be7177a079c5e6918703961d8c8c5815f8d560d1c2f0415b98623364027841d010e20ec4f68bb102870d1c0a140a390622854674813f142636246188cd91a0634ec5c08b7b16da2dbc96b8b7116ea1eec59b80a30396456c375827282a700046ee80210046035c4188a13142a340c67481530c06183c309884d0a421ebc96b80cf03523984027415380020ecc00f869502a603a60008d930a2e056c21181b881af007c6ee80211062284c66c8a1b1db628546818d3b0b1e035c0ce879b133609dc6098763212e38bc13d884f0a52255a06bc001003e04f49b9869507660f64306815a80470004010801f0d2a20a401180d7035d037e08087ae81af000403486208047000400f882900421a540118868804b00041da85e303aa4e5406b40238002007c41480210d2a008c0128842812f000434a8829108500966ee878d092a131a011c001076620a46ee8695004604f440e937307b2138c3c6815b0b420092046c62d10050086000889d1bba06144188a15012e007c68180e9011a1d3c4a5884f08ba263c1fc86130ef225640108b9707961f5c79f862d01bd0086000894b0c262bb4a19869503a203dc0cc815102be008428b86b91916126c2fc838105261324316833d07b607120afc94b02be005c3df84e705ea092c18988010df5023600080e9003e22740c287bf0d2a05243a28747070e46cc75e8d9303e61c04061808d0bf653fc55f8439054a24441c080ed079502366ee889d1062284c66c808c818700041c38d930e8a143c3a3819b00f210e415280c3070103a6000801f012e1efc34a882901d206bea19854b1085)) (q (ReplayFast.packedGroup 6 0x5dc51b8fcf0c5a0f12027c3a70409010e10283b105dd00360008003073a22743e08299131e2e5c006804f00860932027c00102362e5c14c87c1016e271c07d85e91b26571c9bf85af0c0627fc24e83f9032e2a445c78cad20f50036000800302360a643e0839d0bc60034388822504a2435c9fc81570706325c3a783f908ca074404685f2801b000c3e082990236011c12a8a5f001a2e32023c0010bc602dc9d88a691032364c24886570ba1010e3888d4f044a094460593f902ae325c1c1818908ca1ca2006cb83001e20bc5098cd9143631bc50a89591a0633a469d8b6b17162e1433c8ca30c9227c48c588f9082a110400681dd1b72069c1eb4041814230aa01fc3a905dd00ee1d48b2080630ea458d402d93e223e2011c517013e0a52010c0010766138200fc0010e0e0a32001cddd0006007c1688297034a20c450a8a1312b23364618919b07fa0d1c82b92bb20521a8c69384f50112240c4988347007e078c14d82c100c2443a00fc003003e00840168371052e06941fe811b068e0e340398051040a0b744188a151426256466c8c311a4e307490486a3257640a427a8565046a240c336803f0e562812010c003034a007c11b8833142630c466c87e9052e1b3c02780870cf602ca001cddd0042000c1b940218042008c00f87030222000c346803b157e20cc4e58a1319b230c4020804700862e5c7428fcf0f3618b4018823314862daa023c9cb10662854681884d0306287469a8a1b130e248c00f8021005a000c5c78a130fd21a845278b6b08de2e0c59c8b1d170a012c30283d3084a24e44cb8913242e032c2c886890a19010600083f90e0604443468457134608944c7879129c2325402c80ef0f920f0435b82331baa301a01dc0210046007c381811100061d3c6cf94e1157e20cc5098cd906f22e5a011c03b0046000c04d403b8002000c010898f172e00ec3a791c901fa022c2d884bb0d86364c540403b8002007c01080030d1a115c09e8149016a20c425d8a131b26336422d88611f9e139c3cd862d0e8e07cc37d86c10e42030c16a84650bf5008e000801f00421c0c088802d14e201e407e808b0b6212ec4198a151a0603cc10f8353015e41aa001cddd106228546818002801304741128058800703240118041106228545098a1d19b230c469a800900062a2c533888d00ba02e2004c831143a34d45098d891862286c4918edb142a227406480090e9e2134301801f0042008c247884f07f2021402a803b008210040c180bd02ba2d3c5d58bbd10d6072c1a3848707a624240cf807b1666011c012c1d50c6e178c01240bd99b22fe45da8e33023d009601286750bca17f2042c0010e0e3a248eb84a3037100ee011804100121d3c4278401109a060c064889d1066284c66c8c3100750106004874f019222745bd8b791066272c6f68a151436060c6818edb02b5008e004874f01922274010801f0e4647243bf877d021220cc50a8a1319d2340c66c8c311b1204fc011802900aa0074081816f177a2ccc63a8bcd10d60d1c8d7862b0bda26e431a401d8002184c6d3814f1b26197400e402980024724211868d0e0e01141464009913a20c45098c3119b2286c76d8a151a060324004884f109a060c014815b080200ec0208a8b20ae29ea020c001113a0324010801f08ae20c45098cd9186228546818009109a213c0c1802914363b6c0ad84010076287469a8d89124601045a78bab17f22ef4302886b068e121c1e98909033e01ec5998085008f31d40238bcc80f7012c244813123021e844024041913a03244188a1319b230c450a8d030012213442781830052286c76d815b080200ec8cd811f0d7900ee5ff8a7f17e62edc13b8193116e18143d981ab0e2500a60008009113a008400f84571062284c6c48c3119b2286c76d8a151a0633a406486cf0e460424011813f005200ec5a78bbd18ea2f3443583470c5617b4020403b80022274010801f08ae20c450a8d030012213c014840119d20324084813f142633646188723004621340c18a1b130e3b6c027919b00f603741db8b99167a3cdc455852d012646347fb402980022274010801f08ae20c45098cd918621c8c0118109142a340c004884d0c06213c1fc8a1b1db6032408180bd076a38bc06c879b043e0e1c0ba4009913a007c4188a131862336450a8d0301921b3c00494c5298e22dc60e8347009e3d4c059862f08ea11e4453872513da048a004c89d0042007c4188a131862336450a8ce901921c8c01187690ed600a4425803b0806042409f8001001e032444e8021003e115c4188a1319b230c40118a151a061a843678771084a23a403d8b4f17562ef463a834719ca37dc4ae8d330942238c0fe800903ca039203dc0c91062284c6188cd9233601ec08fc0dd009d042600088290c6e116c2a680851b26176428b878a81bb161426e4085800220a42a685e305c101ee8cd8f3700f6478434d403b8002212c4188a1519d20324010801f14b62dbc01d807d08b612742a58d928053000444e8021003e115c4188a1319b230c43918023143a34d450a89591a0633a402a80c910a2180c08f813f017a00a45a78bab177a2f348c583470bda121c48481c3010a302459940858002007c08f8bcd177a0ed40ea80dd028a04249f389db0109037600080cf01ee20fc24e87350f06037403c402999b2) (ReplayFast.packedGroup 6 0x33a46818edb006204146088925285609ec3038605103e050c1658e2f03ee2f82018c001113a000cafb882f1426362466c8a1b18de261c76d8a151a0633a469d81b104aa04ac00d8497013635d401284990b0a021c68e915b158e3c4c05084d3239a0d24062833a804b00041da840f0bc618dc0138221065e27fc4888291026e175200dc001081e011423440199c1a3a441678003079a1db4257807c801b0004207835101fd000e6ee80028013000490980ab1c81000e001800d0015000e00180091fd2006c0188009001a000c1ce87b51afe013c023804d00c220bc50a8a1319d2340c66c91872316072c8cd8019027e0f4c1d38437167d006600081d5003201542f18025029e068c307805880db0e9c59d4061874e2cf202cc00110524dcc03c822706f624bc054813b0c7e2bf48ee832508f60b948e48650809b0e9c5a440478012003402a8003009e35fc095801b00620e740598563005e0e9c057402f8002075409091390d1e178c0a780bb239236aa00dc00900063fa400680090062000c09587b51afe013c00d83a7005d010620e89ec80370004006800908c20154001839d003607542f1892f15ca02ec00088290bc600941708abf09ca086c3ed82bc805b1f4c28a8a44803700c4004800d00060a0c225801b1afe013c2dd83a70139006e225882f11ca161450a8a1b142634ec6748d03130e31bc6c4802d052e2fc45a78be717fe462c00d8d230cf244243b1826119660e646a1402d905e284c6c48cd9143631bc50a8d3b0b0a00b411b8041056d00b6681918b005900c600480031fd2000c1ce800900aa00040ea806c801300340018255008e00c4004803b003f1a3400f403b801e399c01d803f1fea20bc3b18d85142a484c30386051a7610d41d480c0801300c40238255001a04ac0ea80590012018441781a5052e0ff411b82dd05a20acc2a9827f1436284c6dc8a29130e33643188c1d1c6606842ad896f118a01341f34009801a011c01881d500b2002416e8593105e285469d805d08510166000868d00421c1c22b89a3044a016440c80290b2a150443692730fb10186007800d105e285469d8ce91a06028c0178bcd17ce31d45de8bab03ce2ffc8ad87631e26027a017c00f105e2854674813f1426336450d898712b2340c69d8061230e466c04681cb23160f4c2208fbb086e00bc5cd8bc1034e12bc3b184351ead0236007882f142633648cd8a151a06461c69d852117322ec43b19213080604a44558d4280c32e945f08bb7095e19244f8918b131100260008031008e178c030868d0e0e0022030c00f00620954006806117022f9c5de81e717fe1d8c41792131b0a285420186051a7610d2030c00d0062011c12a882f142a284c69d8ce91a063364051806100ba1af4a15918b02a50186018800d105e285469d82551a06028c5098cd919d2011c5db918b00ba05f4a15405d8c6e01843078ada80630004007804704aa0034001839d0b1e01a427780971b3600fc7fa80311cce1d8c4178a151436284c6c292131a763b6c66c860307f2100c200925f233610342fb80d7115614743fb8095025203a45d14047801a000c023805d1b3620bc5098cd90062208473340318062000a023c00d008d0176095800d00ba0954046882f142a286c5098ce91a0631bc6188d89027e02bc5f88b81179a31d45de8bab17fe456c6698f1310d6461c1e98119029902be006882f142a33a409f8a131b12336450d8c6f1a0602bc05c8beb17862ecc435919b1ea620ec27c40b9801a20bc50d8c6f142633646c480af130e25ac8278ba504ee51645e387b7158e0d9a057c00d16ee2dec5b88b6d0f4636cc430408d801a000c02e808d073a02bc0598b81177a2ffca628bf9105e484c6f68a151436100c200860513c23b6c637810a81670034638882f1426336464f82772ad200144ba40af8002178c112825103aa02bc03b877d0d9614ec29f84b9124219d41b08afd05560fb2057c001044a4dcc8eb8dd51222364c8e480790fb205b4adf86f508c5008e00082250c6e01d49b994f923ae24440f8802301cd023602e8255001a0a0c225809b008e023404e4047808e0a5a04ec82f142a34ec6ba8d032316028404e89e28143003c4178a151a0634ec5f58bdd039612bc3b1809f886a484a04ec00f105e284c66c8c1d1f76110450a8d03231630c469d896b1cde00bc33c809d035611b420a409b8b762eaa02ec00d00060e7404b8d9b00ba034c0298c7122ae0004112845f01fa176c39e807708420c8c04a83d903ea436477a866f2821025e52e8000808319e4020408d801e16144178a1b18de28546818ce91a76284c8ad802d17e22f9c5ff8d230cf2015c0eb8d11110500b669d8d7519b2340c514841d13da2fac0168be08113000457685150c26183c06f8600810f2fc45f38bab00362ffa03dc00101f601ce00080690d2a04f404a87af011603a2030c4c70a96025a02ec3a9020d011e15b83fd019900360008003073a003444e87c1008e138422b89a31032364c24887f910d9011e0008003113a00344c78b97008e1f0414c811b0e1601741ce882f1b7228543168d0302ee06ec34a874f1296213c07b83f90f7e45f457b405d800202dc2f480fb2b8e20646c9937f0b5e180c4ff849107f228247ca40478002000c3e082990e16046c1ce85e315ca14c40238d9309c2))) (q (q (ReplayFast.packedGroup 6 0x27ac07f8875054e149a004cddd00623cd4608808900120954005829928fe3a4450a8d3b19d2340c4278b8b170a060c508805703ae390400c8c2a816f112c4178a151a0633a48ad8d3b1aea000c1e6884d15d207e405b40318062022600480030362022479a8c1100060f344179213142a34ec68189e11aea2494303860501d90226001802b0016002404d82fb15762afc0448307000d03b607281d705822f745f38bdf286e26aa015c44d055a04aa004cddd001203b409f8f350b1e002c14c947f1d22285469d8d031aea213c0158b8a827f0024018c03100bd00266ee813f0006025c041813701ee054c04d809501da3cd4001809b0c2a142c2fc862d105e00245098bdd17ce09f45ef413f8006026c04b8083026e03dc0a9813f1f5a37742b3413f80161b1a076c13f0ec61fa4608874f000637740768b8a827f37740ad40f781ee04fa0adcc110e9e000c0188b9101db026c04b8083026e025407b813f02b618540a9836324fe1f3c25b8fd6806300c4001404783062edc5f08ba50c0a12bc007401983be03b2005c019008e002a0bbcddd01361d3c2138027054e02640bb40e78c2a022c061809300f10046073932f002102063a78081084d05de37881758d3a0ba2000c89f000105ce424800082e32164000416f8c220002007c00f086905b6185800082c71144000415f88d200020aec6d70001056e2e4800082af08c400041538bea00020a7c879000105361f680008293353c000414592e6000209fc4b5000104ee6a48000826f25ec00041358f060002095ca3f000104a61a98000824b0f64000412385860002090c1210001047e4978000823b281c000409181220002085cd930001041e2068000820736c400040ff94420002034c069000103f622b8000812b025400040fb8b2a000207bce23000103ce28f800081df192c00040ed801e220a075cfa70001039e4a2800081cb003c40f40e38646000206fc3170001036647d8000819753fc00040c9abee0002062d4f90001030e438800081831c8400040bd9b4e000205dcf41000102e699e8000816f003c3c240b3a5120002057d28b000102ae7788000815303f400040a5983e0002051c375000102860078408813f0e04000409d86fa000204dc3510001026620b8000812f103c0004093844e0002046c2250001021e10b800081070ecc0004061876a0002023cddd008d013e2b3807c808f011c027405980020d44347824f27fa058a023c0010006011c02c868d0e064fe4030906b1b3e087c0368abf29c2009439483091555018600087750f2210640b280f706a6437202cc00100060d44023805900320184036882f142a33a409f813480fb3b8400040618002000c1a8804700b200643e088311426336403088610f365104347835b004d01863e0800308762e34078800106a20e4487c802680b300041dc822504a20262026cabf0049011e0268047000200643e08831142a340c001806100b23832036c0010c1a571a030c0190f8220cc50a8d031a76000c30180251822272c608801917160064024c049171d016649283f907220164012c00106a20e440124059824a2882027c019172d0126007867b109a060c00183cd24be0ae40244047808e013600c811a808f0004001803118220d4405b82550032484c4178a151a76340c13d892500662e2c01ec00f0c0a484c0c18435142207dc25485970d4e0b2c0c38c2a806709ec5d883e3005500c600083510eba0e4455f8025814e0bec2878968803718dc2fc401980020ed40018351081e00641be88d701da4fac0ea860f15661f94183803d002d006600080032bee227400d8ddd00320b7411b8205076a103c0ea804f105e0a2c1598593142a286c69d8ce91db6261c0128e9d214d009615982d105ba1bac1c680030c06009401981812b2a29e42a9874f05f6178c31b8adb055a1d22012c7650aee3c440494019801e000400d8003113a57dc1e68025105e285450d8d3b19d2340c637804500322f9c5f081cb00622ba442689250e9e1e14234817f25561c52018c001001e006c001889d2bee00944178a151a0600645f081cb17ce34ec0228a1b1db60f3430380312856422c717881e8063003c00080032bee227400d80250c0e180c00c882f142633645f38be11c66285468181cb16860e9c5cf8d3b008a30c450d8c6f12463b6c23081d5076a103c1a883cd01d600c4909881f0576452c062911500f2187c3cd8bdd0466143c37c8c9104562442018c0010e9e1dac2348bdd10721344224946a8033000444e801b000657dc012882f142a34ec0228d0303aa00640184045814a29fa00cc00f19d234ec32484af1a06000c1e680190c0e0114608942b008e07da00ccd85003101160078ce91a7619242578003079a01143b19213212a011e0718434808b00040078ce91a76192400183cd169201340228beb08d21d3c90980e3212901162578d3b047a19e46648f43151a13343ac40319756026c0368a63174a304c3b181cb0c0e284410a8b9b0bc60cca012ca67177a2ec40308bb71062304c3b18a151436284c69d8d0312b23b6c66c8c31109e003c0414019809a006200dcddd0002000cafb81b10062164c44e882f142a286c69d8c6f08520a5c15982370036125c15b8619004a3b5422140319bba0004007889d000657dc0d88255079a20bc50a8a1b1a76) (ReplayFast.packedGroup 6 0x38bc4ab40259062286c4918edb142a340c0058b23056a2f1459f8b9b1d22213c3cf875502ce255a008c00b17e62f1c5a48ba502822cb40898f530021006e00380050036002c0018025079600ec0358abf016601e40b28048804b026c04680fd0efa47240598165019601f44f5808880370014001800702be1d3c3be91c91d2200940b2860302a9005604d845a800b20c45098cd9000e002c001809b002a009c01e8c9f2b1e006c21d80050c5a159c04b80a502ca00cc0c68a0a80671834019403d804e00544188a1b18de3b6c50a89e11a06000c1e68a8b17e253145fc8bff11923a444278c4113563f24717818305e2148c28d401b804e00544188a1319b2001c64f843b003600165c68b8f000a2e4200dc0030016025c05281650d8e04040c680d902b22afc03c850b0035009e0038003013600f400380030d1e026c01c802701320a9c5258f9e807b159c6be40258166026c1cf4015802a22740128b97007a20c2021c0cf029d00f65098cd9143631bc50a8b8d14be2e3ca20868111462964224838a806703ac95c86910621005600a889d00662e1201dc077012602ba019c89d000e000c00c8b9701e22e3200cc08d0e22058c3c387910152030a00ac0070006052400a889d000600645c2400d801a013a00bc003015600562b38058800f3774003811b000e0a5c11b8003079a005c1b8889d05a2129c4178a15142634ec4f08cd90852005437f8e53216a0bcc15f81dd1319005e00b8003005b1a54015809b02be0bec0c58abf005a0c1a00bc007056e00ec0198371052e10cc00b8237001600fc41a8a15143634ec63785a3085608cc0418335274e07f419c403b800e08dc15b8679052e005c16e838d05a204e430c80cd105e33540d68a151436155c637838b1aa500ce001809701360e441b2804c802f001c08d800700660b4400580031bba0a5c01d82af002e010c4188a15142634ec4f08cd9060900ee6ee8003046e0adc30c8679002e344c1024017812e18340248ab3026e048c0ac81fd0fca129c01580168067001c018c89d023500460258191026200d40bc89051499001e6ee800b002220bc50a8d030066017ca1583f90062000c0b78003006600444178a1319b228544f0805f000e2ef45d88bb502e22eda003c00b0062001c02f882f142a286c76d80331a062494a1583f91fd200ec0c18d3b008a000c1e6860501ca0b1c1658047015a00f45fc4049813627ac55d85fa8077000c30188290c6e006c55984610bf63c9c1b981590d323144642816d1f1e1bda019c0310016001c008882f1426362450a8d0300be00ec01983cb00922134301800b1caa000c00585fb0f9e17e408092250a1e02e412b4049806200cc005805f07961d04003800301361d3c040922502d6015c70683f9036e26944be82a7039e02743008195099d00ce0018007105e285468180328077001c0018829027500c602f803100760122018c003000e01c4008800b105e285468180310076284c6c48087109a180c72a81ce810f000c00380710076002c02f829901361d3c040922500ae38341fc81b7134a0a9c55f81ce80e31a5404d8087048e391201dc03100be002c0038011105e285469d804514363b6c6818003079a06c401d8c11285624940c1860501ca0b1c16580471422075c84a80ad210a2fcc59583a9042a2fe2023cbdf078653ac5f0403d905e2854681942b059624943028183182234ec0228a1103ae42540569085042a2fca01dc003006700ac0af874f00ae2132018c255006200ec5c58011105e2854681892500be50ac6088d3b008a00f4019403b8062017c0038695000620bc50a8d03013600ec909884d07f2180c43a87d504920ab40a689eb0bfe056201dc177000500c612a805f002220bc50a8d3b008a286c76d8d0319d2000c1e681b100623044a1589250306181407282c7020a011c0a187ee8063000c008800b000e095402f802b02be00ec03888748023022c00580030136029c7f48831142a00441e58b8b01be2e3a008c08b00be002c0538fe9018e30447488007002200c2053c0070116004402f820b00060244024cb8b001651fc50a8d031a76304414c8049018d024604d8097010604dc04a80f7020e18540a281530b4a142c2a2849b0ac217e2045c003000e1a5402f800b011602447f48831142a340c42783f9055e000c005809b0796030475e8a4b0de21d3428780ee8123001c001809b24921a54005860d15660bec2b68127055a053420d809114c9022e34a80eb01361d3c040815f244a05ac0448615011602cc29c807881131f3c0538d290a1e03ca02fc05f1822484c44e800b28fe28546818d3b00be30440248b8a80bf001c00186950f7e0d6c02640318c06000c04b809b0062033c04f85b11d7a45c409585f9089a2aea018c00b105e285469d827b0062035caf74031801657b2008c003001320a404d80eb02e6055c34b81590021001e6ee80070012002c7f48835143631bc3ad8835142a34ec6ba8d031e6a304400183cd1d22484c0eb82b903060392003c02500be009401880070932000c01580b700af180c17d4031804a000c004800700be026c04b856701d6057475e8174800f009402f882f142a340c001809b012e00ac43a8603109a1d3c0138007054e0c1c0ba89ee804b000c1c88025157e026415380fe8033026c0a583910166)) (q (ReplayFast.packedGroup 6 0x27c42018067132614042a48f4e8047003c001863a803b003c0058011000627d2007c0030ca6006c0168ddd0006194c00d8019000636043828023001e2a7408485ef0c2e015401385e70b0a0fec012899f129e442c2b780290efa47243bf801c8053000c00d802900c2179c01186950056042c0748517070e180c8c18eb88057006c0118695103a1b943a2850f29c204d405e40298036008c08181210d2a036a013c01b0046183408791c9023a03d409940239bba006c0018023000600a46c080270bde002c00c80030e0a003c23b8763153a0c6430b82710bce08b42208025045e3c7c4a7867d0cfe42541d092f104b20e52013c0110036003c23080268053000c3828d81045a006c0018011001e118401485ef0882185c54e86950c1a01b42b7804b02260e9447995cb019e253c2d88a392ba601ba014c01b001e009e08f9248801f3774008801b0006003c07e80290ca5003e007801b0006008e0168652801f000c6c08705045a009c2f3818f0056000c005844108ee008c12a8d95183a18143038a39146e3c7c681800f109d00ae00d8003005601742f7402b8032000c01087a90f56179c23b802304aa161411780250cfa19fc78f894f13520e842e092f10c621e4a013c0030ca6006c041807b00d201cc029813d01520254092807901460e1c19780e30dd20a42012c019001600345158a390081008e00c800b0036000c3a7876301fa11da010c6cf0037000c3298ddd000600440058019001a150c30b8d810f46006c4fa863b0d02008454e8e5b1e2e275c6378e6d1a0628ec4fd8c9f1c66452c3aa87ed1d823ebc37e801312ad008600880030032002c00685430c2e006c31d8d8113ea0bac34087a3086202ac3828ead209e11042bb8a3700fe3da468185011f5e461c473401b8022000c2a184311b02008c54e8563024208f400d85ef0ace2afc07c85e7004200ac17d401b800600440118a9d0862158c02a80390022000c00c8543047a36043d1843100360e741d2802f0add008e008800b0032003400185430c2e36043d184310156034c38285e7045a413c51c8a37135239b46818f7f039621ac8c591870c9a10944ae86830bae008c2f78117119d008e005800d0032000c00884310156360406985e7045a150c382904f146e1e8c51c8e6d1efe340c435864d00ea03148c381cb231610944ae86830bae020c0118637017604043f580b08043000c00c800b001a1e8c382822d209e110451c8a37129e26a47368d03073621ac08c887e8037000c382822d1ce5006600880030c4500160058f1f11ee02b409781fd0009005e0058003001a17bc089863b0c2e11dc49286330306035c4e489d119b2362469a8f53032204c401a8780802b01a4048401380160034302860707a500460018a18801b000c6c8400b80060da2003c99522a10016067809e80073774002811b0006025c009800505a2002c177801105ba00fc41a8a1319b2001c006868d052e026c22d827f02263974264802d06e242d421d80a50202059409480d900f20564285869e80270014018400d801600141778297071a001c00182b7007e20d450d8a1318de3364618800d0c3204e4066811b089202ac102823d1e5a344c48b85090db50036002811b0016001401f8835143631bc14b8007000602ac006842a8023001408d8005001600fc003801105660a5c177838d000602ac102804b00260b4441b8a1b1426287476d898719b234d4719812d002a0dc430d8e530eae1d548cc84f909ea0edc4de8c1b05660bbc102804b026205e422c4015855e000a009c0030156025c04d870314e2044403c801501520584086809e8023001408d8005000e000c0558297002230b4215401180060ddc015801710ea004c07385a70169001600280070022002c14c40118006002c0558fe8800b00445cb8011000a001c001809b08b6006c4188a1d1a6a284c50a8d0319d200640058a4f19b2000c04d8b85171e2c745c38a2922b60f9401a875f120a213c52683f9008648a200cc3730016000c04d8703003229c408883cb016601e4054809c8023001400380030136116c00d800b1062287469a8a4f1436248c50a8d0319d20f34010801116662fe45e68b4f004a2ef48ad889d17fe3ebc0e580e502ce2eaa012c0050006026c003802100222d3c00d8bf900162ccc4188a1d1a6a293c50d8923142a340c2c7805117562ffc0b381c91f5e255c7604011800a000c003809b08b6008404b801b001620c450e8d35149e284c66c8a1b1db628546818ce9079a004444e8025004e072c019915b006e3ebc3cf8e2f01c900de4188a151a0633a48ad85850396002c50e8d35149e284c66c8b2b168e38cc031808f01b900ce15a8bc51ca642d471981ad1531009e00183cd08ea2eb45da8e2f10763d4c7d78ec1006a060c4af80a0804b002c4188a1d1a6a293c5098d8919b2286c4918a151a0633a4003800317e62f1c5a48bb728b22cb401b8f531452456c8d785cd006a1d7c1db862d120a3a442528a4d0c060bb4914855b019e035409481690bad00460028003000e026c22d80210036002c4188a1d1a6a293c5098d8919b2286c76d8a151a06163c0288011004a009c0198faf1d821d4c3cf81831c5e22ac8764033968e018c5d140278036002c4188a1d1a6a293c50d8edb142a340cad28b2b0dce2c7c748884f0eaa) (q (ReplayFast.packedGroup 5 0x2ac04b845b153a17bc00485e70b0a001c1388013145628b4512899f1db6279466c8f130eae1fb47a98861006a0edc327843b0c0e25b41f78e5705261202003c011001e006400e80230042000c00d8001000a026c22d85ef0012179c2c280971b0211cc0038a2b145a28944d489e519b238cc41d8f5310c213dc21d897f07de0a4c39786870d12122c1d085c2800f0044007801b0006002c00680230032007400485e70002001404d845b0bde0f346c084731f5e3b040e5818301ca0b0416380070e621cbc343801514763b6c3f98549185215e200ac00300323604719883b1ea6275428040078022003c0018023003200746c0847313ca278451d89f910763d4c01a800680270044007801b000600340058019003a008c00485e70002001404d845b0bde02ac54e83cd1b0211cc7d78ec10396060c07282c1058e452c0a389f9140618bc31889e105fa1cc439784f724890026008800f00360074005800d004600640018005012e360400080ab153a185c04d845b0bde11cc306804902a203242b783a50226012c138858f079a016c3188009101e2044343868910aa201c27a89b51212258c0098a2b144a23dc05f8cd90262034452640138046002c00c8faf1d82060c3048065014100260068011001e006c001801d0016006401180051b0200040558a9d0c2e026c22d85ef08e618342c7805b0c5a17e427f8631019215bc1d28113009609c47b4872d07be111c4f288f509ea28b409889091f5e05ec0e140058022003c001800b00320074011800d000236042398705045a415c2208a39146e28ec6ca894f1a063b6c30191871f5e0fe420180050bce004c841860510d610944c58009153a185c7a7831929d615d428085651ed21a242eb811525e2097481440098036003c008801f01fa03ec04240058022003c00580030046003400c801d1b0211cc2209057146e340c7d78403230e36542c788ab1e9d00060018653001e000c005801d0046006401287050ec211dc6c080050bce002454e861d0002082400a8a2d144a279466c8170802b000c011800f0022002c00684771e5250ac30380e48013003c00180110046002c0068019001217bc6c084730ec200142f3847704aa185c8ca8fb70c3a272462f8d3b0c0e336451689f901c100260078011000600740058023003236042398761000a179c23b86370c2e063c1ef91951be228dc4e4860305ad001600d8003003a003c01180250e0a025c04d84771b0203242b780090bde00540898a9d074a185c0258017000a28aa012c00f0016003400e80190006008c008876108ee36042399057088228dc6298d951f0a340c24685232856) (ReplayFast.packedGroup 1 0x1bba000c3298011001e006c001800d0032002c011801d0002360423980050136))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2898,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z3831,Z847,Z847⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z294 7),(R u128 (R u112 Z3296 112) 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z992,Z3932,Z992,Z992⟩,(R u1 Z1647 1),(R u57 Z2499 57)⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u71 Z1142 71),Z4004,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1874 u5 5) u45 45),Z2646⟩,⟨⟨(R u6 Z651 6),Z3652,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z4089,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u112 Z2051 112),Z2787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3027 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3866,Z882,Z882⟩,Z1518,(R u112 Z2367 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1695,Z2541⟩,⟨⟨Z513,Z3510,Z513,Z513⟩,⟨(R Z1189 u32 32),Z4021,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1912 6),(R Z2699 u100 100)⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1378 27),(R Z4107 u100 100),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2154,Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3096 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),Z3896,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1547 27),(R u112 Z2414 112)⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3968,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1742 u100 100),Z2583⟩,⟨⟨Z568,Z3564,Z568,Z568⟩,⟨(R u57 Z1223 57),(R Z4039 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2742⟩,⟨⟨Z735,Z3757,Z735,Z735⟩,⟨Z1419,Z4125,Z1419,Z1419⟩,(R (R Z2193 u44 44) u59 59),Z2834⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z962,(R Z3914 u32 32),Z962,Z962⟩,(R Z1585 u91 91),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z437,Z3405,Z437,Z437⟩,⟨(R u70 Z1102 70),Z3984,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,Z2623⟩,⟨⟨Z612,Z3599,Z612,Z612⟩,⟨Z1277,Z4058,Z1277,Z1277⟩,(R u71 Z1993 71),Z2762⟩,⟨⟨(R u1 Z802 1),Z3803,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1459,Z4149,Z1459,Z1459⟩,(R u112 Z2255 112),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2903 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3837,Z858,Z858⟩,(R Z1502 u32 32),(R (R Z2351 u45 45) u48 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u112 Z3300 112) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3936,Z999,Z999⟩,(R u1 Z1655 1),(R u57 Z2506 57)⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4008,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2678⟩,⟨⟨(R u70 Z667 70),Z3658,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1330 27),(R (R Z4093 u32 32) u45 45),(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u57 Z2074 57),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3039 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3875,Z892,Z892⟩,Z1523,Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,(R Z3954 u32 32),Z1041,Z1041⟩,Z1701,Z2560⟩,⟨⟨(R Z526 u91 91),Z3517,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1194,Z4026,Z1194,Z1194⟩,(R u6 Z1920 6),Z2707⟩,⟨⟨(R u7 Z703 7),Z3719,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1385 27),(R Z4111 u100 100),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R (R Z2164 u105 105) u122 122),Z2814⟩⟩,⟨⟨⟨Z141,Z3158,Z141,Z141⟩,⟨Z931,Z3900,Z931,Z931⟩,(R u27 Z1553 27),Z2421⟩,⟨⟨(R u65 Z408 65),Z3373,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3972,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R Z2591 u122 122)⟩,⟨⟨Z576,Z3570,Z576,Z576⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4044,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1962 7),(R Z2750 u125 125)⟩,⟨⟨Z771,Z3775,Z771,Z771⟩,⟨(R Z1424 u91 91),Z4129,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2201,Z2838⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3242 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z974 u52 52),Z3918,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1618,(R u112 Z2474 112)⟩,⟨⟨Z446,Z3415,Z446,Z446⟩,⟨(R u7 Z1113 7),(R Z3990 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1795 u100 100),Z2627⟩,⟨⟨Z619,Z3610,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4062,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),Z2767⟩,⟨⟨Z814,Z3813,Z814,Z814⟩,⟨Z1466,Z4153,Z1466,Z1466⟩,(R u112 Z2262 112),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3854,Z868,Z868⟩,Z1509,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z308 71),(R u128 (R u112 Z3304 112) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3940,Z1003,Z1003⟩,(R u65 Z1670 65),(R u121 Z2522 121)⟩,⟨⟨Z481,Z3489,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4012,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2686⟩,⟨⟨(R u70 Z674 70),Z3668,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1339 27),(R Z4098 u32 32),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2122,Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z3879,Z897,Z897⟩,Z1529,Z2401⟩,⟨⟨Z368,Z3326,Z368,Z368⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1202,Z4030,Z1202,Z1202⟩,(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3742,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,Z4116,Z1395,Z1395⟩,(R (R Z2168 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨Z164,(R (R (R Z3181 u58 58) u61 61) u64 64),Z164,Z164⟩,⟨(R Z949 u91 91),Z3904,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1564,Z2427⟩,⟨⟨Z422,Z3380,Z422,Z422⟩,⟨(R u70 Z1086 70),Z3976,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2610⟩,⟨⟨Z580,Z3577,Z580,Z580⟩,⟨(R u121 Z1249 121),Z4049,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),Z2754⟩,⟨⟨(R u112 Z778 112),Z3782,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1433,(R Z4134 u45 45),Z1433,Z1433⟩,(R Z2217 u105 105),Z2843⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z3246 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,(R Z3922 u45 45),Z978,Z978⟩,(R u128 Z1626 128),(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z453,Z3427,Z453,Z453⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,Z2637⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,Z2776⟩,⟨⟨(R u65 Z828 65),Z3823,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1477 u125 125),Z4157,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2304,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2938 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3861,Z875,Z875⟩,Z1513,Z2362⟩,⟨⟨(R u71 Z312 71),(R u128 Z3308 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3944,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),(R u121 Z2529 121)⟩,⟨⟨(R u27 Z493 27),Z3501,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1170,Z4016,Z1170,Z1170⟩,(R Z1900 u69 69),Z2695⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4102 u100 100),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R (R Z2138 u44 44) u58 58),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3083 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z903 27),Z3883,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1533,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),(R Z3962 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,Z2573⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,⟨Z1214,(R Z4035 u32 32),Z1214,Z1214⟩,(R u70 Z1941 70),Z2730⟩,⟨⟨(R u71 Z727 71),Z3750,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,Z4120,Z1415,Z1415⟩,Z2183,Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3209 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z953,Z3908,Z953,Z953⟩,Z1576,(R u112 Z2465 112)⟩,⟨⟨Z428,Z3386,Z428,Z428⟩,⟨(R u70 Z1095 70),Z3980,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3591,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u121 Z1261 121),Z4053,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1977 7),Z2758⟩,⟨⟨Z792,Z3787,Z792,Z792⟩,⟨(R Z1453 u61 61),(R Z4138 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2222 u105 105),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3263 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3928,Z986,Z986⟩,(R u128 Z1633 128),(R u57 Z2490 57)⟩,⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u7 Z1129 7),(R Z3998 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1823 u44 44) u52 52),Z2642⟩,⟨⟨(R u6 Z644 6),Z3642,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4085,Z1312,Z1312⟩,(R Z2033 u48 48),Z2783⟩,⟨⟨(R u65 Z835 65),Z3827,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1481,Z4161,Z1481,Z1481⟩,(R (R Z2323 u105 105) u125 125),(R u128 Z2887 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z2899 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3832,Z849,Z849⟩,⟨Z1491,Z4166,Z1491,Z1491⟩,Z2329⟩,⟨⟨(R u7 Z295 7),(R u128 Z3297 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,Z3933,Z993,Z993⟩,(R u1 Z1649 1),(R u57 Z2502 57)⟩,⟨⟨Z471,Z3446,Z471,Z471⟩,⟨(R u71 Z1144 71),Z4005,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1876 u5 5) u45 45),Z2674⟩,⟨⟨(R u6 Z653 6),Z3653,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),(R (R Z4090 u32 32) u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2060 u100 100),Z2788⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3028 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3868,Z884,Z884⟩,Z1519,(R u112 Z2368 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1696,Z2547⟩,⟨⟨(R Z521 u91 91),Z3512,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1190,Z4022,Z1190,Z1190⟩,(R u6 Z1914 6),Z2700⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1379 27),(R Z4108 u100 100),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2156,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3097 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3897,Z921,Z921⟩,Z1549,(R u112 Z2415 112)⟩,⟨⟨(R u65 Z399 65),Z3352,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3969,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1743 u100 100),Z2586⟩,⟨⟨Z569,Z3566,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4041,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),Z2745⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3763,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1420,Z4126,Z1420,Z1420⟩,(R (R Z2194 u44 44) u59 59),Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z963,(R Z3915 u100 100),Z963,Z963⟩,(R Z1586 u91 91),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z440,Z3408,Z440,Z440⟩,⟨(R u70 Z1103 70),Z3987,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2624⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨Z1280,Z4059,Z1280,Z1280⟩,(R u71 Z1994 71),Z2764⟩,⟨⟨(R u1 Z804 1),Z3805,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1460,Z4150,Z1460,Z1460⟩,(R u112 Z2256 112),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2904,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3839,Z860,Z860⟩,(R Z1505 u32 32),(R (R Z2353 u45 45) u48 48)⟩,⟨⟨(R u71 Z301 71),(R u128 Z3301 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3937,Z1000,Z1000⟩,(R u1 Z1656 1),Z2511⟩,⟨⟨(R u27 Z477 27),Z3477,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1152 71),Z4009,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2680⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1333 27),(R Z4095 u32 32),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u57 Z2078 57),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3050 u91 91),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3876,Z894,Z894⟩,Z1525,Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,(R Z3955 u100 100),Z1043,Z1043⟩,Z1704,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,⟨Z1196,Z4027,Z1196,Z1196⟩,(R u6 Z1921 6),Z2713⟩,⟨⟨(R u7 Z704 7),Z3721,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,(R Z4112 u100 100),Z1389,Z1389⟩,(R Z2165 u105 105),Z2815⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z937,Z3901,Z937,Z937⟩,(R Z1558 u32 32),Z2422⟩,⟨⟨(R u65 Z411 65),Z3375,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3973,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,(R Z2592 u122 122)⟩,⟨⟨Z577,Z3572,Z577,Z577⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4045,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨(R u112 Z772 112),Z3776,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1426 u91 91),Z4130,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2202,Z2839⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3243 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u52 52),Z3919,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 Z1620 128),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z448,Z3417,Z448,Z448⟩,⟨(R u7 Z1116 7),(R Z3991 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u100 100),Z2628⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,⟨(R Z1292 u58 58),(R Z4077 u32 32),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),Z2768⟩,⟨⟨(R u65 Z821 65),Z3816,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2265,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z3858,Z870,Z870⟩,Z1510,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z309 71),(R u128 Z3305 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,(R u65 Z1673 65),(R u121 Z2523 121)⟩,⟨⟨(R u27 Z484 27),Z3491,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4013,Z1158,Z1158⟩,Z1890,Z2688⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4099 u32 32),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z2124,Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3880,Z898,Z898⟩,Z1530,(R (R Z2404 u45 45) u48 48)⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3959,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2568⟩,⟨⟨(R Z553 u44 44),Z3536,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1204,Z4031,Z1204,Z1204⟩,(R u70 Z1935 70),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3743,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,Z4117,Z1412,Z1412⟩,(R Z2169 u122 122),Z2820⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3183 u58 58) u61 61),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z950 u91 91),Z3905,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1569,Z2434⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3977,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2613⟩,⟨⟨Z586,Z3578,Z586,Z586⟩,⟨(R u121 Z1251 121),(R Z4050 u32 32),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1973 7),Z2755⟩,⟨⟨(R u112 Z781 112),Z3783,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨(R Z1450 u61 61),(R Z4135 u45 45),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2218 u105 105),Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3255,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3925,Z981,Z981⟩,(R u128 Z1628 128),(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z454,Z3432,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3995,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u52 52),Z2639⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,⟨Z1301,(R Z4081 u45 45),Z1301,Z1301⟩,Z2011,Z2777⟩,⟨⟨(R u65 Z830 65),Z3824,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2306,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2943 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3862,Z876,Z876⟩,Z1514,Z2363⟩,⟨⟨(R u71 Z313 71),(R u128 (R u112 Z3309 112) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3945,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1687 u105 105),(R u121 Z2531 121)⟩,⟨⟨Z496,Z3505,Z496,Z496⟩,⟨Z1176,Z4018,Z1176,Z1176⟩,(R Z1901 u69 69),(R Z2696 u100 100)⟩,⟨⟨Z686,Z3707,Z686,Z686⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4103 u100 100),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R (R Z2140 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3884,Z905,Z905⟩,Z1534,(R u112 Z2411 112)⟩,⟨⟨(R u1 Z383 1),Z3337,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3965,Z1057,Z1057⟩,Z1727,Z2577⟩,⟨⟨Z559,Z3547,Z559,Z559⟩,⟨Z1215,(R Z4036 u100 100),Z1215,Z1215⟩,(R u70 Z1944 70),Z2736⟩,⟨⟨(R u71 Z729 71),Z3752,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,Z2185,Z2829⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3911,Z954,Z954⟩,(R Z1581 u91 91),(R u112 Z2466 112)⟩,⟨⟨Z431,Z3388,Z431,Z431⟩,⟨(R u70 Z1097 70),Z3981,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3593,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R Z1263 u91 91),(R Z4054 u45 45),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1978 7),Z2759⟩,⟨⟨(R u1 Z795 1),Z3789,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1454 u61 61),(R Z4139 u45 45),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u112 Z2250 112),Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3292 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3929,Z987,Z987⟩,Z1634,(R u57 Z2493 57)⟩,⟨⟨Z463,Z3439,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1824 u44 44) u52 52),Z2643⟩,⟨⟨(R u6 Z647 6),Z3644,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1317 u122 122),Z4086,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2035 u48 48),Z2784⟩,⟨⟨Z840,Z3828,Z840,Z840⟩,⟨Z1486,Z4162,Z1486,Z1486⟩,(R (R Z2325 u105 105) u125 125),(R u128 Z2890 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z2900 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3833,Z854,Z854⟩,⟨Z1499,Z4167,Z1499,Z1499⟩,Z2346⟩,⟨⟨(R u7 Z296 7),(R u128 (R u112 Z3298 112) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z996,Z3934,Z996,Z996⟩,(R u1 Z1650 1),(R u57 Z2503 57)⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨(R u71 Z1146 71),Z4006,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1879,Z2675⟩,⟨⟨(R u70 Z661 70),Z3654,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1327 27),(R Z4091 u32 32),(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u57 Z2067 57),Z2790⟩⟩,⟨⟨⟨Z35,(R u121 Z3036 121),Z35,Z35⟩,⟨Z886,Z3873,Z886,Z886⟩,Z1520,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1698,Z2548⟩,⟨⟨(R Z524 u91 91),Z3514,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1191,(R Z4023 u45 45),Z1191,Z1191⟩,(R u6 Z1915 6),Z2701⟩,⟨⟨(R u7 Z700 7),Z3716,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1383 27),(R Z4109 u100 100),(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2158,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3898,Z925,Z925⟩,Z1550,Z2419⟩,⟨⟨(R u65 Z402 65),Z3353,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3970,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨Z574,Z3568,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4042,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1952,(R Z2747 u125 125)⟩,⟨⟨Z768,Z3767,Z768,Z768⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,(R (R Z2195 u44 44) u59 59),Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3236 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z965,(R Z3916 u100 100),Z965,Z965⟩,Z1614,(R u112 Z2472 112)⟩,⟨⟨Z442,Z3410,Z442,Z442⟩,⟨Z1105,Z3988,Z1105,Z1105⟩,Z1789,Z2625⟩,⟨⟨Z616,Z3603,Z616,Z616⟩,⟨Z1283,Z4060,Z1283,Z1283⟩,(R u71 Z1997 71),Z2765⟩,⟨⟨(R u1 Z808 1),Z3806,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,Z2259,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3840,Z863,Z863⟩,Z1506,(R u112 Z2356 112)⟩,⟨⟨(R u71 Z302 71),(R u128 (R u112 Z3302 112) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3938,Z1001,Z1001⟩,(R u1 Z1658 1),(R u121 Z2516 121)⟩,⟨⟨Z478,Z3486,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4010,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2682⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1334 27),(R Z4096 u32 32),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u57 Z2080 57),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3877,Z895,Z895⟩,Z1526,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,(R Z3956 u100 100),Z1045,Z1045⟩,Z1705,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1198,Z4028,Z1198,Z1198⟩,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3722,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4113,Z1390,Z1390⟩,(R (R Z2166 u105 105) u122 122),Z2817⟩⟩,⟨⟨⟨Z162,(R (R (R Z3179 u58 58) u61 61) u64 64),Z162,Z162⟩,⟨(R Z945 u91 91),Z3902,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1562,Z2424⟩,⟨⟨(R Z417 u105 105),Z3376,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1076 6),Z3974,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨Z578,Z3574,Z578,Z578⟩,⟨(R u57 Z1234 57),Z4046,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨(R u112 Z775 112),Z3778,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,Z2205,Z2840⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3244 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u52 52),Z3920,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u128 Z1622 128),(R u112 Z2476 112)⟩,⟨⟨Z450,Z3424,Z450,Z450⟩,⟨(R u7 Z1118 7),(R Z3992 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,Z2629⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,⟨(R Z1293 u58 58),(R Z4078 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),Z2770⟩,⟨⟨(R u65 Z824 65),Z3817,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1471,Z4155,Z1471,Z1471⟩,(R u112 Z2268 112),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3859,Z872,Z872⟩,Z1511,Z2360⟩,⟨⟨(R u71 Z310 71),(R u128 (R u112 Z3306 112) 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1015,Z3942,Z1015,Z1015⟩,(R u65 Z1676 65),(R u121 Z2525 121)⟩,⟨⟨(R u27 Z486 27),Z3495,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1163,Z4014,Z1163,Z1163⟩,Z1892,Z2691⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4100 u32 32),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2126,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z900 27),Z3881,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1531,(R (R Z2406 u45 45) u48 48)⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3960,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,Z2570⟩,⟨⟨Z554,Z3543,Z554,Z554⟩,⟨Z1207,Z4032,Z1207,Z1207⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1413,Z4118,Z1413,Z1413⟩,Z2170,Z2821⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u128 Z3199 128),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z3906,Z951,Z951⟩,Z1570,(R u112 Z2463 112)⟩,⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u70 Z1091 70),Z3978,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z592,Z3579,Z592,Z592⟩,⟨(R u121 Z1252 121),(R Z4051 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),Z2756⟩,⟨⟨(R u112 Z784 112),Z3784,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨(R Z1451 u61 61),(R Z4136 u45 45),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2219 u105 105),Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3256,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z3926,Z983,Z983⟩,(R u128 Z1629 128),(R u112 Z2483 112)⟩,⟨⟨Z457,Z3433,Z457,Z457⟩,⟨(R u7 Z1126 7),Z3996,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1821 u44 44),Z2640⟩,⟨⟨(R u6 Z641 6),Z3639,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1303,Z4083,Z1303,Z1303⟩,Z2017,Z2780⟩,⟨⟨(R u65 Z832 65),Z3825,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1479 u125 125),Z4159,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2311,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3863,Z878,Z878⟩,Z1516,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R u112 Z3310 112) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z3946,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,(R u121 Z2532 121)⟩,⟨⟨Z504,Z3508,Z504,Z504⟩,⟨(R Z1184 u32 32),(R Z4019 u32 32),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1905,(R Z2697 u100 100)⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,(R (R Z4104 u45 45) u100 100),Z1375,Z1375⟩,(R (R Z2141 u44 44) u58 58),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z3886,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1545 27),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z3966,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,Z2579⟩,⟨⟨Z564,Z3550,Z564,Z564⟩,⟨Z1216,Z4037,Z1216,Z1216⟩,(R u70 Z1947 70),Z2738⟩,⟨⟨(R u71 Z730 71),Z3754,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,Z2188,Z2832⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z956,Z3912,Z956,Z956⟩,(R Z1582 u91 91),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z433,Z3390,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3982,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1772,(R Z2620 u59 59)⟩,⟨⟨Z609,Z3596,Z609,Z609⟩,⟨Z1269,Z4056,Z1269,Z1269⟩,(R u71 Z1988 71),Z2760⟩,⟨⟨(R u1 Z798 1),Z3792,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1455,Z4147,Z1455,Z1455⟩,Z2252,Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 (R u112 Z3293 112) 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3930,Z989,Z989⟩,Z1640,(R u57 Z2496 57)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨Z1132,Z4002,Z1132,Z1132⟩,(R (R Z1825 u44 44) u52 52),Z2644⟩,⟨⟨(R u6 Z648 6),Z3645,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),Z4087,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u112 Z2039 112),Z2785⟩,⟨⟨Z845,Z3829,Z845,Z845⟩,⟨Z1487,Z4163,Z1487,Z1487⟩,(R Z2326 u125 125),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z2902 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3835,Z856,Z856⟩,Z1500,Z2348⟩,⟨⟨(R u7 Z297 7),(R u128 Z3299 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3935,Z998,Z998⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨Z473,Z3470,Z473,Z473⟩,⟨(R u71 Z1148 71),Z4007,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2677⟩,⟨⟨(R u70 Z664 70),Z3656,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1328 27),(R Z4092 u32 32),(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u57 Z2072 57),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3037 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3874,Z889,Z889⟩,Z1522,(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z3953 u32 32),Z1039,Z1039⟩,Z1699,Z2551⟩,⟨⟨(R Z525 u91 91),Z3515,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1193,Z4025,Z1193,Z1193⟩,(R u6 Z1918 6),Z2704⟩,⟨⟨(R u7 Z701 7),Z3718,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1384 27),(R Z4110 u100 100),(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2161,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3102 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3899,Z928,Z928⟩,(R u27 Z1552 27),Z2420⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z3971,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u100 100),(R Z2589 u122 122)⟩,⟨⟨Z575,Z3569,Z575,Z575⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4043,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1958,(R Z2748 u125 125)⟩,⟨⟨(R u112 Z769 112),Z3769,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1423 u91 91),Z4128,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R Z2196 u59 59),Z2837⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u52 52),Z3917,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u128 Z1617 128),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,⟨Z1110,(R Z3989 u32 32),Z1110,Z1110⟩,(R Z1794 u100 100),Z2626⟩,⟨⟨Z618,Z3606,Z618,Z618⟩,⟨Z1286,Z4061,Z1286,Z1286⟩,(R u71 Z1999 71),Z2766⟩,⟨⟨(R u1 Z811 1),Z3810,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1465,Z4152,Z1465,Z1465⟩,(R u112 Z2261 112),Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3841,Z866,Z866⟩,Z1508,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z303 71),(R u128 Z3303 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3939,Z1002,Z1002⟩,Z1661,(R u121 Z2519 121)⟩,⟨⟨(R u27 Z480 27),Z3488,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4011,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2684⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1336 27),(R Z4097 u32 32),(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2117,Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3878,Z896,Z896⟩,Z1528,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3957,Z1048,Z1048⟩,Z1707,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3522,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1200,Z4029,Z1200,Z1200⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3724,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,(R Z4114 u45 45),Z1391,Z1391⟩,(R (R Z2167 u105 105) u122 122),Z2818⟩⟩,⟨⟨⟨Z163,(R (R (R Z3180 u58 58) u61 61) u64 64),Z163,Z163⟩,⟨(R Z948 u91 91),Z3903,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1563,Z2425⟩,⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u6 Z1077 6),Z3975,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2594⟩,⟨⟨Z579,Z3575,Z579,Z579⟩,⟨(R u57 Z1235 57),Z4047,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨Z777,Z3780,Z777,Z777⟩,⟨Z1430,(R Z4133 u45 45),Z1430,Z1430⟩,Z2214,Z2841⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z3245 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u52 52),(R Z3921 u45 45),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u128 Z1623 128),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z451,Z3425,Z451,Z451⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,Z2630⟩,⟨⟨(R Z627 u69 69),Z3627,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),Z2771⟩,⟨⟨(R u65 Z826 65),Z3818,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1476 u125 125),Z4156,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2273 u100 100),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2936 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3860,Z873,Z873⟩,Z1512,Z2361⟩,⟨⟨(R u71 Z311 71),(R u128 (R u112 Z3307 112) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3943,Z1022,Z1022⟩,(R u65 Z1679 65),(R u121 Z2528 121)⟩,⟨⟨(R u27 Z490 27),Z3498,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1167,Z4015,Z1167,Z1167⟩,Z1895,(R Z2694 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4101 u32 32),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2135,Z2804⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z88,Z88⟩,⟨Z902,Z3882,Z902,Z902⟩,Z1532,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),(R Z3961 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1724,Z2571⟩,⟨⟨Z555,Z3545,Z555,Z555⟩,⟨Z1213,Z4034,Z1213,Z1213⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨(R u71 Z726 71),Z3749,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1414,Z4119,Z1414,Z1414⟩,Z2181,Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3200 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z3907,Z952,Z952⟩,Z1575,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z427,Z3385,Z427,Z427⟩,⟨(R u70 Z1093 70),Z3979,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4052,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1976 7),Z2757⟩,⟨⟨Z786,Z3786,Z786,Z786⟩,⟨(R Z1452 u61 61),(R Z4137 u45 45),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2220 u105 105),Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3257,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3927,Z984,Z984⟩,(R u128 Z1632 128),Z2488⟩,⟨⟨Z459,Z3434,Z459,Z459⟩,⟨(R u7 Z1127 7),(R Z3997 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1822 u52 52),Z2641⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1307,Z4084,Z1307,Z1307⟩,Z2023,Z2782⟩,⟨⟨(R u65 Z834 65),Z3826,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1480 u125 125),Z4160,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2317,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3026 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3864,Z880,Z880⟩,Z1517,(R u112 Z2366 112)⟩,⟨⟨Z315,(R u128 Z3312 128),Z315,Z315⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,Z1694,Z2537⟩,⟨⟨Z507,Z3509,Z507,Z507⟩,⟨(R Z1187 u32 32),(R Z4020 u100 100),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1909 6),(R Z2698 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1377 27),(R Z4106 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2143 u44 44) u58 58),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3095 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z3895,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1546 27),(R u112 Z2413 112)⟩,⟨⟨Z391,Z3341,Z391,Z391⟩,⟨(R u6 Z1063 6),Z3967,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u100 100),Z2580⟩,⟨⟨Z565,Z3563,Z565,Z565⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4038,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1949 70),Z2739⟩,⟨⟨(R u71 Z732 71),Z3756,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1418,(R Z4123 u45 45),Z1418,Z1418⟩,(R (R Z2191 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z957,(R Z3913 u32 32),Z957,Z957⟩,(R Z1583 u91 91),(R u112 Z2468 112)⟩,⟨⟨Z434,Z3401,Z434,Z434⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,Z2621⟩,⟨⟨Z610,Z3598,Z610,Z610⟩,⟨Z1274,Z4057,Z1274,Z1274⟩,(R u71 Z1991 71),Z2761⟩,⟨⟨(R u1 Z800 1),Z3801,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1457,Z4148,Z1457,Z1457⟩,Z2253,Z2853⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3294 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3931,Z990,Z990⟩,(R u1 Z1644 1),(R u57 Z2497 57)⟩,⟨⟨Z468,Z3443,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4003,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2645⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z4088,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u112 Z2045 112),Z2786⟩,⟨⟨Z846,Z3830,Z846,Z846⟩,⟨Z1488,Z4164,Z1488,Z1488⟩,(R (R Z2327 u105 105) u125 125),(R u128 Z2896 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
